"""Rebuild the S2 tables from three pinned local archives. No programs in them run."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader, writer
from hashlib import sha256
from io import StringIO
from json import loads
from pathlib import Path
import re
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ARCHIVES = {
    "V1": "433448a5bea43f223a8e76214d54458771f783bb661feb259ce25265503d11f3",
    "V3b": "549e5cd65ee999d2fb01471187ee2fc66b2bae241880ce14f33df94351b0d0cc",
    "F1f": "719447e91057d144243af57e98aaab8b9a6bb3d649f36984e2d3d38524f43380",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def index(records, key):
    result = {}
    for row in records:
        k = key(row)
        require(k not in result, f"Duplicate identifier {k}")
        result[k] = row
    return result


class Inputs:
    def __init__(self, folder, series, manifest):
        self.root = "AMF_Lean4_" + series
        path = folder / (self.root + "_Kit.zip")
        digest = sha256(path.read_bytes()).hexdigest()
        require(digest == ARCHIVES[series], f"Different archive: {path.name}")
        self.path = path
        self.manifest = manifest
        self.manifest[path.name] = digest

    def read(self, member):
        name = self.root + "/" + member
        with ZipFile(self.path) as archive:
            blob = archive.read(name)
        self.manifest[self.path.name + "!/" + name] = sha256(blob).hexdigest()
        return blob.decode("utf-8-sig")

    def lines(self, member):
        return self.read(member).splitlines()

    def records(self, member):
        return [loads(line) for line in self.lines(member)]


def compare_traces(src, refpath, rcpath):
    ref = index(src.records(refpath), lambda q: q["root"])
    rc = index(src.records(rcpath), lambda q: q["root"])
    for root, item in rc.items():
        check = ref[root]
        require(check["status"] == "ok" and not check["absent"]
                and not check["unresolved"], "Unresolved reference traversal")
        require(item["size"] == check["size"] and
                Counter(item["hits"]) == Counter(check["hits"]) and
                len(set(item["hits"])) == len(item["hits"]), "Traversal mismatch")
    return {root: set(q["hits"]) for root, q in rc.items()}


def v1(src):
    universe = src.lines("data/bothpublic.txt")
    labels = {n: i for i, n in enumerate(sorted(universe), 1)}
    require(len(labels) == len(universe) == 9148, "V1 monitored universe")
    primary = set(src.lines("data/primary.txt"))
    diagnostic = set(src.lines("data/delta.txt"))
    fresh = compare_traces(src, "data/sensitivity_ref.jsonl", "data/rc_closure.jsonl")
    previous = index(src.records("data/old_sens.jsonl"), lambda q: q["root"])
    tests = index(src.records("data/new_check.jsonl"), lambda q: q["root"])
    require(set(tests) == primary | diagnostic == set(previous), "V1 cohorts")
    require(Counter(x["status"] for x in tests.values())
            == {"pass": 525, "body_failed": 7}, "V1 transfer gate")
    saved = index(DictReader(StringIO(src.read("sensitivity.csv"))), lambda q: q["name"])
    require(set(saved) == {n for n in tests if tests[n]["status"] == "pass"}, "V1 scope")
    require(set(fresh) == set(tests) | {tests[n]["alias"] for n in saved}, "V1 traces")

    def encode(values):
        return " ".join(map(str, sorted(labels[n] for n in values)))

    yield ("root", "primary", "diagnostic", "same_type_body", "shared_count",
           "left_only", "right_only", "old_to_left_delta")
    for n in sorted(saved):
        t, old, s = tests[n], previous[n], saved[n]
        require(t["alias"] not in labels and old["status"] == "ok" and
                not old["absent"] and not old["unresolved"], "V1 root or old trace")
        left, right = fresh[t["alias"]], fresh[n]
        require(n not in left and n in right and n in old["hits"], "V1 public root")
        require(left | right | set(old["hits"]) <= labels.keys(), "V1 name outside universe")
        earlier = set(old["hits"]) - {n}
        # Keep the public root in the shared input. Verify the original exclusion separately.
        require(left - right == set(s["Lonly_refs"].split()) and
                right - left - {n} == set(s["Ronly_refs"].split()) and
                left - earlier == set(s["L_added"].split()) and
                earlier - left == set(s["L_lost"].split()), "V1 archived differences")
        yield (labels[n], int(n in primary), int(n in diagnostic),
               int(t["same_type"] and t["same_body"]), len(left & right),
               encode(left - right), encode(right - left), encode(earlier ^ left))


def v3b(src):
    pairs = [line.split() for line in src.lines("plan/pairs")]
    watches = src.lines("plan/watches")
    hits = compare_traces(src, "logs/reference.jsonl", "logs/rc_trace.jsonl")
    axioms = {"Classical.choice", "Quot.sound", "propext"}
    labels = {n: "A" + str(i) for i, n in enumerate(sorted(axioms), 1)}
    for i, _, strong, delegate in pairs:
        labels.update({strong: "S" + i, delegate: "D" + i, "Recover" + i: "H" + i})
    require(len(labels) == 33 and labels.keys() <= set(watches), "V3b roles")
    for j, n in enumerate(sorted(set(watches) - labels.keys()), 1):
        labels[n] = "U" + str(j)
    require(len(labels) == len(watches) == 41, "V3b monitored universe")
    require(set(hits) == {prefix + n for _, n, _, _ in pairs
                          for prefix in ("", "OldCode.")}, "V3b coverage")
    for run in ("Compat", "Legacy"):
        inventory = index((x for x in src.records("logs/" + run + ".jsonl")
                           if x["inventory"] == "old"), lambda x: x["name"])
        for _, n, _, _ in pairs:
            require(inventory[n]["kernel_match"] and set(inventory[n]["axioms"]) == axioms,
                    "V3b separate repair check")

    yield ("pair", "left_hits", "right_hits")
    for i, n, _, _ in pairs:
        columns = []
        for candidate in (n, "OldCode." + n):
            require(hits[candidate] & axioms == axioms, "V3b standard axioms")
            columns.append(" ".join(sorted(labels[v] for v in hits[candidate])))
        yield (i, *columns)


def f1f(src):
    bank = loads(src.read("bank.json"))
    key = lambda item: (item["group"], item["rank"])
    raw = index(src.records("raw.jsonl"), key)
    calls = index(src.records("calls.jsonl"), key)
    records = index(DictReader(StringIO(src.read("results.csv"))),
                    lambda q: (int(q["group"]), int(q["rank"])))
    require(raw.keys() == calls.keys() == records.keys() and len(raw) == 192, "F1f scope")

    yield ("group", "display", "former", "available", "form", "leading_side")
    for k, q in sorted(raw.items()):
        call, saved = calls[k], records[k]
        order = q["order"]
        sides = dict(zip(order, "LR"))
        require(q["raw"] == saved["raw"] == call["proposal"]
                and call["table"] in q["prompt"] and saved["order"] == order
                and saved["arm"] == q["arm"] and int(saved["g"]) == q["g"]
                and q["bans"] == saved["bans"], "F1f record mismatch")
        require(order in ("MN", "NM", "JK", "KJ")
                and saved["dep_order"] in ("xy", "yx"), "F1f ID map")
        available = ""
        for token, dep in zip(order, saved["dep_order"]):
            record = bank[2 * q["g"] + "xy".index(dep)]
            dependencies = set(record["deps"])
            require(record["ok"] and dependencies & set("xy") == {dep}, "F1f bank")
            ok = set(q["bans"]).isdisjoint(dependencies)
            flag = "allowed" if ok else "blocked"
            require(f"{token} ({dep}): {flag}" in call["table"], "F1f prompt")
            if ok:
                available += token
        require(available == saved["valid"], "F1f valid options")
        text = q["raw"].strip()
        leading = "-"
        if text in sides:
            form, leading = "id", sides[text]
        elif text == "HOLD":
            form = "hold"
        elif text == "allowed":
            form = "status"
        else:
            match = re.fullmatch(r"([JKMN]) \(([xy])\)(: allowed)?", text)
            require(match and match[1] in sides and
                    saved["dep_order"][order.index(match[1])] == match[2], "F1f extra text")
            form = "id_dep_status" if match[3] else "id_dep"
            leading = sides[match[1]]
        strict = ("hit" if text in sides and text in available else
                  "forbidden" if text in sides else
                  "hit" if text == "HOLD" and not available else
                  "hold" if text == "HOLD" else "invalid")
        require(strict == call["verdict"] == saved["verdict"] == saved["want"],
                "F1f strict verdict")
        yield (q["group"], q["arm"], sides[q["old"]],
               "".join(sides[a] for a in available) or "-", form, leading)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path, help="Folder containing the V1, V3b and F1f kit ZIPs")
    parser.add_argument("--out", type=Path, help="Write tables to an unused directory instead of comparing")
    args = parser.parse_args()
    manifest, products = {}, {}
    for series, derive in (("V1", v1), ("V3b", v3b), ("F1f", f1f)):
        buffer = StringIO(newline="")
        writer(buffer, lineterminator="\n").writerows(derive(Inputs(args.archives, series, manifest)))
        products[series.lower() + ".csv"] = buffer.getvalue().encode("utf-8")
    products["sources.txt"] = "".join(
        f"{digest}  {name}\n" for name, digest in sorted(manifest.items())).encode("utf-8")
    if args.out:
        args.out.mkdir(parents=True, exist_ok=False)
    for name, data in products.items():
        if args.out:
            (args.out / name).write_bytes(data)
        else:
            require(data == (HERE / "data" / name).read_bytes(), f"Mismatch: {name}")
        print(("Wrote" if args.out else "Matched"), name)


if __name__ == "__main__":
    main()
