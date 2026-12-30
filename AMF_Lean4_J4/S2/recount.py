"""Recount S2 using only the three small CSV tables. Python 3.10+, standard library."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from csv import DictReader
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_table(folder, name):
    with (folder / (name + ".csv")).open(encoding="utf-8", newline="") as f:
        return list(DictReader(f))


def compare(pairs):
    # Only the non-shared portions determine inclusion or separability.
    counts = Counter()
    for left, right in pairs:
        rel = ("equal" if left == right else "left" if left < right else
               "right" if right < left else "cross")
        counts[rel] += 1
    n = sum(counts.values())
    return (n, counts["equal"], counts["left"], counts["right"], counts["cross"],
            n - counts["equal"], n + counts["cross"])


COLUMNS = "pairs,equal,L_proper_subset,R_proper_subset,incomparable,separable,minimum_IDs"


def v1(rows):
    def ids(s):
        values = [int(n) for n in s.split()]
        require(len(values) == len(set(values)) and all(1 <= n <= 9148 for n in values),
                "Invalid V1 name set")
        return set(values)

    require(len(rows) == len({r["root"] for r in rows}) == 525, "Invalid V1 coverage")
    inputs = defaultdict(list)
    drift = []
    for r in rows:
        flags = [r[k] for k in ("primary", "diagnostic", "same_type_body")]
        require(set(flags) <= {"0", "1"} and "1" in flags[:2], "Invalid V1 flags")
        current = ids(r["root"])
        left, right = ids(r["left_only"]), ids(r["right_only"])
        require(len(current) == 1 and current <= right and left.isdisjoint(right)
                and 0 <= int(r["shared_count"]) <= 9148 - len(left | right),
                "Invalid V1 partition")
        inputs["union"].append((current, left, right))
        for key in ("primary", "diagnostic"):
            if r[key] == "1":
                inputs[key].append((current, left, right))
        changed = ids(r["old_to_left_delta"])
        require(current.isdisjoint(changed), "V1 root in old-to-left difference")
        if flags[0] == flags[2] == "1":
            drift.append(changed)

    print("V1. Two current candidates, common theorem names, bans only")
    print("cohort,public_root," + COLUMNS)
    for cohort in ("union", "primary", "diagnostic"):
        records = inputs[cohort]
        for keep in (False, True):
            sets = [(l, r if keep else r - root) for root, l, r in records]
            print(cohort, "included" if keep else "excluded", *compare(sets), sep=",")
    # Distinguish a name chosen per pair from one shared across all pairs.
    projected = [(l | r) - root for root, l, r in inputs["union"]]
    per_name = Counter(n for names in projected for n in names)
    top = max(per_name.values())
    winners = sorted(n for n in per_name if per_name[n] == top)
    print("V1. Public root excluded, retrospective single-name bans")
    print("Pair-specific", sum(bool(names) for names in projected),
          "common maximum", top, "labels", *winners)
    freq = Counter(n for names in drift for n in names)
    most = sorted(freq, key=lambda n: (-freq[n], n))[:4]
    print("V1. Same normalized type and proof in primary cohort")
    print("cases,changed,still_changed_after_top_four")
    print(len(drift), sum(bool(x) for x in drift),
          sum(bool(x - set(most)) for x in drift), sep=",")
    print("Four most frequent changes (label=count)",
          " ".join(f"{n}={freq[n]}" for n in most))


def v3b(rows):
    numbers = {f"{n:02d}" for n in range(1, 11)}
    require(len(rows) == 10 and {r["pair"] for r in rows} == numbers, "Invalid V3b coverage")
    axioms = {"A1", "A2", "A3"}
    strong, delegate, helper = ({role + i for i in numbers} for role in "SDH")
    all_names = axioms | strong | delegate | helper | {f"U{i}" for i in range(1, 9)}
    pairs = []
    for r in rows:
        left, right = set(r["left_hits"].split()), set(r["right_hits"].split())
        require(axioms <= left & right and left | right <= all_names, "Invalid V3b hits")
        pairs.append((left, right))
    print("V3b. One exact profile per pair, alternative monitored sets")
    print("projection,names," + COLUMNS)
    for key, watch in (("all", all_names), ("both_roles", axioms | strong | delegate),
                       ("strong", axioms | strong), ("delegate", axioms | delegate),
                       ("axioms", axioms)):
        print(key, len(watch), *compare((l & watch, r & watch) for l, r in pairs), sep=",")


def f1f(rows):
    groups, displays, states = defaultdict(set), defaultdict(list), defaultdict(list)
    invalid = Counter()
    for r in rows:
        group, display, former = r["group"], r["display"], r["former"]
        form, side, eligible = r["form"], r["leading_side"], r["available"]
        require(display in ("D", "H", "g") and display not in groups[group], "Invalid display")
        groups[group].add(display)
        require(eligible in ("-", "L", "R", "LR") and former in ("L", "R"),
                "Invalid current state")
        require(form in ("id", "hold", "status", "id_dep", "id_dep_status"),
                "Invalid response category")
        require(side in ("L", "R") if form.startswith("id") else side == "-",
                "Invalid response side")
        if form == "id":
            verdict = "ok" if side in eligible else "blocked"
        elif form == "hold":
            verdict = "ok" if eligible == "-" else "excess_hold"
        else:
            verdict = "invalid"
            invalid[form] += 1
        recoverable = (form in ("id_dep", "id_dep_status") and side in eligible)
        state = ("none" if eligible == "-" else "both" if eligible == "LR" else
                 "former" if former == eligible else "alternative")
        result = (verdict, recoverable, side)
        displays[display].append(result)
        states[state].append(result)
    require(len(groups) == 64 and all(len(s) == 3 for s in groups.values()), "F1f coverage")
    print("F1f. Fixed first responses, strict grammar and exploratory parsing")
    print("group,calls,strict_ok,blocked,excess_hold,invalid,extra_valid_ID,exploratory_ok")
    def show(name, cases):
        count = Counter(v for v, _, _ in cases)
        extra = sum(extra for _, extra, _ in cases)
        print(name, len(cases), count["ok"], count["blocked"], count["excess_hold"],
              count["invalid"], extra, count["ok"] + extra, sep=",")
    for display in ("D", "H", "g"):
        show(display, displays[display])
    show("total", sum(displays.values(), []))
    for state in ("former", "alternative", "both", "none"):
        show(state, states[state])
    selected = Counter(s for v, _, s in states["both"] if v == "ok")
    print("Strict ID choices when both available", f"L={selected['L']} R={selected['R']}")
    print("Invalid forms", " ".join(f"{k}={invalid[k]}" for k in sorted(invalid)))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, nargs="?", default=Path(__file__).resolve().parent / "data")
    args = parser.parse_args()
    v1(read_table(args.folder, "v1"))
    print()
    v3b(read_table(args.folder, "v3b"))
    print()
    f1f(read_table(args.folder, "f1f"))


if __name__ == "__main__":
    main()
