#!/usr/bin/env python3
"""Enumerate minimum proof pools and vary the monitored names in the S1 tables.

Usage (Python 3.10+, standard library only)
    python3 sensitivity.py S1
    python3 sensitivity.py S1 --details per_goal.csv
    python3 sensitivity.py S1 --pools bans > pools.txt

S1 contains data/goals.csv and data/proofs.csv. Each (goal, action) is a
proof ID. A ban disables a row if it intersects the row's tracked names.
An exact request selects rows with a specified axiom_set. Changing which
names can be banned always leaves the axiom_set labels fixed.

For each goal use one bit per proof row. A name's effect is the bit mask
of disabled rows. A ban's effect is the OR of its name masks. Enumerating
distinct OR results represents even the full power set of names exactly.
An admissible pool intersects every nonempty set of surviving candidates.
Local optimization is exhaustive, so the method is for small row counts
per goal. Global minima form the Cartesian product of all local optima.
The script checks the supplied tables only. It does not run Lean.
All results are computed from the input, then compared with the S1
reference values. A failed check raises an error even under python -O.
"""

import argparse
import csv
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
from pathlib import Path

AXIOMS = frozenset(("Classical.choice", "Quot.sound", "propext"))
POLICIES = ("bans", "profile", "joint")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def names(field):
    if field == "-":
        return frozenset()
    items = field.split()
    require(items and "-" not in items and len(items) == len(set(items)),
            f"Invalid name set {field!r}")
    return frozenset(items)


def records(path, fields):
    with path.open(newline="", encoding="utf-8-sig") as source:
        reader = csv.DictReader(source)
        require(reader.fieldnames == fields, f"Unexpected columns in {path}")
        for row in reader:
            require(None not in row and all(s and s.strip() for s in row.values()),
                    f"Malformed line {reader.line_num} in {path}")
            yield row


@dataclass(frozen=True)
class Row:
    action: str
    profile: frozenset
    tracked: frozenset


def read_s1(path):
    data = path / "data"
    table = {}
    for r in records(data / "goals.csv", ["goal", "statement"]):
        g = r["goal"]
        require(g not in table, f"Duplicate goal {g}")
        table[g] = []
    seen = set()
    for r in records(data / "proofs.csv", ["goal", "action", "axiom_set", "tracked"]):
        g, action = r["goal"], r["action"]
        require(g in table and (g, action) not in seen, f"Unknown or duplicate ID {g}/{action}")
        seen.add((g, action))
        p = Row(action, names(r["axiom_set"]), names(r["tracked"]))
        require(p.profile == p.tracked & AXIOMS, f"Inconsistent profile at {g}/{action}")
        table[g].append(p)
    require(set(table) == {f"n{i:02d}" for i in range(1, 41)}, "Unexpected S1 goal IDs")
    require(len(seen) == 85 and max(map(len, table.values())) == 4, "Unexpected S1 proof counts")
    return table


def closure(effects):
    """Return a shortest example ban for every reachable disabled mask."""
    witnesses = {0: ()}
    for name, effect in sorted(effects.items()):
        for disabled, ban in list(witnesses.items()):
            new = disabled | effect
            if new not in witnesses or len(witnesses[new]) > len(ban) + 1:
                witnesses[new] = ban + (name,)
    return witnesses


def requests(groups, disabled):
    """Empty survivor sets are always preserved when rows are deleted."""
    return frozenset(g & ~d for g in groups for d in disabled if g & ~d)


@lru_cache(maxsize=None)
def solve(n, obligations):
    """Return every minimum hitting set, in the local row numbering."""
    best = []
    for size in range(n + 1):
        for subset in combinations(range(n), size):
            mask = sum(1 << i for i in subset)
            if all(mask & group for group in obligations):
                best.append(mask)
        if best:
            return tuple(best)
    raise ValueError("No feasible pool, even using every row")


class Goal:
    def __init__(self, rows):
        self.rows = rows
        self.all_rows = (1 << len(rows)) - 1
        self.groups = defaultdict(int)
        self.effects = defaultdict(int)
        for i, row in enumerate(rows):
            self.groups[row.profile] |= 1 << i
            for name in row.tracked:
                self.effects[name] |= 1 << i
        self.witnesses = closure(self.effects)
        self.obligations = {
            "bans": requests([self.all_rows], self.witnesses),
            "profile": requests(self.groups.values(), [0]),
            "joint": requests(self.groups.values(), self.witnesses),
        }
        self.pools = {k: solve(len(rows), obs) for k, obs in self.obligations.items()}

    def labels(self, mask):
        return " ".join(p.action for i, p in enumerate(self.rows) if mask & (1 << i)) or "-"


def bounds(choices):
    always = ever = choices[0]
    for s in choices[1:]:
        always &= s
        ever |= s
    return always, ever


def summarize(goals, policy):
    choices = [goal.pools[policy] for goal in goals.values()]
    minimum = sum(c[0].bit_count() for c in choices)
    always, ever = zip(*(bounds(c) for c in choices))
    result = (minimum, prod(map(len, choices)), sum(m.bit_count() for m in always),
              sum(m.bit_count() for m in ever))
    print(f"{policy:8} {result[0]:7} {result[1]:10} {result[2]:12} {result[3]:6}")
    reference = {"bans": (51, 32, 46, 56), "profile": (70, 32768, 55, 85),
                 "joint": (71, 256, 63, 79)}
    require(result == reference[policy], f"S1 {policy} summary differs from reference")


def enumerate_pools(goals, policy):
    """Stream a Cartesian product. Each tuple has one mask per goal."""
    return product(*(g.pools[policy] for g in goals.values()))


def report_losses(goals):
    """Compare the exact-profile requests lost by all minimum bans-only pools."""
    counts = Counter()
    common = None
    union = set()
    # Inclusion-minimal nonempty survivor sets are the irredundant
    # requirements. Losing one also loses any request with this survivor set.
    joint = {g: [r for r in goal.obligations["joint"]
                 if not any(t != r and t & r == t for t in goal.obligations["joint"])]
             for g, goal in goals.items()}
    joint_losses = Counter()
    for pool in enumerate_pools(goals, "bans"):
        lost = {(g, profile) for (g, goal), mask in zip(goals.items(), pool)
                for profile, group in goal.groups.items() if not mask & group}
        missed = sum(not mask & r for g, mask in zip(goals, pool) for r in joint[g])
        joint_losses[missed] += 1
        union.update(lost)
        common = lost if common is None else common & lost
        counts[len(lost), len({g for g, _ in lost})] += 1
    for (pairs, affected), count in sorted(counts.items()):
        print(f"{count} bans-only optima lose {pairs} (goal, profile) pairs on {affected} goals.")
    print(f"Lost pairs common to all optima {len(common)}, in at least one {len(union)}.")
    for missed, count in sorted(joint_losses.items()):
        print(f"{count} bans-only optima miss {missed} inclusion-minimal joint survivor sets.")
    require(counts == {(19, 14): 32} and common == union and joint_losses == {20: 32},
            "S1 losses differ from reference")
    print("Lost pairs by exact profile, counting each distinct pair once across all optima")
    for profile in sorted({a for _, a in union}, key=lambda p: sorted(p)):
        ids = sorted(g for g, a in union if a == profile)
        print(f"  {' '.join(sorted(profile)) or '-'} ({len(ids)})  {', '.join(ids)}")


def sensitivity(goals, monitors):
    """Check all single omissions and all one- and two-name additions.

    Under an exact request, a name affecting a whole profile or none of
    that profile cannot distinguish two eligible rows. Drop only these
    uniformly acting bits from the local computation. All names remain
    in the outer enumeration, including names with no effect anywhere.
    """
    variable = []
    fixed = 0
    for g, goal in goals.items():
        base = goal.pools["profile"][0].bit_count()
        masks = {}
        for name, disabled in goal.effects.items():
            partial = sum(group & disabled for group in goal.groups.values()
                          if 0 < (group & disabled) < group)
            if partial:
                masks[name] = partial
        require(not (AXIOMS & masks.keys()), f"An axiom separates a profile at {g}")
        if masks:
            variable.append((goal, masks))
        else:
            fixed += base

    def local(goal, effects):
        disabled = closure(dict(enumerate(set(effects) - {0})))
        best = solve(len(goal.rows), requests(goal.groups.values(), disabled))
        return best[0].bit_count()

    def score(added=None, removed=None):
        total = fixed
        for goal, masks in variable:
            if added is None:
                effects = (mask for name, mask in masks.items() if name != removed)
            else:
                effects = (masks.get(name, 0) for name in added)
            total += local(goal, effects)
        return total

    full, base = score(), score(())
    require(full == sum(x.pools["joint"][0].bit_count() for x in goals.values()),
            "Full-monitor projection failed")
    require(base == sum(x.pools["profile"][0].bit_count() for x in goals.values()),
            "Axiom-only projection failed")
    print(f"Joint minimum with fixed profiles, axioms only {base}, all names {full}.")
    for remove, width, origin, reference in [
            (True, 1, full, {("And.right",)}),
            (False, 1, base, set()),
            (False, 2, base, {("And.left", "And.right"), ("And.right", "Classical.not_imp"),
                              ("And.right", "Classical.not_not")})]:
        label = "Remove one from all" if remove else f"Add {width} to axioms"
        histogram = Counter()
        changes = []
        for selection in combinations(monitors, width):
            value = score(removed=selection[0]) if remove else score(selection)
            histogram[value] += 1
            if value != origin:
                changes.append((selection, value))
        trials = sum(histogram.values())
        require(trials == comb(len(monitors), width), f"Incomplete sweep for {label}")
        print(f"{label} ({trials} tests), minimum -> frequency  {dict(sorted(histogram.items()))}")
        for selection, value in changes:
            print(f"  {', '.join(selection)} -> {value}")
        require(set(histogram) <= {base, full} and {names for names, _ in changes} == reference,
                f"S1 sensitivity differs from reference for {label}")


def check_single_bans(goals):
    fewer = []
    totals = Counter()
    for g, goal in goals.items():
        single = {0, *goal.effects.values()}
        for policy, groups in [("bans", [goal.all_rows]), ("joint", goal.groups.values())]:
            limited = solve(len(goal.rows), requests(groups, single))
            totals[policy] += limited[0].bit_count()
            if policy == "bans" and limited[0].bit_count() < goal.pools[policy][0].bit_count():
                fewer.append(g)
    print(f"At most one ban, unrestricted profile {totals['bans']}, exact profile {totals['joint']}.")
    print("Smaller bans-only minima with at most one ban:", ", ".join(fewer) or "none")
    require(totals == {"bans": 49, "joint": 71} and set(fewer) == {"n34", "n35"},
            "S1 single-ban results differ from reference")
    goal = goals["n34"]
    limited = solve(len(goal.rows), requests([goal.all_rows], {0, *goal.effects.values()}))
    for mask in limited:
        missed = [(len(ban), ban, goal.all_rows & ~disabled)
                  for disabled, ban in goal.witnesses.items()
                  if goal.all_rows & ~disabled and not mask & ~disabled]
        require(missed and min(missed)[0] >= 2, "Expected a multiple-ban witness for n34")
        _, ban, remaining = min(missed)
        require(len(ban) == 2 and goal.labels(remaining) == "grind" and
                set(goal.labels(mask).split()) == {"simp", "omega"}, "Unexpected n34 witness")
        print(f"n34 retains [{goal.labels(mask)}] for single bans. "
              f"Banning [{', '.join(ban)}] leaves only [{goal.labels(remaining)}].")
    print("n34 optimum with arbitrary bans:", " | ".join(map(goal.labels, goal.pools["bans"])))


def write_details(goals, path):
    with path.open("x", encoding="utf-8", newline="") as output:
        writer = csv.writer(output)
        writer.writerow(["goal", "policy", "minimum", "count", "intersection", "union", "all_local_pools"])
        for g, goal in goals.items():
            for policy, choices in goal.pools.items():
                always, ever = bounds(choices)
                writer.writerow([g, policy, choices[0].bit_count(), len(choices), goal.labels(always),
                                 goal.labels(ever), " | ".join(map(goal.labels, choices))])


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("s1", type=Path, help="Unpacked S1 directory containing data/")
    parser.add_argument("--details", type=Path, help="Write a new CSV with all per-goal optima")
    parser.add_argument("--pools", choices=POLICIES, help="Also stream all global optima for this policy")
    args = parser.parse_args()
    goals = {g: Goal(rows) for g, rows in read_s1(args.s1).items()}
    universe = set().union(*(x.effects.keys() for x in goals.values()))
    require(AXIOMS <= universe, "Missing standard axiom in the tracked names")
    monitors = sorted(universe - AXIOMS)
    require(len(monitors) == 313, "Unexpected S1 non-axiom name count")
    print(f"{len(goals)} goals, {sum(len(x.rows) for x in goals.values())} rows, "
          f"{len(universe)} names, {len(monitors)} non-axiom monitors.")
    print("Policy   Minimum    Optima Intersection  Union")
    for policy in POLICIES:
        summarize(goals, policy)
    report_losses(goals)
    sensitivity(goals, monitors)
    check_single_bans(goals)
    if args.details:
        write_details(goals, args.details)
    if args.pools:
        for i, pool in enumerate(enumerate_pools(goals, args.pools), 1):
            ids = [f"{g}/{p.action}" for (g, goal), mask in zip(goals.items(), pool)
                   for j, p in enumerate(goal.rows) if mask & (1 << j)]
            print(f"{args.pools} {i}", *ids)


if __name__ == "__main__":
    main()
