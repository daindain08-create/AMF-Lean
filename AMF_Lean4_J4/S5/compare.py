"""Check coverage by containment, then regenerate the three S5 certificate tables."""
import csv
from collections import Counter
from itertools import combinations
from run_copy import D, A, fmt, parse, replay

# Minimum retained IDs, optima, changed classes and goals (first optimum),
# then goals with no selection reproducing both answers.
EXPECTED = {
    'registered': (71, 256, 0, 0, 0),
    'extend': (51, 32, 32, 24, 24),
    'plain': (42, 512, 62, 37, 37),
    'crea': (39, 512, 67, 38, 38),
    'ideal': (38, 512, 67, 38, 38),
}


def read(label, data):
    with (data / f'runs_{label}.csv').open(newline='', encoding='utf-8') as f:
        rows = list(csv.DictReader(f))
    cases = {(r['seed'], parse(r['t'])): r for r in rows}
    assert len(rows) == len(cases) == 135
    assert set(cases) == {(p, A[q]) for pool in D.values() for p in pool for q in pool if A[p] <= A[q]}
    counts = Counter(r['status'] for r in rows)
    expected = ({'only_axioms': 112, 'residual': 21, 'unsupported': 2} if label == 'crea'
                else {'only_axioms': 111, 'unsupported': 24})
    assert counts == expected
    for (p, t), r in cases.items():
        assert r['goal'] in D and r['base_D'] == fmt(D[r['goal']][p] | t)
        assert r['t'] == fmt(t)
        if r['status'] in ('only_axioms', 'residual'):
            copied = parse(r['actual_D'])
            assert r['actual_D'] == fmt(copied)
            assert copied & replay.AX == t
            assert (copied == t) == (r['status'] == 'only_axioms')
            assert int(r['copies']) > 0 and not r['comment']
        else:
            assert r['status'] == 'unsupported' and not r['copies'] and not r['actual_D']
            if label == 'crea':
                assert p in ('candidate_n16_grind', 'candidate_n17_grind')
                assert r['comment'] == 'cannot copy Lean.Grind.OrderedRing.mk'
            else:
                assert r['comment'] == 'cannot copy ByteArray.IsValidUTF8.intro'
    demo = {(p.split('_')[-1], len(t)): (len(parse(r['base_D'])), len(parse(r['actual_D'])), int(r['copies']))
            for (p, t), r in cases.items() if r['goal'] == 'n20'}
    assert demo == {('simp', 1): (5, 1, 7), ('grind', 3): (17, 3, 49),
                    ('split', 3): (15, 3, 32), ('simp', 3): (7, 3, 7)}
    print(label, dict(counts), 'n20 S/G/T/S+ 5->1 17->3 15->3 7->3')
    return cases


def outputs(g, p, t, policy, records):
    """Return possible outputs for a single seed and requested profile."""
    if policy == 'registered':
        if A[p] == t:
            yield 'keep', D[g][p]
        return
    if not A[p] <= t:
        return
    if policy == 'ideal':
        # A support equal to t subsumes every output at that profile.
        yield 'ideal', t
        return
    yield ('keep' if A[p] == t else 'extend'), D[g][p] | t
    if policy in records:
        r = records[policy][p, t]
        if r['status'] in ('only_axioms', 'residual'):
            yield 'copy', parse(r['actual_D'])


def covers(new, old):
    # If no new support fits inside d, ban all names outside d.
    return all(any(a == b and e <= d for a, e in new) for b, d in old)


def subsets(ids):
    for n in range(len(ids) + 1):
        yield from combinations(sorted(ids), n)


def obstruction(pool, seed, menu):
    """Exhibit a request on which retaining just this seed cannot suffice."""
    for q in sorted(pool):
        outs = menu[seed, A[q]]
        if any(h <= pool[q] for _, h in outs):
            continue
        bans = set()
        if outs:
            diffs = [set(h - pool[q]) for _, h in outs]
            common = set.intersection(*diffs)
            bans = {min(common)} if common else {min(diff) for diff in diffs}
        assert not bans & pool[q] and all(bans & h for _, h in outs)
        return [seed, q, fmt(A[q]), 'ban' if outs else 'no profile', fmt(bans)]
    raise AssertionError(seed)


def save(path, columns, rows):
    with path.open('w', newline='', encoding='utf-8') as f:
        writer = csv.writer(f)
        writer.writerow(columns.split())
        writer.writerows(rows)


def check(data, outdir):
    assert __debug__
    records = {k: read(k, data) for k in ('crea', 'plain')}
    summary, ledger, rejects = [], [], []
    for policy, expected in EXPECTED.items():
        total = impossible = nchanged = goals_changed = subpools = 0
        ways = 1
        for g, pool in D.items():
            tags = sorted(set(A[q] for q in pool), key=fmt)
            orig = {(A[q], pool[q]) for q in pool}
            menu = {(p, t): list(outputs(g, p, t, policy, records)) for p in pool for t in tags}
            solutions = []
            equal = 0
            for keep in subsets(pool):
                subpools += 1
                generated = {(t, h) for p in keep for t in tags for _, h in menu[p, t]}
                if covers(generated, orig):
                    solutions.append((keep, generated))
                    equal += covers(orig, generated)
            impossible += equal == 0
            best, selected = solutions[0]
            n = len(best)
            ways_g = sum(len(k) == n for k, _ in solutions)
            total += n
            ways *= ways_g
            change = [fmt(t) for t in tags if not covers(orig, {x for x in selected if x[0] == t})]
            nchanged += len(change)
            goals_changed += bool(change)
            summary.append([g, policy, len(pool), len(tags), n, ways_g, ' '.join(best), equal,
                            len(change), ' / '.join(change)])
            # One certificate per old ID. Prefer the unmodified or extended path when it suffices.
            for q in sorted(pool):
                t = A[q]
                witnesses = [(len(h), p, kind, h) for p in best for kind, h in menu[p, t] if h <= pool[q]]
                _, p, kind, h = min(witnesses, key=lambda z: (z[2] == 'copy', z[0], z[1]))
                ledger.append([policy, g, q, fmt(t), p, kind, len(pool[q]), len(h), fmt(h), fmt(h - pool[q])])
            if n > 1:
                for p in sorted(pool):
                    rejects.append([policy, g] + obstruction(pool, p, menu))
        assert subpools == 230
        assert (total, ways, nchanged, goals_changed, impossible) == expected
        print(policy, 'seeds', total, 'optima', ways, 'new YES classes', nchanged,
              'in', goals_changed, 'goals (first optimum). Goals with no replay:', impossible)
    save(outdir / 'by_goal.csv', 'goal policy pool tags minimum optimal_subpools first_optimum '
         'full_replay_subpools new_yes_classes_first profiles_with_new_yes_first', summary)
    save(outdir / 'coverage.csv', 'policy goal original t seed action original_size witness_size '
         'witness_D witness_minus_original', ledger)
    save(outdir / 'one_seed_objections.csv', 'policy goal seed old_survivor t obstruction banned', rejects)
