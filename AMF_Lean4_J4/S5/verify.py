"""Independent enumeration via the effect of every finite ban on a set of outputs.

No import from the subset-comparison or copy-generation programs. A bit i in a
mask means the ith proof is blocked. Each name blocks a fixed set of proofs.
All possible ban effects are the closure of these masks under bitwise OR.
"""
import csv
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DATA = ROOT / 'data'
S1 = ROOT.parent / 'S1/data'
AX = frozenset(('Classical.choice', 'Quot.sound', 'propext'))


def read(path):
    with path.open(newline='', encoding='utf-8-sig') as f:
        return list(csv.DictReader(f))


def parse(text):
    return frozenset(text.split()) - {'-'}


def solve(ids, old, menus):
    """Return minimum size, number of minima, first minimum, gains and full replays."""
    orig = [old[p] for p in ids]
    family = [d for t, d in orig] + [d for p, t, d in menus]
    bans = {0}
    for x in frozenset().union(*family):
        k = sum(1 << i for i, support in enumerate(family) if x in support)
        bans |= {m | k for m in bans}
    reference = set()
    answers = {p: set() for p in ids}
    for m in bans:
        for i, (t, _) in enumerate(orig):
            if not (m >> i) & 1:
                reference.add((t, m))
        for i, (p, t, _) in enumerate(menus, len(orig)):
            if not (m >> i) & 1:
                answers[p].add((t, m))
    choices = []
    for n in range(len(ids) + 1):
        for k in combinations(sorted(ids), n):
            new = set().union(*(answers[p] for p in k))
            if reference <= new:
                choices.append((k, {t for t, _ in new - reference}))
    first, changes = choices[0]
    ways = sum(len(k) == len(first) for k, _ in choices)
    return len(first), ways, first, changes, sum(not gains for _, gains in choices)


def check():
    assert __debug__
    groups = {r['goal']: [] for r in read(S1 / 'goals.csv')}
    old = {}
    for row in read(S1 / 'proofs.csv'):
        g = row['goal']
        p = 'candidate_' + g + '_' + row['action']
        groups[g].append(p)
        old[p] = (parse(row['axiom_set']), parse(row['tracked']))
    assert len(old) == 85 and len(groups) == 40
    assert {g for g in groups if not groups[g]} == {'n05', 'n24'}
    recorded = {(r['policy'], r['goal']): r for r in read(DATA / 'by_goal.csv')}
    assert len(recorded) == 200
    for policy in ('registered', 'extend', 'plain', 'crea', 'ideal'):
        copies = {}
        if policy in ('plain', 'crea'):
            for row in read(DATA / f'runs_{policy}.csv'):
                if row['status'] == 'unsupported':
                    assert not row['actual_D'] and not row['copies']
                    continue
                assert row['status'] in ('only_axioms', 'residual')
                p, t, h = row['seed'], parse(row['t']), parse(row['actual_D'])
                assert (p, t) not in copies and h & AX == t
                copies[p, t] = h
        cost, ways, changed, changed_goals, failed = 0, 1, 0, 0, 0
        for g, ids in groups.items():
            profiles = {old[p][0] for p in ids}
            menu = []
            for p in ids:
                a, d = old[p]
                for t in profiles:
                    if not a <= t or (policy == 'registered' and a != t):
                        continue
                    menu.append((p, t, t if policy == 'ideal' else d | t))
                    if (p, t) in copies:
                        menu.append((p, t, copies[p, t]))
            m, count, roots, gains, replays = solve(ids, old, menu)
            r = recorded[policy, g]
            assert (m, count, roots) == (int(r['minimum']), int(r['optimal_subpools']),
                                         tuple(r['first_optimum'].split()))
            assert replays == int(r['full_replay_subpools'])
            assert len(gains) == int(r['new_yes_classes_first'])
            listed = r['profiles_with_new_yes_first']
            assert gains == ({parse(s) for s in listed.split(' / ')} if listed else set())
            cost += m
            ways *= count
            changed += len(gains)
            changed_goals += bool(gains)
            failed += not replays
            if policy == 'crea':
                for q in ids:
                    t, d = old[q]
                    assert any(p in roots and t == u and h <= d for p, u, h in menu)
                if g == 'n23':
                    om, gr = 'candidate_n23_omega', 'candidate_n23_grind'
                    assert set(roots) == set(ids) == {om, gr}
                    assert old[om][0] == AX - {'Classical.choice'} and old[gr][0] == AX
                    assert not any(p == gr and t == old[om][0] for p, t, h in menu)
                    outs = [h for p, t, h in menu if p == om and t == AX]
                    assert len(outs) == 2
                    separating = frozenset.intersection(*outs) - old[gr][1]
                    assert len(separating) == 8 and 'Nat.add_pos_right' in separating
                    print('n23 single-name obstructions:', ' '.join(sorted(separating)))
                else:
                    assert m == int(bool(ids))
        print('Ban masks', policy, 'seeds', cost, 'optima', ways, 'gains', changed,
              'classes in', changed_goals, 'goals. Goals with no replay:', failed)
    print('PASS 200 goal-policy checks. 39 seeds cover 85 roots. Both n23 seeds are necessary.')
