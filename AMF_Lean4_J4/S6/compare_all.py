"""Recompute all five policy rows and the v2 cover using exact support inclusion."""
import csv, io, math
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise SystemExit('Use Python without -O.')
here = Path(__file__).resolve().parent
root = here.parent
ax = {'Classical.choice', 'Quot.sound', 'propext'}


def read(path):
    with path.open(encoding='utf-8-sig', newline='') as stream:
        return list(csv.DictReader(stream))


def names(s):
    return frozenset(s.split()) - {'-'}


def fmt(s):
    return ' '.join(sorted(s)) or '-'


def table(header, rows):
    f = io.StringIO(newline='')
    w = csv.writer(f)
    w.writerow(header.split())
    w.writerows(rows)
    return f.getvalue().encode('utf-8')


def menu_for(policy, pools, filename):
    """Keep one row per option even if the monitored sets are identical."""
    out = {p: [] for ps in pools.values() for p in ps}
    for g, ps in pools.items():
        for p, (a, d) in ps.items():
            for t in sorted({b for b, _ in ps.values()}, key=fmt):
                if a == t:
                    out[p].append((t, d, 'keep'))
                elif a < t and policy != 'registered':
                    out[p].append((t, d | t, 'extend'))
    if filename:
        keys = {(p, t) for p, outputs in out.items() for t, _, _ in outputs}
        assert len(keys) == 135
        for r in read(root / 'S5/data' / filename):
            p, t = r['seed'], names(r['t'])
            keys.remove((p, t))
            a, d = pools[r['goal']][p]
            assert a <= t and r['base_D'] == fmt(d | t)
            if r['status'] == 'unsupported':
                assert not r['actual_D'] and not r['copies']
                continue
            h = names(r['actual_D'])
            assert h & ax == t and int(r['copies']) >= 1
            assert r['status'] == ('only_axioms' if t == h else 'residual')
            out[p].append((t, h, 'copy'))
        assert not keys
    return out


def covers(outputs, t, d):
    # To test necessity, ban all monitored names outside d.
    return any(u == t and h <= d for u, h in outputs)


def tables():
    pools = {r['goal']: {} for r in read(root/'S1/data/goals.csv')}
    for r in read(root/'S1/data/proofs.csv'):
        g = r['goal']
        p = 'candidate_' + g + '_' + r['action']
        a, d = names(r['axiom_set']), names(r['tracked'])
        assert a == (d & ax) and p not in pools[g]
        pools[g][p] = (a, d)
    assert len(pools) == 40 and sum(map(len, pools.values())) == 85
    summary, witnesses = [], []
    policies = [('registered', None), ('extend', None), ('plain', 'runs_plain.csv'),
                ('crea', 'runs_crea.csv'), ('v2', 'runs_v2.csv')]
    for policy, filename in policies:
        menu = menu_for(policy, pools, filename)
        count = gains = no_replay = tested = 0
        ways = 1
        for g, ps in sorted(pools.items()):
            orig = set(ps.values())
            profiles = sorted({t for t, _ in orig}, key=fmt)
            sols = []
            for k in range(len(ps) + 1):
                for choice in combinations(sorted(ps), k):
                    tested += 1
                    new = {(t, h) for p in choice for t, h, _ in menu[p]}
                    if all(covers(new, t, d) for t, d in orig):
                        changed = {t for t, h in new if not covers(orig, t, h)}
                        sols.append((choice, frozenset(changed)))
            best, gained = sols[0]
            opt = [(ks, diff) for ks, diff in sols if len(ks) == len(best)]
            assert all(len(diff) == len(gained) for _, diff in opt)
            full = sum(not diff for _, diff in sols)
            summary.append([g, policy, len(ps), len(profiles), len(best), len(opt),
                            ' '.join(best), full, len(gained),
                            ' / '.join(sorted(map(fmt, gained)))])
            count += len(best)
            ways *= len(opt)
            gains += len(gained)
            no_replay += not full
            if policy == 'v2':
                # Each old proof gets a witness drawn from the same optimal set.
                for q, (t, old_d) in sorted(ps.items()):
                    assert len(best) == 1
                    p, = best
                    assert any(u == t and h == t and kind == 'copy'
                               for u, h, kind in menu[p])
                    assert t <= old_d
                    witnesses.append([g, q, fmt(t), p, 'copy', len(old_d), len(t), fmt(t)])
        assert tested == 230
        stats = (sum(map(len, menu.values())), count, ways, gains, no_replay)
        print(policy, 'outputs, minimum, optima, gain classes, goals without full replay', stats)
        assert stats == {'registered': (85,71,256,0,0), 'extend': (135,51,32,32,24),
                         'plain': (246,42,512,62,37), 'crea': (268,39,512,67,38),
                         'v2': (270,38,512,67,38)}[policy]
    assert len(witnesses) == 85 and len({r[3] for r in witnesses}) == 38
    return {
        'by_goal.csv': table('goal policy pool tags minimum optimal_subpools first_optimum '
                             'full_replay_subpools new_yes_classes_first profiles_with_new_yes_first', summary),
        'coverage_v2.csv': table('goal original t seed action original_size witness_size witness_D', witnesses)
    }


if __name__ == '__main__':
    for filename, result in tables().items():
        assert result == (here/'data'/filename).read_bytes(), filename
    # The former hypothetical support pattern and the realized one agree on these summaries.
    previous = read(root/'S5/data/by_goal.csv')
    for r in previous:
        if r['policy'] == 'ideal':
            r['policy'] = 'v2'
    assert previous == read(here/'data/by_goal.csv')
    print('PASS five policy summaries and v2 coverage.')
