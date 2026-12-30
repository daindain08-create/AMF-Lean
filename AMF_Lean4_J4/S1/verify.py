"""Run python3 verify.py to audit the stored J0 sets. No Lean invocation."""
import csv
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise SystemExit('Run Python without -O so the checks are active.')


def read(name):
    with (Path(__file__).resolve().parent / 'data' / name).open(
            encoding='utf-8', newline='') as f:
        return list(csv.DictReader(f))


def names(s):
    assert s and len(s.split()) == len(set(s.split()))
    return frozenset() if s == '-' else frozenset(s.split())


# Candidate IDs are local to each goal. CSV row order breaks ties.
pools = {row['goal']: {} for row in read('goals.csv')}
assert list(pools) == ['n%02d' % i for i in range(1, 41)]
for row in read('proofs.csv'):
    pool, action = pools[row['goal']], row['action']
    assert action and action not in pool
    pool[action] = (names(row['axiom_set']), names(row['tracked']))
assert sum(map(len, pools.values())) == 85
assert [g for g in pools if not pools[g]] == ['n05', 'n24']


def available(pool, subset, profile, banned):
    return [q for q in subset if (profile is None or pool[q][0] == profile)
            and pool[q][1].isdisjoint(banned)]


def minimum(pool, exact, bans):
    # For each original p ask the strongest permitted request it can meet.
    # For arbitrary bans this excludes every monitored name outside D(p).
    # Any survivor must therefore use a subset of D(p), so it also works
    # under every weaker ban p could meet. Equal profiles are required
    # only in the exact policies. A subpool cannot create new availability.
    universe = set().union(*(d for a, d in pool.values()))
    requests = [(a if exact else None, universe - d if bans else set())
                for a, d in pool.values()]
    for size in range(len(pool) + 1):
        for subset in combinations(pool, size):
            if all(available(pool, subset, a, b) for a, b in requests):
                return subset
    raise AssertionError('Full pool failed')


totals = [0, 0, 0]
missing = {}
extra = []
first_losses = []
print('Goal  All  Bans  Exact  Both  Lost profiles after bans-only pruning')
for goal, pool in pools.items():
    ban = minimum(pool, False, True)
    one = minimum(pool, True, False)
    both = minimum(pool, True, True)
    totals = [x + len(s) for x, s in zip(totals, (ban, one, both))]
    profiles = {a for a, d in pool.values()}
    assert len(one) == len(profiles)
    lost = profiles - {pool[q][0] for q in ban}
    if lost:
        missing[goal] = len(lost)
    if len(both) > len(one):
        extra.append(goal)
    # Recheck the specific policy "first per profile" for arbitrary bans.
    # Failure here need not imply that extra storage is necessary.
    first = tuple(next(q for q in pool if pool[q][0] == a)
                  for a in profiles)
    assert set(first) == set(one)
    universe = set().union(*(d for a, d in pool.values()))
    if any(not available(pool, first, a, universe - d) for a, d in pool.values()):
        first_losses.append(goal)
    print(f'{goal:4} {len(pool):4} {len(ban):5} {len(one):6} {len(both):5} {len(lost):7}')

assert totals == [51, 70, 71]
assert (sum(missing.values()), len(missing)) == (19, 14)
assert extra == ['n20']
assert first_losses == ['n20', 'n25']
print('Totals: 85 candidates, 51 bans only, 70 exact only, 71 both.')
print('Bans-only pruning loses 19 profiles over 14 goals.')
print('First per profile loses options at n20 and n25. Only n20 needs an extra ID.')

profile = names('Classical.choice Quot.sound propext')
for goal in ('n20', 'n25'):
    pool = pools[goal]
    answers = [available(pool, pool, profile, b) for b in
               (set(), {'And.left'}, {'And.right'}, {'And.left', 'And.right'})]
    assert answers[:2] == [['grind', 'split'], ['split']]
    if goal == 'n20':
        assert answers[2:] == [['grind'], []]
    else:
        assert answers[2:] == [['split'], ['split']]
        assert pool['split'][1] < pool['grind'][1]
    print(goal, 'three axioms, bans none / left / right / both:', answers)
print('PASS. Checks concern the supplied CSV data only.')
