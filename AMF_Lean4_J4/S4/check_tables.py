"""Check the saved CSVs and exhaust all reachable survivor sets per goal."""
import csv
import itertools
import json
from collections import Counter
from math import prod
from pathlib import Path

DATA = Path(__file__).resolve().parent / 'data'
BASE = DATA.parent.parent / 'S1/data'
AX = frozenset({'propext', 'Quot.sound', 'Classical.choice'})


def rows(path):
    with path.open(encoding='utf-8-sig', newline='') as f:
        return list(csv.DictReader(f))


def names(x):
    return frozenset(x.split()) - {'-'}


def fmt(s):
    return ' '.join(sorted(s)) or '-'


def active_masks(supports):
    """Each name is either permitted or banned. Deduplicate equal survivor sets."""
    masks = {frozenset(supports)}
    for n in sorted(set().union(*supports.values())):
        allowed = frozenset(p for p, d in supports.items() if n not in d)
        masks |= {m & allowed for m in masks}
    return masks


def subpools(ids):
    for k in range(len(ids) + 1):
        yield from map(frozenset, itertools.combinations(ids, k))


def solutions(ids, demands):
    needed = set(demands) - {frozenset()}
    return {s for s in subpools(ids) if all(s & m for m in needed)}


def optimum(feasible):
    size = min(map(len, feasible))
    return [size, sum(len(s) == size for s in feasible)]


def verify():
    goals = [r['goal'] for r in rows(BASE / 'goals.csv')]
    base = rows(BASE / 'proofs.csv')
    types = json.loads((BASE / 'types.json').read_text(encoding='utf-8'))
    d, a = {}, {}
    for row in base:
        p = f"candidate_{row['goal']}_{row['action']}"
        d[p], a[p] = names(row['tracked']), names(row['axiom_set'])
        assert a[p] == d[p] & AX
    assert len(set(goals)) == len(goals) == 40 and len(base) == len(d) == 85
    new = rows(DATA / 'terms.csv')
    terms = {(x['seed'], names(x['requested'])): x for x in new}
    labels = rows(DATA / 'classes.csv')
    review = {(x['goal'], names(x['exact'])): x for x in labels}
    totals = rows(DATA / 'subpools.csv')
    assert len(terms) == len(new) == len({x['fresh_id'] for x in new}) == 50
    assert len(review) == len(labels) == 70 and len(totals) == 40

    seen, groups, lost_goals, changed = set(), set(), set(), set()
    records, shape, status = [], Counter(), Counter()
    for g in sorted(goals):
        ids = [p for p in d if p.startswith('candidate_' + g + '_')]
        masks = active_masks({p: d[p] for p in ids})
        ban = solutions(ids, masks)
        # One selected seed per minimal support. Check this selection by enumeration.
        best = {s for s in ban if len(s) == min(map(len, ban))}
        minimal = set().union(*best)
        chosen = min(best, key=lambda s: sorted(s))
        fixed, generated, forbidden, cover, tags = [], [], [], [], []
        changed_here = 0
        for t in {a[p] for p in ids}:
            groups.add((g, t))
            orig = frozenset(p for p in ids if a[p] == t)
            tags.append(orig)
            fixed.extend([m & orig for m in masks])
            assert len(orig) in (1, 2)
            if len(orig) == 1:
                shape['single'] += 1
            else:
                x, y = map(d.get, orig)
                shape['equal' if x == y else 'strict' if x < y or y < x else 'incomparable'] += 1

            lost = not (orig & chosen)
            if lost:
                lost_goals.add(g)
            made = {p: d[p] for p in orig}
            for p in ids:
                if not a[p] < t:
                    continue
                seen.add((p, t))
                z = terms[p, t]
                made[p] = names(z['actual_D'])
                role = 'yes' if p in chosen else 'tie' if p in minimal else 'nonminimal'
                assert z['goal'] == g and z['type_sha256'] == types[p]
                assert z['fresh_id'] == 'aug_' + p.removeprefix('candidate_') + '_' + str(len(t))
                assert z['requested'] == fmt(t) and z['added'] == fmt(t - a[p])
                assert z['actual_D'] == fmt(d[p] | t) and int(z['monitored_n']) == len(made[p])
                assert z['lost'] == ('yes' if lost else 'no') and z['selected_seed'] == role

            # Every old candidate of tag t occurs unchanged in made. At any ban
            # its old survivors are precisely the generated survivors intersected with orig.
            gen_masks = active_masks(made)
            generated.extend(gen_masks)
            cover.extend(m for m in gen_masks if m & orig)
            extra = {m for m in gen_masks if m and not m & orig}
            forbidden.extend(extra)
            assert all(bool(m & chosen) == bool(m) for m in gen_masks)
            if extra:
                changed.add(g)
                changed_here += 1
            status[lost, bool(extra)] += 1

            x = review[g, t]
            assert x['exact'] == fmt(t) and int(x['original_count']) == len(orig)
            assert int(x['absent_in_K']) == lost and x['all_old_yes_covered'] == '1'
            assert int(x['new_yes']) == bool(extra)
            # Enumerate single-name bans too. Equality here is specific to this pool.
            single = {name for name in set().union(*(d[p] for p in orig))
                      if all(name in d[p] for p in orig)
                      and any(name not in made[p] for p in chosen if p in made)}
            assert fmt(single) == x['all_single_name_witnesses'] and bool(single) == bool(extra)
            if extra:
                name = min(single)
                seed = min(p for p in chosen if p in made and name not in made[p])
                assert x['one_ban'] == name and x['seed'] == seed
            else:
                assert x['one_ban'] == x['seed'] == ''

        # All solutions, including nonoptimal ones, must agree for these three policies.
        gen = solutions(ids, generated)
        positive = solutions(ids, cover)
        assert ban == gen == positive
        replay = {s for s in positive if all(not s & m for m in forbidden)}
        assert bool(replay) == (changed_here == 0)
        records.append([g, len(ids), len(tags), *optimum(ban),
                        *optimum(solutions(ids, tags)), *optimum(solutions(ids, fixed)),
                        *optimum(gen), *optimum(positive), changed_here, len(replay)])

    assert groups == set(review) and seen == set(terms)
    header = 'goal IDs tags bans n_bans exact n_exact both n_both gen n_gen cover n_cover changed_classes feasible_subpools'
    assert list(totals[0]) == header.split()
    assert [list(x.values()) for x in totals] == [list(map(str, z)) for z in records]
    assert shape == {'single': 55, 'strict': 6, 'equal': 8, 'incomparable': 1}
    assert status == {(True, True): 19, (False, True): 13, (False, False): 38}
    assert len(changed) == 24 and len(lost_goals) == 14
    assert Counter(x['selected_seed'] for x in new) == {'yes': 35, 'tie': 3, 'nonminimal': 12}
    assert all(v in d['candidate_n20_' + h] for v, h in [('And.left', 'grind'), ('And.right', 'split')])
    assert not names(terms['candidate_n20_simp', AX]['actual_D']) & {'And.left', 'And.right'}
    assert review['n07', frozenset({'propext'})]['one_ban'] == 'Eq.symm'
    for i, (label, expected) in enumerate([
        ('bans', (51, 32)), ('exact only', (70, 32768)), ('fixed both', (71, 256)),
        ('generated both', (51, 32)), ('old YES covered', (51, 32))
    ]):
        total = (sum(z[3+2*i] for z in records), prod(z[4+2*i] for z in records))
        assert total == expected
        print(f'{label}: {total[0]} IDs, {total[1]} optima')
    print('50 extensions. 19/19 missing classes covered. New YES in 19 + 13 = 32/70 classes.')
    print('24 goals have no seed subpool that reproduces the fixed answers.')
