"""Enumerate portfolios using bans, one additional profile or all profiles."""
import csv
from pathlib import Path
from collections import defaultdict, Counter
from math import prod
if not __debug__: raise SystemExit('Please enable assertions.')
groups=defaultdict(list)
with (Path(__file__).resolve().parent/'data/proofs.csv').open(encoding='utf-8') as f:
    for r in csv.DictReader(f):
        groups[r['goal']].append((r['action'],r['axiom_set'],set(r['tracked'].split())-{'-'}))
results=defaultdict(list)
deltas=[];single=[]; histogram=Counter(); unequal=[]; incomparable=[]
for goal,P in sorted(groups.items()):
    full=(1<<len(P))-1
    masks=individual={full}
    for x in sorted(set.union(*(s for _,_,s in P))):
        hit=sum(1<<i for i,(_,_,s) in enumerate(P) if x in s)
        individual=individual|{full&~hit}
        masks=masks|{m&~hit for m in masks}
    tags={t:sum(1<<i for i,(_,a,_) in enumerate(P) if a==t) for t in {a for _,a,_ in P}}
    for t in tags:
        deps=[s for _,a,s in P if a==t]
        assert len(deps)<=2
        if len(deps)==1:histogram['single']+=1
        elif deps[0]==deps[1]:histogram['equal']+=1
        elif deps[0]<deps[1] or deps[1]<deps[0]:histogram['proper']+=1
        else:histogram['incomparable']+=1;incomparable.append(goal)
    def feasible(ms,ts):
        req={m&t for m in ms for t in ts}-{0}
        return {k for k in range(full+1) if all(k&r for r in req)}
    assert feasible(masks,tags.values())==feasible(individual,tags.values())
    for key,ms,ts in [('bans',masks,[full]),('extra',masks,[full,tags.get('propext',0)]),
                      ('exact+bans',masks,tags.values()),('singleton',individual,[full])]:
        sizes=[k.bit_count() for k in feasible(ms,ts)]
        results[key].append((min(sizes),sizes.count(min(sizes))))
    if results['bans'][-1][0]!=results['extra'][-1][0]:deltas.append(goal)
    if results['bans'][-1][0]!=results['singleton'][-1][0]:single.append(goal)
summary={k:(sum(n for n,w in v),prod(w for n,w in v)) for k,v in results.items()}
assert summary['bans']==(51,32) and summary['extra']==(55,128) and summary['exact+bans']==(71,256)
assert summary['singleton'][0]==49 and single==['n34','n35']
assert histogram==dict(single=55,equal=8,proper=6,incomparable=1) and incomparable==['n20']
assert deltas==['n07','n08','n10','n13']
print('Profile composition',dict(histogram),'incomparable',incomparable)
print('Bans with one extra profile',deltas,'relative to single bans',single)
print('PASS. Minima and optimal choices',summary)
