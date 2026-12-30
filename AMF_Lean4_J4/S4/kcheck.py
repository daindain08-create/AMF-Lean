"""Intrinsic finite check for bounded bans, independent of the Lean pool."""
from itertools import combinations
if not __debug__: raise SystemExit('Use Python without -O.')
def subsets(xs):
    xs = tuple(xs)
    return [frozenset(z) for i in range(len(xs)+1) for z in combinations(xs,i)]
def feasible(pool,bans):
    def possible(q,b): return any(not p&b for p in q)
    return [q for q in subsets(pool) if all(possible(q,b)==possible(pool,b) for b in bans if possible(pool,b))]
P = set(map(frozenset,("a","b","ac")))
K = set(map(frozenset,("b","ac")))
bans = subsets("abc")
assert K in feasible(P,[b for b in bans if len(b)<=1])
assert K not in feasible(P,bans)
assert [b for b in bans if any(not p&b for p in P) and all(p&b for p in K)]==[frozenset("bc")]
seen = 0
for p in subsets(subsets("abc")):
    m = sum(not any(y<x for y in p) for x in p)
    for k in range(4):
        amt=min(map(len,feasible(p,[b for b in bans if len(b)<=k])))
        assert min(k+1,m)<=amt<=m
        seen+=1
print("PASS",seen,"pool/bound combinations over 3 names. Example K fails only for {b,c}.")
