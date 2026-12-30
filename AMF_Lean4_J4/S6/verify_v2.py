"""Check recorded inputs using all ban effects, then decode the fixed certificate.
Run python3 -IB verify_v2.py. No Lean execution.
"""
import io
import ast, csv, re, sys
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

if not __debug__:
    raise SystemExit('Do not use -O')
C = Path(__file__).resolve().parent
J = C.parent

def read(path):
    with path.open(encoding='utf-8-sig', newline='') as f:
        return list(csv.DictReader(f))

def names(s):
    return frozenset(s.split()) - {'-'}

goals = {r['goal']: [] for r in read(J/'S1/data/goals.csv')}
old = {}
for r in read(J/'S1/data/proofs.csv'):
    g = r['goal']
    p = 'candidate_' + g + '_' + r['action']
    assert p not in old
    goals[g].append(p)
    old[p] = (g, names(r['axiom_set']), names(r['tracked']))
A = frozenset.union(*(a for g,a,d in old.values()))
assert len(goals) == 40 and len(old) == 85
assert A == {'Quot.sound','propext','Classical.choice'}
assert all((d & A) == a for g,a,d in old.values())
classes = {(g,a) for g,a,d in old.values()}
routes = {(p,t) for p,(g,a,d) in old.items() for j,t in classes if j == g and a <= t}
assert len(routes) == 135

def menu(path):
    out = defaultdict(list)
    seen = set()
    stats = Counter()
    for r in read(path):
        p,t = r['seed'],names(r['t'])
        g,a,d = old[p]
        assert g == r['goal'] and (p,t) not in seen and d|t == names(r['base_D'])
        seen.add((p,t))
        out[p].append((g,t,d|t))
        status = r['status']
        stats[status] += 1
        if status == 'unsupported':
            assert not r['actual_D'] and not r['copies']
        else:
            h = names(r['actual_D'])
            assert (h&A) == t and int(r['copies']) >= 1
            assert status == ('only_axioms' if h == t else 'residual')
            out[p].append((g,t,h))
    assert seen == routes
    print(path.name, dict(stats))
    return out

v1 = menu(J/'S5/data/runs_crea.csv')
v2 = menu(J/'S5/data/runs_v2.csv')
assert sum(map(len,v2.values())) == 270
assert all(Counter(v2[p]) == Counter((g,t,h) for j,t in classes if g == j and a <= t
                                     for h in [d|t,t]) for p,(g,a,d) in old.items())

# Calculate the exact set of possible verdicts per profile and local seed mask.
# Every name blocks a bit mask of rows. All bans therefore induce precisely
# the OR-closure of these masks. A ban on a name outside this union does nothing.
def requests(g, t, ps):
    records = [(k,p,d) for k,m in enumerate(({p:[old[p]] for p in ps},v1,v2))
               for p in ps for j,a,d in m[p] if a == t]
    blocks = defaultdict(int)
    for i,(_,_,d) in enumerate(records):
        for n in d:
            blocks[n] |= 1<<i
    possible = {0}
    for b in set(blocks.values()):
        possible |= {x|b for x in possible}
    effects = set()
    for ban in possible:
        avail = [0,0,0]
        for i,(k,p,_) in enumerate(records):
            if not (ban >> i) & 1:
                avail[k] |= 1<<ps.index(p)
        effects.add(tuple(avail))
    return effects

plans = [{},{}]
diff, extra_classes = [], []
all_gains = [[], []]
tried = 0
for g,ps in sorted(goals.items()):
    ps.sort()
    req = {t:requests(g,t,ps) for j,t in classes if j == g}
    opts = []
    tried += 2**len(ps)
    for k in (1,2):
        feasible = {}
        for mask in range(2**len(ps)):
            if any(row[0] and not row[k]&mask for rs in req.values() for row in rs):
                continue
            gain = frozenset((g,t) for t,rs in req.items() if any(not r[0] and r[k]&mask for r in rs))
            feasible[mask] = gain
        low = min(x.bit_count() for x in feasible)
        sol = [x for x in feasible if x.bit_count()==low]
        assert len({feasible[x] for x in sol}) == 1
        all_gains[k-1].append(feasible[sol[0]])
        opts.append(sol)
        plans[k-1][g] = [tuple(p for i,p in enumerate(ps) if (x>>i)&1) for x in sol]
    if opts[0] != opts[1]:
        diff.append(g)
    # Compare all v1 optimal plans to all v2 optimal plans.
    for t,rs in req.items():
        for x,y in product(*opts):
            assert not any((r[1]&x) and not (r[2]&y) for r in rs)
        extra = {any((r[2]&y) and not (r[1]&x) for r in rs) for x,y in product(*opts)}
        assert len(extra) == 1
        if extra == {True}:
            extra_classes.append((g,' '.join(sorted(t))))

assert tried == 230 and diff == ['n23']
print('Local subsets per policy:',tried,'(including empty pools); differing optimal selections:',diff)
solutions = []
for k,plan in enumerate(plans):
    sets = {frozenset(p for sub in choice for p in sub) for choice in product(*plan.values())}
    solutions.append(sets)
    gains = frozenset.union(*all_gains[k])
    assert {len(s) for s in sets} == {39-k} and len(sets) == 512
    print('v'+str(k+1), 'minimum',len(next(iter(sets))),'optima',len(sets),
          'same gained classes in every optimum',len(gains), 'goals',len({g for g,t in gains}))
    print('n23',plan['n23'])
assert all_gains[0] == all_gains[1] and len(gains) == 67
assert len(extra_classes) == 8 and len({g for g,t in extra_classes}) == 5
assert {s-{'candidate_n23_grind'} for s in solutions[0]} == solutions[1]
print('No v1 optimum allows a request lost under any v2 optimum.')
print('Newly feasible in v2 vs v1 across all optimum pairs:',len(extra_classes),sorted(extra_classes))
print('No gains vs original in v2:',sorted((g,sorted(t)) for g,t in classes-gains))
print('n23, exact Quot.sound propext, ban Nat.add_pos_right')
for k,m in enumerate([v1,v2]):
    allowed = [p for p in goals['n23'] if any(t=={'Quot.sound','propext'} and
               'Nat.add_pos_right' not in d for g,t,d in m[p])]
    assert allowed == (['candidate_n23_omega'] if k else [])
    print('v'+str(k+1),'admitted by',allowed)

# Decode the fixed Lean file independently using the S5 codebook, checking
# that no out-of-range bit or unmatched class/seed is silently discarded.
L = (C/'FixedCopyV2.lean').read_text(encoding='utf-8')
B = (J/'S5/Certificate/FixedCopy.lean').read_text(encoding='utf-8')
bit = {int(i):x for i,x in re.findall(r'^-- bit (\d+)\s+(\S+)$',B,re.M)}
tag = {int(i):(g,names(x)) for i,g,x in re.findall(r'^-- class (\d+)\s+(\S+)\s+(.+)$',B,re.M)}
assert set(bit)==set(range(316)) and set(tag)==set(range(70))
assert set(bit.values())==set.union(set(),*(d for g,a,d in old.values()))
assert set(tag.values())==classes

def unpack(row):
    c,b = row
    assert 0 <= b < (1<<len(bit))
    return (*tag[c],frozenset(n for i,n in bit.items() if b & (1<<i)))

def literal(key):
    [text] = re.findall('^def '+key+' : .*? := (.+)$',L,re.M)
    return ast.literal_eval(re.sub(r'\bs(\d+)\b',r'\1',text))

seed = {int(i):p for p,i in re.findall(r'^-- (candidate_\w+)\ndef s(\d+) : Seed',L,re.M)}
assert len(seed)==85 and set(seed.values())==set(old)
assert literal('pool') == list(range(85))
for i in literal('pool'):
    j,rows = literal('s'+str(i))
    assert i==j and Counter(map(unpack,rows)) == Counter(v2[seed[i]])
assert Counter(map(unpack,literal('old'))) == Counter(old.values())
chosen = [seed[i] for i in literal('chosen')]
assert len(chosen) == 38 and frozenset(chosen) in solutions[1]
assert set(chosen) == {r['seed'] for r in read(C/'data/coverage_v2.csv')}
ob = list(map(unpack,literal('obligations')))
assert len(ob) == len({g for g,t,d in ob}) == 38 and not (Counter(ob)-Counter(old.values()))
def serves(p,o):
    g,t,d = o
    return any(j==g and u==t and h<=d for j,u,h in v2[p])
assert all(any(serves(p,o) for p in chosen) for o in old.values())
cap = Counter(sum(serves(p,o) for o in ob) for p in old)
assert max(cap) <= 1
print('Lean input matches S1/S5 and v2 CSV. 85 old rows, 270 outputs, 70 classes,',
      '316 bits, 38 optimal seeds, 38 obligations; obligation cap histogram',dict(cap))
print('PASS. This audit checks records and encoding only. No Lean replay here.')

# Which one-name bans distinguish the two versions at every differing class?
common=None
differences=[]
for g,prof in sorted(extra_classes):
    t=names(prof)
    def admits(plan,pool,ban):
        return any(tt==t and not h&ban for p in plan for _,tt,h in pool[p])
    union=set().union(*(d for plan in plans[0][g] for p in plan for _,u,d in v1[p] if u==t))
    blocking={n for n in union-t if all(not admits(x,v1,{n}) for x in plans[0][g])
                                and all(admits(y,v2,{n}) for y in plans[1][g])}
    assert 'Nat.add_pos_right' in blocking
    print(g,prof,len(blocking),'single bans; Nat.add_pos_right alone: v1 NO, v2 YES')
    differences.append((g,prof,len(blocking),' '.join(sorted(blocking))))
    common=blocking if common is None else blocking&common
print('Single bans distinguishing all eight goal-profile classes:',sorted(common))
assert 'Nat.add_pos_right' not in old['candidate_n23_grind'][2]
assert len(common) == 14

with io.StringIO(newline='') as stream:
    w=csv.writer(stream)
    w.writerow(['goal','t','single_ban_count','single_bans_v1_no_v2_yes_all_optimum_pairs'])
    w.writerows(differences)
    assert stream.getvalue().encode('utf-8') == (C/'data/differences.csv').read_bytes()
