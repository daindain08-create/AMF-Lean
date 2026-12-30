"""Independent check. Enumerate every feasible set of candidates left after bans."""
from pathlib import Path
import csv, re, json, sys
from collections import Counter
if not __debug__: raise SystemExit('Run without -O')
base=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent
def read(f):
    with (base/'data'/f).open(encoding='utf-8',newline='') as fin: return list(csv.DictReader(fin))
goals=read('goals.csv')
proofs=read('proofs.csv')
html=(base/'AMF_Lean4_J4_S1.html').read_text(encoding='utf-8')
dataset=json.loads(re.search(r'<script id="dataset" type="application/json">(.*?)</script>',html,re.S)[1])
frozen=(base/'lean/CheckRows.lean').read_text(encoding='utf-8')
assert [g['id'] for g in dataset]==[g['goal'] for g in goals]==['n%02d'%i for i in range(1,41)]
assert len(proofs)==85 and len(set((r['goal'],r['action']) for r in proofs))==85
scripts=json.loads((base/'data/scripts.json').read_text(encoding='utf-8'))
assert set(scripts)=={'candidate_'+r['goal']+'_'+r['action'] for r in proofs}
from hashlib import sha256
source=json.dumps([(g['goal'],g['statement']) for g in goals],ensure_ascii=False,separators=(',',':')).encode()
assert sha256(source).hexdigest()=='ccd54183c8b6c030b5f95533e45e64f30f087e50818b1d4d906413e47490ae40'
assert set(scripts)==set(json.loads((base/'data/types.json').read_text(encoding='utf-8')))
assert json.loads(re.search(r'<script id="scripts" type="application/json">(.*?)</script>',html,re.S)[1])==scripts
attempts=read('attempts.csv')
assert [r['goal'] for r in attempts]==[g['goal'] for g in goals]
assert [(r['goal'],a) for r in attempts for a,v in r.items() if v=='1']==[(r['goal'],r['action']) for r in proofs]
assert all(set(r)==set('goal simp grind split omega build subst'.split()) and all(r[a] in ('0','1') for a in r if a!='goal') for r in attempts)
witnesses=read('witnesses.csv')
assert len(witnesses)==71
def items(field): return [] if field=='-' else field.split()
def keepers(reqs, size):
    # Each availability query has a set of successful candidate IDs or mask zero.
    # Test every possible retained subpool against every feasible query mask.
    pools=[k for k in range(1<<size) if all(not q or q&k for q in reqs)]
    m=min(k.bit_count() for k in pools)
    return [k for k in pools if k.bit_count()==m]
def indices(mask): return [i for i in range(mask.bit_length()) if (mask>>i)&1]
def first(mask): return mask&-mask
tot=Counter()
lost_goals=[]
extra=[]
first_losses=[]
print('Goal | pool | ban masks incl no-ban | bans | exact | both | lost | optimal joint subpools')
for g,hg in zip(goals,dataset):
    goal=g['goal']
    assert hg['s']==g['statement'],(goal,'HTML statement')
    rows=[r for r in proofs if r['goal']==goal]
    assert hg['p']==[dict(id=r['action'],a=r['axiom_set'],d=items(r['tracked'])) for r in rows],(goal,'HTML candidates')
    n=len(rows)
    a=[tuple(items(r['axiom_set'])) for r in rows]
    d=[items(r['tracked']) for r in rows]
    for a1,d1 in zip(a,d):
        assert a1==tuple(sorted(set(a1))) and d1==sorted(set(d1))
        assert set(a1)==set(d1)&{'Classical.choice','Quot.sound','propext'}
    U=sorted(set(w for v in d for w in v))
    classes=sorted(set(a))
    bits=lambda pred:sum(1<<i for i in range(n) if pred(i))
    full=(1<<n)-1
    patterns={full}
    for w in U:
        # Processing each new name branches into not banned and banned.
        permitted=bits(lambda i:w not in d[i])
        patterns |= {p&permitted for p in patterns}
    cmasks=[bits(lambda i:a[i]==c) for c in classes]
    joint={b&c for b in patterns for c in cmasks}
    bans_min=keepers(patterns,n)
    exact_min=keepers(cmasks,n)
    both_min=keepers(joint,n)
    nb,ne,nj=[ks[0].bit_count() for ks in [bans_min,exact_min,both_min]]
    losses={sum(not(k&c) for c in cmasks) for k in bans_min}
    assert len(losses)==1
    loss=next(iter(losses))
    if loss:lost_goals.append(goal)
    if nj>ne:extra.append(goal)
    firsts=sum(map(first,cmasks))
    if any(q and not q&firsts for q in joint):first_losses.append(goal)
    print(goal,n,len(patterns),nb,ne,nj,loss,len(both_min),sep=' | ')
    tot.update(dict(candidates=n,solved=int(bool(n)),bans=nb,exact=ne,both=nj,lost=loss,patterns=len(patterns),joint_nonempty=len(joint-{0}),nonunique_joint_minima=int(len(both_min)>1)))
    if n==0:
        assert goal not in frozen
        continue
    comment=re.search(r'-- '+goal+r'\. Entries in increasing ID order: (.*)',frozen)
    assert comment[1].split(', ')==[r['action'] for r in rows]
    def nums(key):
        return json.loads(re.search('private def '+key+goal+r' .*? := \((\[.*\]) : ',frozen)[1])
    assert nums('deps')==[[U.index(w) for w in v] for v in d],(goal,'dependencies')
    assert nums('tag')==[classes.index(v) for v in a],(goal,'tags')
    guards=re.findall(r'#guard \(frontier deps'+goal+r' \(slice tag'+goal+r' (\d+) (\[.*?\])\)\).mergeSort == (\[.*?\])',frozen)
    assert [int(m[0]) for m in guards]==list(range(ne))
    selected=0
    for (idx,reverse,expected),c in zip(guards,cmasks):
        assert json.loads(reverse)==list(range(n))[::-1]
        preferred=sorted(indices(min(keepers({p&c for p in patterns},n),key=indices)))
        assert json.loads(expected)==preferred
        selected+=sum(1<<i for i in preferred)
    assert selected in both_min
    certs=[w for w in witnesses if w['goal']==goal]
    assert {w['representative'] for w in certs}=={rows[i]['action'] for i in indices(selected)}
    for w in certs:
        i=next(i for i,v in enumerate(rows) if v['action']==w['representative'])
        assert items(w['exact_axioms'])==list(a[i])
        banned=set(items(w['separating_ban']))
        assert banned==set(U)-set(d[i])
        assert set(items(w['equivalent_choices']))=={v['action'] for j,v in enumerate(rows) if a[j]==a[i] and banned.isdisjoint(d[j])}

    tot.update(guards=len(guards))
assert frozen.count('#guard ')==tot['guards']==70
assert tot['candidates']==85 and tot['solved']==38
assert [tot[k] for k in ('bans','exact','both','lost')]==[51,70,71,19]
assert len(lost_goals)==14 and extra==['n20'] and first_losses==['n20','n25']
print('Totals',dict(tot))
print('Profile losses',lost_goals)
print('First per profile failures',first_losses)
print('Extra candidate strictly required',extra)
print('PASS: HTML statements, actions, axiom and monitored data agree with CSV.')
print('PASS: sorted per-goal labels recover 85 dependency rows, tags and 70 guard results exactly.')
print('PASS: all ban-induced candidate masks and all retained subpools enumerated independently.')
