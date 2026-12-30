"""Independent table check. Only S1 is used to derive numbers.
A support survives exactly when contained in the complement of the ban.
To establish all YES implications it suffices to test the antecedent
supports themselves as permitted sets, by upward closure of survival.
No Lean replay is performed by this program.
"""
import csv
from collections import Counter
from itertools import combinations
from math import prod
from pathlib import Path

if not __debug__: raise SystemExit('Use Python without -O.')
root = Path(__file__).resolve().parent.parent
def table(s):
    with (root / s).open(encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f))
def parse(s):
    return frozenset(s.split()) - {"-"}
def covers(new,old):
    return all(any(t == t1 and deps1 <= deps for t1,deps1 in new) for t,deps in old)
def opt(s):
    best = min(map(len,s))
    return best, sum(len(i)==best for i in s)
def answers(keep,generate):
    return {(t,d[i]|t) for t in tags for i in keep if (a[i]<=t if generate else a[i]==t)}
def project(keep):
    return {(None,d[i]) for i in keep}

goals = [row["goal"] for row in table("S1/data/goals.csv")]
rows = table("S1/data/proofs.csv")
ax = frozenset(("propext","Classical.choice","Quot.sound"))
loss, gain, shape = set(), set(), Counter()
classes, fresh, counts = {}, {}, {}
for g in goals:
    a,d = {}, {}
    for row in rows:
        if row["goal"] == g:
            i = row["action"]
            a[i] = parse(row["axiom_set"])
            d[i] = parse(row["tracked"])
            assert (d[i]&ax) == a[i]
    ids = sorted(d)
    tags = set(a.values())
    old,full = answers(ids,False), answers(ids,True)
    B,E,F,G,C,R = [],[],[],[],[],[]
    for n in range(len(ids)+1):
        for k in combinations(ids,n):
            if covers(project(k),project(ids)): B.append(k)
            if {a[i] for i in k}==tags: E.append(k)
            fixed, ext = answers(k,False),answers(k,True)
            if covers(fixed,old): F.append(k)
            if covers(ext,full): G.append(k)
            if covers(ext,old):
                C.append(k)
                if covers(old,ext): R.append(k)
    assert B==C==G
    chosen=B[0]
    extra=0
    for t in tags:
        orig=[d[i] for i in ids if a[i]==t]
        generated=[d[i]|t for i in chosen if a[i]<=t]
        for i in ids:
            if a[i]<t:
                fresh[g,"candidate_"+g+"_"+i,t] = d[i]|t
        if len(orig)==1: shape["only"]+=1
        else:
            x,y=orig
            shape["equal" if x==y else "strict" if x<y or y<x else "incomparable"]+=1
        missing = not any(a[i]==t for i in chosen)
        if missing: loss.add((g,t))
        different=any(not any(x<=z for x in orig) for z in generated)
        single=frozenset.intersection(*orig) - frozenset.intersection(*generated)
        assert bool(single)==different
        if different:
            gain.add((g,t))
            extra+=1
        if g=="n20" and t==ax:
            print("n20 one-name bans",sorted(single))
            for ban in [{"And.left"},{"And.right"},{"And.left","And.right"}]:
                print(sorted(ban),"registered",[i for i in ids if a[i]==t and not d[i]&ban],"seeds for augmentation",
                      [i for i in chosen if a[i]<=t and not (d[i]|t)&ban])
        classes[g,t]=len(orig),int(missing),1,int(different),single
    counts[g]=(len(ids),len(tags),*opt(B),*opt(E),*opt(F),*opt(G),*opt(C),extra,len(R))
print(len(goals),"goals,",len(rows),"IDs,",len(classes),"classes,",shape)
for i,label in enumerate(("bans","exact","both","Gen vs Gen","positive coverage")):
    print(label,sum(v[2+2*i] for v in counts.values()),prod(v[3+2*i] for v in counts.values()))
print("lost",len(loss),"in",len({g for g,t in loss}),"goals")
print("gained",len(gain&loss),"+",len(gain-loss),"=",len(gain),"in",len({g for g,t in gain}),"goals")
print("strict extensions",len(fresh),"no replay",sum(v[-1]==0 for v in counts.values()))
assert len(rows)==sum(z[0] for z in counts.values())
assert len(fresh)==len(table("S4/data/terms.csv")) and len(classes)==len(table("S4/data/classes.csv"))
assert counts=={x["goal"]:tuple(int(z) for z in list(x.values())[1:]) for x in table("S4/data/subpools.csv")}
assert classes=={(x["goal"],parse(x["exact"])):(int(x["original_count"]),int(x["absent_in_K"]),int(x["all_old_yes_covered"]),int(x["new_yes"]),parse(x["all_single_name_witnesses"])) for x in table("S4/data/classes.csv")}
assert fresh=={(x["goal"],x["seed"],parse(x["requested"])):parse(x["actual_D"]) for x in table("S4/data/terms.csv")}
print("PASS against S4 (subpools, classes including singleton sets, extension supports)")
