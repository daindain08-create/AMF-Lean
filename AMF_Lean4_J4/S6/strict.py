"""Replay in fresh Lean processes. Shared S5 term builder and graph exporter, separate acceptance tests.
Run with Lean 4.33.1 on PATH. Use python3 -IB strict.py [jobs].
"""
import csv, os, re, sys, json, hashlib, tempfile, shutil, subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path as P

if not __debug__: raise SystemExit('Enable Python assertions.')
here = P(__file__).resolve().parent
root = here.parent
jobs=int(sys.argv[1]) if len(sys.argv)>1 else 2
assert jobs in range(1, 5)
sys.path.insert(0,str(root/'S5'))
import run_copy as j
ver=subprocess.check_output(['lean','--version'],text=True).strip()
assert '4.33.1,' in ver and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in ver
print(ver,flush=True)
v2=(here/'copier_v2.lean').read_text(encoding='utf8')
# Force a hard error on every failed check. Count commands and actual names separately.
runner="""
open Lean Elab Command in
set_option maxHeartbeats 40000000 in
run_cmd do
  let env0 ← getEnv
  let k ← launder `seedWitness `copyWitness
  let env ← getEnv
  let some (.thmInfo a) := env.find? `seedWitness | throwError "source missing"
  let some (.thmInfo b) := env.find? `copyWitness | throwError "copy missing"
  unless a.levelParams == b.levelParams && Expr.equal a.type b.type && !b.value.hasSorry do
    throwError "changed root"
  let fresh := env.constants.foldStage2 (fun ns n _ => if env0.contains n then ns else n :: ns) []
  let mut ind : Nat := 0
  let mut ct : Nat := 0
  let mut recs : Nat := 0
  let mut th : Nat := 0
  let mut defs : Nat := 0
  for n in fresh do
    let some c := env.find? n | throwError "missing declaration"
    if c.isUnsafe || c.type.hasSorry || ((c.value? (allowOpaque := true)).any (·.hasSorry)) then
      throwError "unexpected declaration {n}"
    match c with
    | .inductInfo _ => ind := ind + 1
    | .ctorInfo _ => ct := ct + 1
    | .recInfo _ => recs := recs + 1
    | .thmInfo _ => th := th + 1
    | .defnInfo _ => defs := defs + 1
    | _ => throwError "unexpected kind {n}"
  logInfo m!"COUNT {k} {fresh.length} {ind} {ct} {recs} {th} {defs}"
set_option maxHeartbeats 40000000 in
run_meta L4Extract.exportGraph [`seedWitness,`copyWitness] [] [`Classical.choice,`Quot.sound,`propext]
"""
def read(path):
    with path.open(encoding='utf-8-sig',newline='') as f: return list(csv.DictReader(f))
def names(x): return frozenset(x.split()) - {'-'}
def fmt(x): return ' '.join(sorted(x)) or '-'
old={'candidate_'+r['goal']+'_'+r['action']:(r['goal'],names(r['axiom_set']),names(r['tracked'])) for r in read(root/'S1/data/proofs.csv')}
profiles={(g,t) for g,t,d in old.values()}
cases=[(g,p,t) for p,(g,a,d) in sorted(old.items()) for t in sorted([b for h,b in profiles if h==g and a<=b],key=fmt)]
assert (len(old),len(profiles),len(cases),sum(old[p][1]<t for _,p,t in cases))==(85,70,135,50)
ax={'Classical.choice','Quot.sound','propext'}
ns=set('Nat List And Or Eq Iff Prod Bool Classical Quot'.split())
types=json.loads((root/'S1/data/types.json').read_text(encoding='utf8'))
def reach(graph,roots):
    seen=set(roots)
    layer=seen
    while layer:
        layer={k for n in layer for branch in graph[n][1] for k in branch}-seen
        seen=seen|layer
    return seen
def score(raw,p,t,d):
    graph=dict(raw['rows'])
    targets=['seedWitness','copyWitness']
    assert len(graph)==len(raw['rows']) and raw['targets']==targets and [n for n,_ in raw['checks']]==targets
    for node,(kind,refs) in graph.items():
        assert all(c in graph for ref in refs for c in ref)
    sizes=[]
    for name,(ty,axioms) in raw['checks']:
        assert graph[name][0]=='thm' and hashlib.sha256(ty.encode()).hexdigest()==types[p]
        assert sorted(axioms)==sorted(t) and t<=ax
        trs,vrs=graph[name][1]
        tv=reach(graph,trs); vv=reach(graph,vrs)
        assert not any(n.startswith('candidate_') or n=='seedWitness' for n in tv|vv)
        obs=set(t)
        for n in vv-tv:
            prefix,_,end=n.rpartition('.')
            if n in ax or (graph[n][0]=='thm' and prefix in ns and re.fullmatch(r"[a-zA-Z][\w']*",end)):obs.add(n)
        assert obs==(d|t if name=='seedWitness' else t), (name,p,t,obs)
        sizes.append(len(obs))
    return sizes
def run(cmd,wd):
    a=subprocess.run(['lean','-j1',*cmd],cwd=wd,env=dict(os.environ,LEAN_PATH=str(base)),capture_output=True,text=True,timeout=480)
    if a.returncode!=0 or 'sorry' in a.stdout+a.stderr or 'error:' in a.stdout+a.stderr:
        raise RuntimeError((a.returncode,a.stdout[:1200],a.stderr[:800]))
    return a.stdout
def one(case):
    g,p,t=case
    term=j.generate(g,p,t,'crea')
    assert term.endswith(j.COPY+j.RUNNER)
    term=term[:-len(j.COPY+j.RUNNER)]+v2+runner
    with tempfile.TemporaryDirectory(dir=base) as td:
        wd=P(td)
        (wd/'Route.lean').write_text(term,encoding='utf8')
        stdout=run(['Route.lean'],wd)
        counts=re.findall(r'^COUNT (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)$',stdout,re.M)
        assert len(counts)==1,stdout[:600]
        k,num,ind,ct,rec,th,defs=map(int,counts[0])
        assert k==ind+th+defs and num==k+ct+rec and k>=1
        n0,n1=score(json.loads((wd/'graph.json').read_text()),p,t,old[p][2])
    return {'goal':g,'seed':p,'t':fmt(t),'before':n0,'after':n1,'copies':k,'new_names':num,'inductives':ind,'constructors':ct,'recursors':rec,'theorems':th,'definitions':defs}
with tempfile.TemporaryDirectory() as td:
    base=P(td)
    shutil.copyfile(root/'S1/lean/Probe.lean',base/'Probe.lean')
    run(['-DwarningAsError=true','-o','Probe.olean','Probe.lean'],base)
    with ThreadPoolExecutor(jobs) as ex:
        results=[]
        for i,r in enumerate(ex.map(one,cases),1):
            results.append(r)
            if i%27==0 or r['goal']=='n23': print(i,r,flush=True)
# Check the archived records only after measuring the full menu.
archive=read(root/'S5/data/runs_v2.csv')
assert len(archive)==135 and sum(m['copies']!=m['new_names'] for m in results)==23
for m,a in zip(results,archive):
    assert (m['goal'],m['seed'],m['t'])==(a['goal'],a['seed'],a['t'])
    assert a['status']=='only_axioms' and a['actual_D']==m['t'] and int(a['copies'])==m['copies'] and not a['comment']
    assert fmt(old[m['seed']][2]|names(m['t']))==a['base_D']

# All routes are complete and have been checked against the measurement log.
import io
with io.StringIO(newline='') as f:
    w=csv.DictWriter(f,fieldnames=list(results[0])); w.writeheader(); w.writerows(results)
    assert f.getvalue().encode('utf8') == (here/'data/strict_counts.csv').read_bytes()
print('PASS',len(results),'routes. New name count differs from copies in',sum(m['copies']!=m['new_names'] for m in results),'routes.')
