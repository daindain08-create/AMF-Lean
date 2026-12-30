"""Recheck the n23 omega three-axiom route and isolate two autoParam references.
Run python3 -IB causal_n23.py with Lean 4.33.1 on PATH.
The original S1 Probe check is extended with metadata. Only temporary copies are modified.
"""
from pathlib import Path
import re,sys,os,hashlib,subprocess,json,collections,shutil
import csv,tempfile
if not __debug__: raise SystemExit('Use Python without -O.')
C=Path(__file__).resolve().parent
J=C.parent
controls=[]
print(subprocess.check_output(['lean','--version'], text=True).strip())
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in subprocess.check_output(['lean','--version'], text=True)
tmp=tempfile.TemporaryDirectory()
B=Path(tmp.name)
sys.path.insert(0,str(J/'S5'))
import run_copy as rc
lean=shutil.which('lean')
tpl=(rc.S1/'lean'/'Probe.lean').read_text()
tpl=tpl.replace('return toJson (c.name.toString,k,names fixed,names val)', '''let noAuto := c.type.replace fun
    | .app (.app (.const ``autoParam _) ty) _ => some ty
    | _ => none
  let kind := match c with
    | .inductInfo _ => "induct"
    | .ctorInfo _ => "ctor"
    | .recInfo _ => "rec"
    | _ => k
  return toJson (c.name.toString,k,names fixed,names val,kind,names t,names noAuto.getUsedConstantsAsSet)''')
(B/'Probe.lean').write_text(tpl)
if not (B/'Probe.olean').exists():subprocess.run([lean,'-o','Probe.olean','Probe.lean'],cwd=B,check=True)
v1=rc.COPY;v2=(C/'copier_v2.lean').read_text()
def test(label,copy,g='n23'):
    p=f'candidate_{g}_omega'; t=rc.A[f'candidate_{g}_grind']
    work=B/(g+'_'+label);work.mkdir(exist_ok=True)
    txt=rc.generate(g,p,t,'crea').replace(v1,copy)
    (work/'Test.lean').write_text(txt)
    r=subprocess.run([lean,'-j1','Test.lean'],cwd=work,env=dict(os.environ,LEAN_PATH=str(B)),text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (work/'log').write_text(r.stdout)
    print(label,g,r.stdout.strip()[:260],flush=True)
    assert r.returncode==0 and 'S5Error' not in r.stdout and 'sorry' not in r.stdout
    return analyze(work,p,t)
def analyze(work,p,t):
    x=json.loads((work/'graph.json').read_text())
    G={n:(k,a,b,ck,ty,cut) for n,(k,(a,(b,(ck,(ty,cut))))) in x['rows']}
    def nbr(n,skip=frozenset(),noauto=False):
        k,a,b,ck,ty,cut=G[n]
        for m in a:
            if (n,m) in skip:continue
            if noauto and m in ty and m not in cut:continue
            yield (m,('T' if m in ty else 'S')+('!auto' if m in ty and m not in cut else ''))
        for m in b: yield (m,'V')
    def reach(start,skip=frozenset(),noauto=False):
        src={n:(None,'start') for n in start};q=collections.deque(start)
        while q:
            n=q.popleft()
            for m,e in nbr(n,skip,noauto):
                if m not in src:src[m]=(n,e);q.append(m)
        return src
    def path(src,dst):
        a=[]
        while dst:
            n,e=src[dst]
            a.append((e,dst,G[dst][3]));dst=n
        return a[::-1]
    root='copyWitness'
    def score(skip=frozenset(),noauto=False):
        typ=reach(G[root][1],skip,noauto);val=reach(G[root][2],skip,noauto)
        return set(t)|{n for n in val.keys()-typ.keys() if n in rc.replay.AX or (G[n][0]=='thm' and rc.replay.NAMES.fullmatch(n))},val
    obs,src=score()
    assert x['targets']==['seedWitness',root]
    assert all(set(ax)==t and hashlib.sha256(ty.encode()).hexdigest()==rc.TYPES[p] for tag,(ty,ax) in x['checks'])
    assert set(dict(x['checks'])[root][1])==t
    assert hashlib.sha256(dict(x['checks'])[root][0].encode()).hexdigest()==rc.TYPES[p]
    assert not any(n.startswith('candidate_') or n=='seedWitness' for n in src)
    dst='Nat.add_pos_right'
    print('score',len(obs),'dst',dst in obs,flush=True)
    report=[]
    report.append('source copyWitness. V = body, T = type, S = structural, !auto = removed after stripping autoParam.')
    if dst in obs:
        for e,n,k in path(src,dst):report.append(f'{e} {n} [{k}]')
    print('\n'.join(report))
    mk='LawfulGetElem.mk' if 'LawfulGetElem.mk' in src else 'Fresh.copyWitness.LawfulGetElem.mk'
    autos=sorted(n for n,e in nbr(mk) if n.endswith('._autoParam') and 'auto' in e)
    print('Constructor annotations',autos)
    symbols={'n23_onlybang':'!', 'n23_onlyquestion':'?', 'n23_v2':''}.get(work.name,'!?')
    assert autos==['LawfulGetElem.getElem'+s+'_def._autoParam' for s in symbols]
    fresh={n:r[3] for n,r in G.items() if n.startswith("Fresh.copyWitness.") or n==root}
    n='LawfulGetElem.mk'
    cut_result = score({(n,m) for m,e in nbr(n) if 'auto' in e})[0] if n in src else None
    print('Reachable fresh names incl root',len(fresh),dict(collections.Counter(fresh.values())))
    if cut_result is not None: print('Strip autoParam edges of LawfulGetElem.mk in graph only',len(cut_result))
    controls.append([work.name[4:], int('!' in symbols), int('?' in symbols), *measure_counts(work, fresh), len(obs), int(dst in obs)])
    return obs, fresh, cut_result

def instrument(c):
    return c.replace('  cnt.get','''  let env1 ← getEnv
  let mut extra : Array Name := #[]
  for (n, _) in env1.constants do
    if !env0.contains n then extra := extra.push n
  logInfo m!"New constants {extra.size} (LawfulGetElem: {extra.filter (fun n => (`Fresh ++ new ++ `LawfulGetElem).isPrefixOf n)})"
  cnt.get''')
def csv_score(file):
    with file.open(encoding='utf-8-sig', newline='') as f:
        x,=[r for r in csv.DictReader(f) if r['seed']=='candidate_n23_omega' and 'Classical.choice' in r['t']]
        return rc.parse(x['actual_D'])
def measure_counts(work, fresh):
    log=(work/'log').read_text()
    return int(re.search(r'S5Copies=([0-9]+)',log)[1]), int(re.search(r'New constants ([0-9]+)',log)[1]), len(fresh)
def run_and_check(label,c,expected,ct):
    obs, fresh, reduced=test(label,instrument(c))
    assert obs==expected
    assert measure_counts(B/('n23_'+label), fresh)==ct
    return obs, fresh, reduced
s1=csv_score(J/'S5/data/runs_crea.csv')
s2=csv_score(J/'S5/data/runs_v2.csv')
assert len(s1)==44 and 'Nat.add_pos_right' in s1 and s2==rc.A['candidate_n23_grind']
v1obs,old,cut=run_and_check('v1',v1,s1,(596,596,596))
assert cut==s2
ct=(598,600,599)
v2obs,new,_=run_and_check('v2',v2,s2,ct)
assert set(old)<set(new)
print('Additional reachable names',sorted(set(new)-set(old)))
assert v2.count('type := f ty')==1
run_and_check('preserve_annotation',v2.replace('type := f ty','type := ren mm ty'),s1,ct)

for keep in ["!","?"]:
    keep_one = '''ren mm (ty.replace fun
                | .app (.app (.const ``autoParam _) t) tac =>
                  if tac.getUsedConstants.toList.any (fun z => z.toString.contains "getElemKEEP_def") then none else some t
                | _ => none)'''.replace('KEEP',keep)
    run_and_check(('onlybang' if keep=='!' else 'onlyquestion'),v2.replace('type := f ty','type := '+keep_one),s1,ct)
with (C/'data/n23.csv').open(encoding='utf8',newline='') as f:
    records=list(csv.reader(f))[1:]
    assert records==[list(map(str,row)) for row in controls]
print('PASS. Each annotation suffices for the 44-name set in the n23 extension. Removing both gives 3.')
tmp.cleanup()
