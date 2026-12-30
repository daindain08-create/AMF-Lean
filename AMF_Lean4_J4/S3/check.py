"""Bind the offline application to S1 and supplements without importing JavaScript."""
import csv, re, json, hashlib, base64, zipfile, io
from pathlib import Path
base=Path(__file__).resolve().parent
if not __debug__: raise SystemExit('Run without -O')
html=(base/'AMF_Lean4_J4_Desk.html').read_text(encoding='utf-8')
def records(key):
    s=re.search(r'<script id="'+key+r'">(.*?)</script>',html,re.S)[1]
    return json.loads(s.split('=',1)[1].strip().rstrip(';'))
def rows(f):
    with (base.parent/'S1/data'/f).open(encoding='utf-8',newline='') as a:return list(csv.DictReader(a))
def names(s):return [] if s=='-' else s.split()
goals=records('records')['goals']
scripts=json.loads((base.parent/'S1/data/scripts.json').read_text(encoding='utf-8'))
assert len(goals)==40 and len(scripts)==85
for g,o in zip(goals,rows('goals.csv')):
    assert (g['id'],g['statement'])==(o['goal'],o['statement'])
    proofs=[dict(id=v['action'],axioms=names(v['axiom_set']),deps=names(v['tracked']),
                 script=scripts['candidate_'+g['id']+'_'+v['action']])
            for v in rows('proofs.csv') if v['goal']==g['id']]
    assert g['proofs']==proofs and sorted(g['watch'])==sorted({d for p in proofs for d in p['deps']})
d=records('downloads')
example=(base/'example.json').read_bytes()
assert base64.b64decode(d['sample'][1])==example
kit=base64.b64decode(d['kit'][1])
assert hashlib.sha256(kit).hexdigest()=='48e86b9963195778320df38f52c886533f09ec75ca452e192732e15834c4a7e2'
with zipfile.ZipFile(io.BytesIO(kit)) as z:
    assert z.read('AppLean/example.json')==example
assert all(x not in html for x in ['localStorage','sessionStorage','fetch(','<script src','https://'])
print('PASS. S3 and S1 match all 40 statements and 85 records, including scripts and monitor projections.')
print('PASS. Embedded bridge matches the archived digest and includes the same JSON example.')

# These ten captions were corrected at review. Check them alongside the
# corresponding statements above, rather than accepting titles blindly.
captions={
    'n07':'等しい関数の7での値',
    'n11':'パースの法則',
    'n22':'写像と先頭n要素の取り出し',
    'n23':'加数の並べ替えと2倍',
    'n28':'連結したリストの総和',
    'n29':'循環する含意の下での論理積と論理和',
    'n35':'nとn+1を2で割った商の和',
    'n36':'左逆写像と右逆写像の一致',
    'n37':'反転による総和の保存',
    'n40':'Pの真偽による場合分けと論理和'
}
titles={g['id']:g['title'] for g in goals}
for k,v in captions.items():assert titles[k]==v, k

# Reconstruct the code snippets with S4's source renderer. Lean is only
# executed by the optional --lean check of S4.
import importlib.util
def load(path):
    spec=importlib.util.spec_from_file_location(path.stem,path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod
S4=base.parent/'S4'
ext=load(S4/'extend.py')
replay=load(base.parent/'S1/replay.py')
def archive_csv(name):
    with (S4/'data'/name).open(encoding='utf-8-sig',newline='') as f:
        return list(csv.DictReader(f))
statements={g['id']:g['statement'] for g in goals}
trials=[]
for r in archive_csv('terms.csv'):
    term=ext.source(replay,r['fresh_id'],statements[r['goal']],scripts[r['seed']],names(r['added']))
    proof=term.split('section\n',1)[1].split('\nend\n',1)[0]
    trials.append(dict(goal=r['goal'],id=r['fresh_id'],seed=r['seed'],ax=names(r['requested']),
                       added=names(r['added']),deps=names(r['actual_D']),subset=r['selected_seed'],
                       proof=proof,hash=r['type_sha256']))
classes=[dict(goal=r['goal'],ax=names(r['exact']),one=r['one_ban']) for r in archive_csv('classes.csv')]
assert len(trials)==50 and len(classes)==70
assert records('extensions')==dict(terms=trials,classes=classes)
print('PASS. S3 matches 10 revised Japanese titles, 70 S4 classes and all 50 extensions including Lean source snippets.')

# Compare all five policies, selected ID sets, and the three copy archives with S5/S6.
def copy_records():
    def read(name,section="S5"):
        with (base.parent/section/'data'/name).open(encoding='utf-8-sig',newline='') as f:
            return list(csv.DictReader(f))
    by_goal={g['id']:g for g in goals}
    policies=['registered','extend','plain','crea','v2']
    summary={k:{} for k in policies}
    for r in read('by_goal.csv','S6'):
        k,g=r['policy'],r['goal']
        saved=[s.removeprefix('candidate_'+g+'_') for s in r['first_optimum'].split()]
        assert int(r['minimum'])==len(saved)==len(set(saved))
        assert set(saved)<={p['id'] for p in by_goal[g]['proofs']}
        assert g not in summary[k]
        summary[k][g]=dict(ids=saved,ways=int(r['optimal_subpools']),extra=int(r['new_yes_classes_first']))
    assert all(set(x)==set(by_goal) for x in summary.values())
    assert [sum(len(x['ids']) for x in g.values()) for g in summary.values()]==[71,51,42,39,38]
    runs={}
    counts={(x['goal'],x['seed'],x['t']):x for x in read('strict_counts.csv','S6')}
    assert len(counts)==135
    for k in ['plain','crea','v2']:
        paths=[]
        for r in read('runs_'+k+'.csv'):
            g=by_goal[r['goal']]
            src=r['seed'].removeprefix('candidate_'+g['id']+'_')
            p=next(q for q in g['proofs'] if q['id']==src)
            t=names(r['t'])
            assert set(t)>=set(p['axioms']) and any(set(q['axioms'])==set(t) for q in g['proofs'])
            assert set(names(r['base_D']))==set(p['deps'])|set(t)
            assert r['status'] in ('unsupported','only_axioms','residual')
            deps=None if r['status']=='unsupported' else names(r['actual_D'])
            if deps is not None:
                assert set(t)<=set(deps)<=set(g['watch'])
                assert (set(deps)==set(t))==(r['status']=='only_axioms')
            paths.append(dict(g=g['id'],id=src,t=t,d=deps,n=int(r['copies'] or 0),note=r['comment']))
            if k=='v2':
                assert r['status']=='only_axioms'
                z=counts[(r['goal'],r['seed'],r['t'])]
                paths[-1].update(fresh=int(z['new_names']),ctors=int(z['constructors']),recs=int(z['recursors']))
                assert int(z['copies'])==paths[-1]['n']
                assert int(z['new_names'])==int(z['copies'])+int(z['constructors'])+int(z['recursors'])
                assert int(z['after'])==len(t) and int(z['before'])==len(names(r['base_D']))
        assert len(paths)==len({(x['g'],x['id'],tuple(x['t'])) for x in paths})==135
        runs[k]=paths
    return dict(summary=summary,runs=runs)

assert records('copies')==copy_records()
print("PASS. S3 matches S5 and S6 on 200 goal/policy rows, three sets of 135 copy records and 135 v2 count rows.")
