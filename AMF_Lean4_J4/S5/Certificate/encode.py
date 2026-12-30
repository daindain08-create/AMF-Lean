"""Build and check the Lean input for the fixed copy policy. Standard library only."""
import csv, subprocess, tempfile, shutil, os, argparse
from pathlib import Path
HERE=Path(__file__).resolve().parent
def read(file):
    with (HERE/file).open(newline='',encoding='utf-8-sig') as f: return list(csv.DictReader(f))
def names(text):
    return frozenset(text.split()) - {'-'}
def encode():
    original=read('../../S1/data/proofs.csv')
    pool={'candidate_'+r['goal']+'_'+r['action']:(r['goal'],names(r['axiom_set']),names(r['tracked'])) for r in original}
    choice=[r for r in read('../data/by_goal.csv') if r['policy']=='crea']
    chosen=[p for r in choice for p in r['first_optimum'].split()]
    raw=read('../data/runs_crea.csv')
    assert len(pool)==len(original)==85 and len(choice)==40 and len(raw)==135
    assert len(chosen)==len(set(chosen))==39 and set(chosen)<=set(pool)
    items=sorted(pool)
    tags=sorted({(g,tuple(sorted(t))) for g,t,_ in pool.values()})
    index=sorted(set().union(*(d for g,t,d in pool.values()),*(names(r['actual_D']) for r in raw)))
    assert len(tags)==70
    def row(g,t,d):
        return (tags.index((g,tuple(sorted(t)))),sum(1<<index.index(x) for x in d))
    old={p:row(*pool[p]) for p in items}
    menus={p:[] for p in items}
    pairs=set()
    for r in raw:
        p=r['seed']; t=names(r['t'])
        g,a,d=pool[p]
        assert r['goal']==g and a<=t and names(r['base_D'])==d|t
        assert (p,t) not in pairs
        pairs.add((p,t))
        menus[p].append(row(g,t,d|t))
        if r['status'] in ('residual','only_axioms'):
            h=names(r['actual_D'])
            assert h&{'propext','Classical.choice','Quot.sound'}==t
            menus[p].append(row(g,t,h))
        else:
            assert r['status']=='unsupported' and not r['actual_D']
    assert pairs=={(p,frozenset(t)) for p,(g,a,d) in pool.items() for h,t in tags if g==h and a<=set(t)}
    assert sum(map(len,menus.values()))==268
    obligations=[]
    for g in sorted({g for g,t,d in pool.values()}):
        ps=[p for p in items if pool[p][0]==g]
        obligations.extend(ps if g=='n23' else ps[:1])
    assert len(obligations)==39
    text=['import Menu','namespace FixedCopy','open Menu',
          'set_option maxRecDepth 10000','set_option maxHeartbeats 8000000',
          '-- Indices are zero-based. See encode.py for the translation.']
    text += [f'-- bit {i}  {x}' for i,x in enumerate(index)]
    text += [f'-- class {i}  {g}  '+(' '.join(t) or '-') for i,(g,t) in enumerate(tags)]
    def code(p): return 's'+str(items.index(p))
    for i,p in enumerate(items):
        text.append(f'-- {p}')
        text.append(f'def {code(p)} : Seed := ({i}, {menus[p]})')
    def line(seq): return '['+', '.join(seq)+']'
    text+=['def pool : List Seed := '+line(map(code,items)), 'def old : List Row := '+str(list(old.values())),
           'def chosen : List Seed := '+line(map(code,chosen)),
           'def obligations : List Row := '+str([old[p] for p in obligations])]
    return '\n'.join(text)+'\n'+(HERE/'Proof.inc').read_text(encoding='utf8')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--lean',action='store_true')
    args=parser.parse_args()
    if not __debug__: raise RuntimeError('Use Python without -O')
    assert encode().encode()==(HERE/'FixedCopy.lean').read_bytes(), 'Encoded data differ from fixed inputs'
    print('PASS fixed encoding. 85 seed menus, 268 entries, 70 classes, 39 obligations.')
    if args.lean:
        lean=shutil.which('lean')
        ver=subprocess.check_output([lean,'--version'],text=True)
        assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in ver
        with tempfile.TemporaryDirectory() as d:
            for f in ['Menu','FixedCopy']:
                shutil.copyfile(HERE/(f+'.lean'),Path(d)/(f+'.lean'))
                sp=subprocess.run([lean,'-DwarningAsError=true','-o',f+'.olean',f+'.lean'],cwd=d,
                    env=dict(os.environ,LEAN_PATH=d),text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=480)
                print(sp.stdout.strip())
                assert not sp.returncode and 'sorryAx' not in sp.stdout
            assert "'FixedCopy.minimum39' depends on axioms: [propext, Classical.choice, Quot.sound]" in sp.stdout.splitlines()
            print('PASS FixedCopy.minimum39: lower and upper bounds checked in Lean.')
