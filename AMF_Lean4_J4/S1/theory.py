"""Check the abstract result, then 70 evaluations on encoded finite rows."""
from pathlib import Path
import tempfile,os,shutil,subprocess
root=Path(__file__).resolve().parent/'lean'
if not __debug__: raise SystemExit('Please enable Python assertions.')
prefix=Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())
lean=prefix/'bin'/('lean.exe' if os.name=='nt' else 'lean')
version=subprocess.check_output([lean,'--short-version'],text=True).strip()
if version!='4.33.1': raise SystemExit('Use Lean 4.33.1. Found '+version)
with tempfile.TemporaryDirectory() as tmp:
    env=dict(os.environ, LEAN_PATH=tmp)
    for name in ('Selection','Single','Pair','Profile','CheckRows','Basic','Witness','Exact'):
        src=shutil.copy(root/(name+'.lean'),tmp)
        args=[lean,'-DwarningAsError=true']
        if name!='CheckRows':
            args.extend(['-o',name+'.olean'])
        else:
            assert sum(line.startswith('#guard ') for line in Path(src).read_text(encoding='utf-8').splitlines())==70
        log=subprocess.check_output([*args,name+'.lean'],env=env,cwd=tmp,encoding='utf-8')
        if name=='Pair':
            print(log.strip())
            assert log.count('does not depend on any axioms')==5
        if name=='Witness':
            for want in ['L=Witness.G blocked[And.left] | R=Witness.T allowed',
                         'L=Witness.G allowed | R=Witness.T blocked[And.right]',
                         'hit | L=Witness.G blocked[And.left] | R=Witness.T blocked[And.right]']:
                assert want in log
            print(log.strip())
        if name=='Profile':
            print(log.strip())
            assert log.count('does not depend on any axioms')==3
        if name=='Exact':
            print(log.strip())
            for case in ['Witness.S','Witness.G','Witness.T','ExactTest.augmented']:
                assert case+' ban-only' in log
        print(name,'OK')
print('Passed the abstract results and 70 encoded class comparisons. Counts are tested by verify.py.')
