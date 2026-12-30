"""Audit the accompanying J4 files. Python 3.10+. Local trusted copies only."""
from pathlib import Path
from hashlib import sha256
import sys, subprocess as sp, argparse, os, shutil
ROOT=Path(__file__).resolve().parent
def check(ok,message):
    if not ok: raise SystemExit(message)
def files(d):
    expected=(d/'CHECKSUMS.sha256').read_text(encoding='utf-8').splitlines()
    paths=set()
    for line in expected:
        h,rel=line.split('  ',1)
        f=d/rel
        check(rel not in paths and f.is_file() and not f.is_symlink() and d in f.resolve().parents,rel)
        check(sha256(f.read_bytes()).hexdigest()==h,'Changed file '+rel)
        paths.add(rel)
    print('PASS',len(paths),'listed files in',d.name,flush=True)
def run(section,script,*args,expect=None):
    w=ROOT/section
    print('Checking',section,script,*args,flush=True)
    r=sp.run([sys.executable,'-I','-B','-X','utf8',script,*args],cwd=w,
             check=True,stdout=sp.PIPE,encoding='utf-8',env={**os.environ,'PYTHONIOENCODING':'utf-8'})
    if expect:
        check(r.stdout==(w/expect).read_text(encoding='utf-8'),'Unexpected transcript '+script)
    print(r.stdout.strip() if section.startswith(('S4','S5','S6')) or script in ['optional.py','theory.py','attempts.py'] else '\n'.join(r.stdout.strip().splitlines()[-2:]),flush=True)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',action='store_true',help='Also execute Lean 4.33.1 independently on the 240 attempts, the proof pool, 50 extensions, three sets of 135 copy attempts, n23 controls, Proposition 3 and the 39- and 38-seed certificates.')
    p.add_argument('--js',action='store_true',help='Also test the embedded JavaScript with Node.')
    p.add_argument('--jobs',type=int,choices=[1,2,3,4],default=2)
    a=p.parse_args()
    check(sys.version_info >= (3,10) and __debug__,'Use Python 3.10+ without optimization.')
    for d in (ROOT,ROOT/'S1',ROOT/'S2',ROOT/'S3',ROOT/'S4',ROOT/'S5',ROOT/'S6'): files(d)
    run('S1','design/build.py')
    run('S1','crosscheck.py')
    run('S1','verify.py',expect='expected.txt')
    run('S1','sensitivity.py','.')
    run('S1','optional.py')
    run('S2','recount.py',expect='expected.txt')
    run('S3','check.py')
    run('S4','recheck.py')
    run('S4','kcheck.py')
    if not a.lean:
        run('S4','check.py')
        run('S5','check.py')
        run('S5/Certificate','encode.py')
        run('S6','check.py')
    if a.js:
        check(shutil.which('node'),'Install Node for --js')
        for part in ('S1','S3'):
            sp.run(['node','check.cjs'],check=True,cwd=ROOT/part)
    if a.lean:
        check(shutil.which('lean'),'Supply Lean 4.33.1 on PATH.')
        ver=sp.check_output(['lean','--version'],cwd=ROOT/'S1',text=True).strip()
        print(ver,flush=True)
        check('4.33.1,' in ver and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in ver,'Unexpected Lean release')
        run('S1','theory.py')
        run('S1','attempts.py')
        run('S1','replay.py','--jobs',str(a.jobs))
        run('S4','check.py','--lean','--jobs',str(a.jobs))
        run('S5','check.py','--lean','--jobs',str(a.jobs))
        run('S5/Certificate','encode.py','--lean')
        run('S6','check.py','--lean','--jobs',str(a.jobs))
    print('PASS. Python records'+(' + JS checks' if a.js else '')+(' + Lean S1, S4, S5 and S6 including minimum39, minimum38 and Proposition 3' if a.lean else ' (no Lean run)')+'. No model calls or upstream builds.')
if __name__=='__main__':main()
