"""Two optional negative tests on temporary copies of the fixed instance."""
from pathlib import Path
import ast, os, shutil, subprocess as sp, sys, tempfile

HERE = Path(__file__).resolve().parent

def check():
    if not __debug__:
        raise RuntimeError('Use Python without -O')
    sp.run([sys.executable, '-IB', 'encode.py', '--lean'], cwd=HERE, check=True)
    source = (HERE/'FixedCopy.lean').read_text(encoding='utf8')
    def definition(name):
        return next(x for x in source.splitlines() if x.startswith('def '+name+' : '))
    # s47 and s48 are grind and omega at n23. Class 38 has all three axioms.
    chosen = definition('chosen')
    assert chosen.count('s47, s48,') == 1
    omit = source.replace(chosen, chosen.replace('s47, s48,','s48, s48,'))
    omega = definition('s48')
    _, grind_rows = ast.literal_eval(definition('s47').split(' := ')[1])
    tag, omega_rows = ast.literal_eval(omega.split(' := ')[1])
    borrowed = grind_rows[-1]
    assert tag == 48 and borrowed[0] == 38 and borrowed not in omega_rows
    stronger = source.replace(omega, 'def s48 : Seed := '+str((tag, omega_rows+[borrowed])))
    with tempfile.TemporaryDirectory() as work:
        env = dict(os.environ, LEAN_PATH=work)
        shutil.copyfile(HERE/'Menu.lean', Path(work)/'Menu.lean')
        sp.run(['lean','-o','Menu.olean','Menu.lean'], cwd=work, env=env, check=True, timeout=480)
        for name, text, message in (
                ('OmitGrind', omit, 'old.all (serves chosen)'),
                ('StrongerOmega', stronger, 'List.countP (supplies s) obligations')):
            f = Path(work)/(name+'.lean')
            f.write_text(text,encoding='utf8')
            p = sp.run(['lean',f.name],cwd=work,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,
                       encoding='utf8',timeout=480)
            assert p.returncode == 1 and p.stdout.count('error:') == 1, p.stdout
            assert 'Tactic `decide` proved' in p.stdout and message in p.stdout and 'is false' in p.stdout, p.stdout
            print('PASS', name, 'rejected as expected at',message)

if __name__ == '__main__':
    check()
