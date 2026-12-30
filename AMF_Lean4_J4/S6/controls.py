"""Optional negative controls on scratch copies of the 38-seed certificate."""
import ast
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit('Use Python without -O.')
subprocess.run([sys.executable, '-IB', 'encode_v2.py'], cwd=here, check=True)
source = (here/'FixedCopyV2.lean').read_text(encoding='utf-8')

def definition(key):
    rows=[s for s in source.splitlines() if s.startswith('def '+key+' : ')]
    assert len(rows)==1
    return rows[0]

def rows(key):
    return ast.literal_eval(definition(key).split(' := ')[1])

# Retain grind in place of omega at n23. This loses exact A2.
chosen = definition('chosen')
assert chosen.count('s48,') == 1 and 's47,' not in chosen
assert '-- candidate_n23_omega\ndef s48 ' in source
assert '-- candidate_n23_grind\ndef s47 ' in source
wrong = source.replace(chosen, chosen.replace('s48,','s47,'))
# Give the n23 seed a hypothetical second goal. The capacity bound should fail.
# The extra row is an artificial encoding edit and does not describe a Lean term.
identifier, outputs=rows('s48')
borrowed=rows('obligations')[0]
assert identifier==48 and borrowed[0] not in {i for i,d in outputs}
two=source.replace(definition('s48'), 'def s48 : Seed := '+str((identifier,outputs+[borrowed])))
with tempfile.TemporaryDirectory() as tmp:
    build=Path(tmp)
    env=dict(os.environ,LEAN_PATH=tmp)
    ver=subprocess.check_output(['lean','--version'],cwd=here.parent/'S1',text=True)
    assert '4.33.1,' in ver and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in ver
    lean=Path(subprocess.check_output(['lean','--print-prefix'],cwd=here.parent/'S1',text=True).strip())/'bin/lean'
    shutil.copyfile(here.parent/'S5/Certificate/Menu.lean',build/'Menu.lean')
    subprocess.run([lean,'-o','Menu.olean','Menu.lean'],cwd=tmp,env=env,check=True,timeout=480)
    for name,contents,reason in [('Original',source,None),('GrindOnly',wrong,'old.all (serves chosen)'),
                                  ('AcrossGoals',two,'List.countP (supplies s) obligations')]:
        f=build/(name+'.lean')
        f.write_text(contents,encoding='utf-8')
        result=subprocess.run([lean,'-j2',f.name],cwd=tmp,env=env,stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT,text=True,timeout=480)
        msg=result.stdout
        if reason is None:
            assert result.returncode==0 and "'FixedCopyV2.minimum38' depends on axioms" in msg,msg
            print('PASS original 38-seed certificate')
        else:
            assert result.returncode==1 and msg.count('error:')==1,msg
            assert 'Tactic '+chr(96)+'decide'+chr(96)+' proved' in msg and 'is false' in msg and reason in msg,msg
            print('PASS',name,'rejected at the intended calculation',reason)
