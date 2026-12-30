"""Verify J4 S6. Add --lean to compile the proofs and replay the v2 measurements."""
import argparse
import csv
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
COMMIT = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'


def read(path):
    with path.open(encoding='utf-8-sig', newline='') as f:
        return list(csv.DictReader(f))


def support(s):
    return set(s.split()) - {'-'}


def check_counts():
    counts = read(HERE/'data/strict_counts.csv')
    records = read(ROOT/'S5/data/runs_v2.csv')
    assert len(counts) == len(records) == 135
    for m, a in zip(counts, records):
        assert all(m[field] == a[field] for field in ('goal', 'seed', 't', 'copies'))
        assert a['status'] == 'only_axioms' and a['actual_D'] == m['t'] and not a['comment']
        assert int(m['before']) == len(support(a['base_D']))
        assert int(m['after']) == len(support(a['actual_D']))
        assert int(m['copies']) == sum(int(m[k]) for k in ('theorems','definitions','inductives'))
        assert int(m['new_names']) == sum(int(m[k]) for k in ('copies','constructors','recursors'))
    assert sum(m['copies'] != m['new_names'] for m in counts) == 23
    controls = read(HERE/'data/n23.csv')
    assert [r['condition'] for r in controls] == [
        'v1', 'v2', 'preserve_annotation', 'onlybang', 'onlyquestion']
    assert len({(r['getElem_bang_annotation'], r['getElem_question_annotation'])
                for r in controls[1:]}) == 4
    for r in controls:
        counts = tuple(int(r[k]) for k in ('copies', 'new_names', 'reachable_new_names'))
        assert counts == ((596,596,596) if r['condition']=='v1' else (598,600,599))
        on = bool(int(r['getElem_bang_annotation']) or int(r['getElem_question_annotation']))
        assert int(r['tracked_count']) == (44 if on else 3)
        assert int(r['Nat.add_pos_right_tracked']) == int(on)
    print('PASS recorded counts for 135 routes and the five n23 controls.', flush=True)


def run_py(name, *args, env=None):
    subprocess.run([sys.executable, '-IB', '-X', 'utf8', str(HERE/name), *args],
                   cwd=HERE, check=True, env=env)


def run_lean(jobs):
    prefix = Path(subprocess.check_output(['lean','--print-prefix'], cwd=ROOT/'S1', text=True).strip())
    lean = prefix/'bin/lean'
    version = subprocess.check_output([lean,'--version'], text=True).strip()
    if '4.33.1,' not in version or COMMIT not in version:
        raise SystemExit('Supply Lean 4.33.1 from S1/lean-toolchain.')
    print(version, flush=True)
    env = dict(os.environ, PATH=str(prefix/'bin')+os.pathsep+os.environ['PATH'])
    with tempfile.TemporaryDirectory() as tmp:
        build = Path(tmp)
        for src in [ROOT/'S1/lean/Selection.lean', ROOT/'S4/Coverage.lean',
                    HERE/'AxiomSupport.lean', ROOT/'S5/Certificate/Menu.lean',
                    HERE/'FixedCopyV2.lean']:
            shutil.copyfile(src, build/src.name)
            text = subprocess.check_output([lean, '-j2', '-DwarningAsError=true',
                                            '-o', src.stem+'.olean', src.name],
                                           cwd=build, env=dict(env, LEAN_PATH=tmp), text=True)
            if src.parent == HERE:
                print(text.strip(), flush=True)
                if src.stem == 'AxiomSupport':
                    for lemma in ('cover_iff_axiom_bans', 'cover_iff_represents',
                                  'answer_iff', 'change_iff'):
                        assert f"'AxiomSupport.{lemma}' does not depend on any axioms" in text
                else:
                    assert "'FixedCopyV2.minimum38' depends on axioms: [propext, Classical.choice, Quot.sound]" in text
    run_py('causal_n23.py', env=env)
    run_py('strict.py', str(jobs), env=env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true', help='Compile, run n23 controls and replay 135 v2 routes.')
    parser.add_argument('--jobs', type=int, choices=range(1, 5), default=2)
    args = parser.parse_args()
    if sys.version_info < (3, 10) or not __debug__:
        raise SystemExit('Use Python 3.10+ without -O.')
    for name in ['compare_all.py', 'check_axioms.py', 'verify_v2.py', 'encode_v2.py']:
        run_py(name)
    check_counts()
    if args.lean:
        run_lean(args.jobs)
    print('PASS S6. ' + ('Lean proofs, five n23 controls and 135 v2 copies.'
                         if args.lean else 'Records and encoding only. No Lean execution.'))


if __name__ == '__main__':
    main()
