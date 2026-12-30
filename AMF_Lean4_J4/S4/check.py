"""Recheck S4 tables. With --lean also compile Coverage and regenerate the terms."""
import argparse
import hashlib
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
S1 = HERE.parent / 'S1'
THEOREMS = ('cover_iff', 'gen_iff', 'no_extra_iff', 'replay_iff', 'cannot_replay')


def local_module(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + '.py'))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check_lean(jobs):
    path = Path(subprocess.check_output(['lean', '--print-prefix'], cwd=S1, text=True).strip())
    lean = path / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    if '4.33.1,' not in version or '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in version:
        raise SystemExit('Use the specified Lean 4.33.1 release.')
    print(version, flush=True)
    with tempfile.TemporaryDirectory() as wd:
        work = Path(wd)
        for src in [S1 / 'lean/Selection.lean', HERE / 'Coverage.lean']:
            shutil.copyfile(src, work / src.name)
            proc = subprocess.run(
                [lean, '-DwarningAsError=true', '-o', src.stem + '.olean', src.name],
                cwd=work, env=dict(os.environ, LEAN_PATH=wd), timeout=480,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf-8')
            if proc.returncode:
                raise SystemExit(proc.stdout)
        for name in THEOREMS:
            line = f"'Coverage.{name}' does not depend on any axioms"
            assert line in proc.stdout.splitlines(), 'Check #print axioms for ' + name
            print(line, flush=True)
    with tempfile.TemporaryDirectory() as wd:
        local_module('extend').experiment(lean, jobs, Path(wd))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean', action='store_true')
    p.add_argument('--jobs', type=int, choices=range(1, 5), default=2)
    args = p.parse_args()
    if sys.version_info < (3, 10) or not __debug__:
        raise SystemExit('Use Python 3.10+ without -O.')
    sys.dont_write_bytecode = True
    # A standalone S4 check needs these fixed S1 inputs only.
    for line in (HERE / 'S1-inputs.sha256').read_text(encoding='utf-8').splitlines():
        digest, rel = line.split('  ', 1)
        if hashlib.sha256((S1 / rel).read_bytes()).hexdigest() != digest:
            raise SystemExit('Unexpected S1 input: ' + rel)
    if args.lean:
        check_lean(args.jobs)
    local_module('check_tables').verify()
    print('PASS S4 tables' + (' and Lean replay.' if args.lean else ' (no Lean run).'))


if __name__ == '__main__':
    main()
