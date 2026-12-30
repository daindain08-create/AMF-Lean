"""Replay successful L6 scripts with the original dependency projection.

Use Python 3.10+ and Lean 4.33.1 on PATH. Run only trusted copies of these
files. Statements and scripts become Lean source and execute locally.
Each proof runs in its own process and scratch directory. This checks the
successful pool only. It does not search for new proofs or repeat failures.
"""
import argparse
import hashlib
import csv
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor

BASE = Path(__file__).resolve().parent
AX = {'Classical.choice', 'Quot.sound', 'propext'}
NAMES = re.compile(r"(Nat|List|And|Or|Eq|Iff|Prod|Bool|Classical|Quot)\.[A-Za-z][\w']*")
# Reproduces L6 src/lab.py, src/observe.py and isolate.py. The type is also
# elaborated separately, then compared including binder names.
SOURCE = """import Probe
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section
theorem {name} : {statement} := {proof}
end

def spec_{name} : Prop := {statement}
open Lean
set_option maxHeartbeats 20000000 in
run_meta do
  let env ← getEnv
  let some (.thmInfo th) := env.find? `{name} | throwError "unknown theorem"
  let some spec := env.find? `spec_{name} | throwError "unknown target"
  let some ty := spec.value? | throwError "missing type"
  unless th.levelParams == spec.levelParams && Expr.equal th.type ty && !th.value.hasSorry do
    throwError "invalid proof or changed type"

set_option maxHeartbeats 20000000 in
run_meta L4Extract.exportGraph [`{name}] [] [`Classical.choice,`Quot.sound,`propext]
"""


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_csv(filename):
    with (BASE / 'data' / filename).open(encoding='utf-8-sig', newline='') as f:
        return list(csv.DictReader(f))


def run(lean, directory, module_path, *arguments):
    env = dict(os.environ, LEAN_PATH=str(module_path))
    proc = subprocess.run([lean, '-j2', *arguments], cwd=directory, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          encoding='utf-8', timeout=480)
    if proc.returncode or 'declaration uses `sorry`' in proc.stdout:
        raise RuntimeError(proc.stdout[:1800] or 'Lean failed')


def closure(graph, roots):
    todo = list(roots)
    seen = set()
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(graph[n][1])  # type and structural references
            todo.extend(graph[n][2])  # value references
    return seen


def inspect_one(lean, tmp, name, body, expected):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)
        (path / 'Test.lean').write_text(body, encoding='utf-8')
        run(lean, path, tmp, 'Test.lean')
        raw = json.loads((path / 'graph.json').read_text(encoding='utf-8'))
    require(raw['targets'] == [name] and len(raw['checks']) == 1, 'wrong target')
    root, (ty, axioms) = raw['checks'][0]
    types = json.loads((BASE / 'data/types.json').read_text(encoding='utf-8'))
    require(hashlib.sha256(ty.encode('utf-8')).hexdigest() == types[name],
            f'{name} type differs from the archived L6 type')
    require(root == name and set(axioms) <= AX, 'unexpected theorem or axiom')
    graph = {n: (k, t, v) for n, (k, (t, v)) in raw['rows']}
    require(len(graph) == len(raw['rows']), 'ambiguous name')
    require(graph[name][0] == 'thm', 'theorem expected')
    for _, t, v in graph.values():
        require(all(n in graph for n in t + v), 'incomplete reference graph')
    types = closure(graph, graph[name][1])
    values = closure(graph, graph[name][2])
    require(not any(n.startswith('candidate_') and not n.startswith(name + '.')
                    for n in types | values), 'unexpected proof dependency')
    # Include reported axioms even if they already occur in the target.
    tracked = set(axioms) | {n for n in values - types
                            if n in AX or (graph[n][0] == 'thm' and NAMES.fullmatch(n))}
    for key, actual in [('axiom_set', axioms), ('tracked', tracked)]:
        ref = expected[key]
        wanted = [] if ref == '-' else ref.split()
        require(sorted(actual) == sorted(wanted),
                f'{name} {key} differs, expected {wanted}, observed {sorted(actual)}')
    return f'{name} OK, axioms={len(axioms)}, monitored names={len(tracked)}'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('goal', nargs='?', help='Goal ID, e.g. n20. Default runs all 85 successful proofs.')
    parser.add_argument('--jobs', type=int, default=3, choices=range(1, 5))
    args = parser.parse_args()
    # Resolve the toolchain before changing into a scratch directory.
    prefix = subprocess.check_output(['lean', '--print-prefix'], encoding='utf-8').strip()
    lean = Path(prefix) / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    version = subprocess.check_output([lean, '--short-version'], encoding='utf-8').strip()
    require(version == '4.33.1', 'Use Lean 4.33.1')
    goals = read_csv('goals.csv')
    statements = {g['goal']: g['statement'] for g in goals}
    require(len(goals) == len(statements) == 40, 'expected 40 unique goals')
    scripts = json.loads((BASE / 'data/scripts.json').read_text(encoding='utf-8'))
    proofs = read_csv('proofs.csv')
    rows = {'candidate_' + r['goal'] + '_' + r['action']: r for r in proofs}
    require(len(rows) == len(proofs) == 85 and rows.keys() == scripts.keys(),
            'expected one script for each of 85 proof IDs')
    if args.goal is not None:
        require(args.goal in statements, 'unknown goal')
    jobs = [n for n, r in rows.items() if args.goal is None or r['goal'] == args.goal]
    require(jobs, 'no successful script for this goal')
    print(f'Lean {version} / {len(jobs)} independent processes', flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        shutil.copyfile(BASE / 'lean/Probe.lean', Path(tmp) / 'Probe.lean')
        run(lean, tmp, tmp, '-DwarningAsError=true', '-o', 'Probe.olean', 'Probe.lean')

        def check(name):
            require(re.fullmatch(r'candidate_n[0-9]{2}_[a-z]+', name), 'invalid proof ID')
            row = rows[name]
            source = SOURCE.format(name=name, statement=statements[row['goal']], proof=scripts[name])
            return inspect_one(lean, tmp, name, source, row)

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for line in pool.map(check, jobs):
                print(line, flush=True)
    print(f'PASS {len(jobs)} scripts. Target, axiom set and monitored names match.')


if __name__ == '__main__':
    main()
