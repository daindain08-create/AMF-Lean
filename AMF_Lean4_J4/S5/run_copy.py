"""Regenerate both finite copy menus from trusted S1, S4 and review inputs."""
import csv
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from pathlib import Path

ROOT = Path(__file__).resolve().parent
S1, S4 = ROOT.parent / 'S1', ROOT.parent / 'S4'
sys.dont_write_bytecode = True
sys.path[1:1] = [str(S1), str(S4)]
import replay
import extend

CREA = (ROOT / 'CREA_J2_check_copy.lean').read_text(encoding='utf-8')
SELECTOR = CREA[CREA.index('partial def clo'):CREA.index('theorem G25')]
COPY = CREA[CREA.index('open Lean Elab Command in\n/-- root'):
            CREA.index('open Lean Elab Command in\nrun_cmd')]
# Control: disable exactly the expression transformations, leaving recursion intact.
PLAIN = (COPY[:COPY.index('  let strip')] + '  let strip (e : Expr) := e\n'
         + COPY[COPY.index('  let sdeps'):])
UNSUPPORTED = {'plain': 'cannot copy ByteArray.IsValidUTF8.intro',
               'crea': 'cannot copy Lean.Grind.OrderedRing.mk'}
RUNNER = """
open Lean Elab Command in
set_option maxHeartbeats 40000000 in
run_cmd do
  try
    let k ← launder `seedWitness `copyWitness
    let env ← getEnv
    let some (.thmInfo a) := env.find? `seedWitness | throwError "source missing"
    let some (.thmInfo b) := env.find? `copyWitness | throwError "copy missing"
    unless a.levelParams == b.levelParams && Expr.equal a.type b.type && !b.value.hasSorry do
      throwError "changed root"
    logInfo m!"S5Copies={k}"
  catch e => logInfo m!"S5Error={e.toMessageData}"
set_option maxHeartbeats 40000000 in
run_meta do
  let env ← getEnv
  let targets := if env.contains `copyWitness then [`seedWitness,`copyWitness] else [`seedWitness]
  L4Extract.exportGraph targets [] [`Classical.choice,`Quot.sound,`propext]
"""

def load_json(name):
    return json.loads((S1 / 'data' / name).read_text(encoding='utf-8'))


def parse(text):
    return frozenset(text.split()) - {'-'}


def fmt(s):
    return ' '.join(sorted(s)) or '-'


GOALS = {i['goal']: i['statement'] for i in replay.read_csv('goals.csv')}
SCRIPTS = load_json('scripts.json')
TYPES = load_json('types.json')
D = {g: {} for g in GOALS}
A = {}
for r in replay.read_csv('proofs.csv'):
    g = r['goal']
    p = f"candidate_{g}_{r['action']}"
    assert p not in A
    D[g][p] = parse(r['tracked'])
    A[p] = parse(r['axiom_set'])
    assert D[g][p] & replay.AX == A[p]
assert len(D) == 40 and len(A) == 85 and A.keys() == TYPES.keys() == SCRIPTS.keys()


def generate(g, p, t, label):
    if A[p] < t:
        term = extend.source(replay, 'seedWitness', GOALS[g], SCRIPTS[p], sorted(t - A[p]))
    else:
        assert A[p] == t
        term = replay.SOURCE.format(name='seedWitness', statement=GOALS[g], proof=SCRIPTS[p])
    # Keep the S1 target comparison and replace its final graph export by the paired export.
    return term[:term.rindex('set_option maxHeartbeats')] + SELECTOR + (
        COPY if label == 'crea' else PLAIN) + RUNNER


def measure(case, *, label, lean, tmp):
    g, p, t = case
    row = dict(goal=g, seed=p, t=fmt(t), base_D=fmt(D[g][p] | t),
               status='', copies='', actual_D='', comment='')
    with tempfile.TemporaryDirectory(dir=tmp) as scratch:
        wd = Path(scratch)
        (wd / 'Test.lean').write_text(generate(g, p, t, label), encoding='utf-8')
        run = subprocess.run([lean, '-j2', 'Test.lean'], cwd=wd, env=dict(os.environ, LEAN_PATH=str(tmp)),
                             encoding='utf-8', stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             timeout=480)
        if run.returncode or 'uses `sorry`' in run.stdout:
            raise RuntimeError((case, run.stdout[:1400]))
        marks = [s for s in run.stdout.splitlines() if s.startswith(('S5Copies=', 'S5Error='))]
        assert len(marks) == 1, (case, run.stdout[:1400])
        kind, detail = marks[0].split('=', 1)
        targets = ['seedWitness']
        if kind == 'S5Error':
            if detail != UNSUPPORTED[label]:
                raise RuntimeError((case, detail))
            row.update(status='unsupported', comment=detail)
        else:
            assert int(detail) > 0
            targets.append('copyWitness')
            row.update(copies=int(detail))
        raw = json.loads((wd / 'graph.json').read_text(encoding='utf-8'))

    graph = {n: (k, s, v) for n, (k, (s, v)) in raw['rows']}
    assert len(graph) == len(raw['rows'])
    assert all(c in graph for _, s, v in graph.values() for c in s + v)
    assert raw['targets'] == targets and len(raw['checks']) == len(targets)
    for name, (tag, (ty, axioms)) in zip(targets, raw['checks']):
        assert name == tag and graph[name][0] == 'thm'
        assert hashlib.sha256(ty.encode('utf-8')).hexdigest() == TYPES[p], (case, name, 'type')
        typ = replay.closure(graph, graph[name][1])
        val = replay.closure(graph, graph[name][2])
        assert not any(n.startswith('candidate_') or n == 'seedWitness' for n in typ | val)
        # Score with the S1 projection. The reviewer's selector only chooses what to copy.
        obs = frozenset(axioms) | {n for n in val - typ if n in replay.AX or
                                   (graph[n][0] == 'thm' and replay.NAMES.fullmatch(n))}
        assert frozenset(axioms) == t, (case, name, 'profile')
        if name == 'seedWitness':
            assert obs == D[g][p] | t, (case, 'base', obs ^ (D[g][p] | t))
        else:
            row.update(actual_D=fmt(obs), status='only_axioms' if obs == t else 'residual')
    return row


def regenerate(jobs, out):
    prefix = subprocess.check_output(['lean', '--print-prefix'], cwd=S1, encoding='utf-8').strip()
    lean = Path(prefix) / 'bin' / 'lean'
    version = subprocess.check_output([lean, '--version'], encoding='utf-8').strip()
    if '4.33.1,' not in version or '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in version:
        raise SystemExit('Supply the specified Lean 4.33.1 release.')
    print(version, flush=True)
    cases = [(g, p, t) for g, pool in D.items() for p in sorted(pool)
             for t in sorted({A[q] for q in pool if A[p] <= A[q]}, key=fmt)]
    assert len(cases) == 135
    assert sum(A[p] < t for g, p, t in cases) == 50
    with tempfile.TemporaryDirectory() as root:
        tmp = Path(root)
        shutil.copyfile(S1 / 'lean/Probe.lean', tmp / 'Probe.lean')
        replay.run(lean, tmp, tmp, '-DwarningAsError=true', '-o', 'Probe.olean', 'Probe.lean')
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for label in ('crea', 'plain'):
                task = partial(measure, label=label, lean=lean, tmp=tmp)
                name = 'runs_' + label + '.csv'
                counts = Counter()
                with (out / name).open('w', newline='', encoding='utf-8') as f:
                    for i, row in enumerate(pool.map(task, cases), 1):
                        if i == 1:
                            writer = csv.DictWriter(f, fieldnames=list(row))
                            writer.writeheader()
                        writer.writerow(row)
                        counts[row['status']] += 1
                        if i % 45 == 0:
                            print(label, i, 'of 135', dict(counts), flush=True)
                if (out / name).read_bytes() != (ROOT / 'data' / name).read_bytes():
                    raise ValueError('Replay differs from ' + name)
                print('PASS', name, 'matches byte for byte, including unsupported rows.', flush=True)


if __name__ == '__main__':
    raise SystemExit('Use python3 -IB check.py --lean --jobs 3')
