"""Check the complete L6 search table for Supplement S1 using Lean 4.33.1.

Run python3 attempts.py in the extracted supplement, or supply its directory.
Use trusted files only. Lean source executes locally. This diagnostic stage
precedes the isolated proof and dependency checks in replay.py.
"""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ACTIONS = ('simp', 'omega', 'grind', 'build', 'subst', 'split')
# Digest of the ordered (ID, statement) pairs from the frozen 40-goal input.
GOALS = 'ccd54183c8b6c030b5f95533e45e64f30f087e50818b1d4d906413e47490ae40'
HEADER = """import Lean
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

"""
TACTICS = {
    'simp': 'try simp_all',
    'omega': 'omega',
    'grind': 'grind',
    'build': ('solve_by_elim (maxDepth := 3) [And.intro, And.left, And.right, '
              'Or.inl, Or.inr, Iff.intro, Nat.le_refl]'),
    'subst': ('subst_vars\n  first | assumption | rfl | (symm; assumption) | '
              '(congr 1 <;> assumption)'),
}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def script(statement, action):
    """Generate the L6 tactic text before consulting any outcomes."""
    head = 'by\n  intros\n  '
    if action != 'split':
        return head + TACTICS[action]
    # The L6 rule is specific to this collection's leading binders.
    groups = re.findall(r"\(([\w\s']+)\s*:\s*([^()]+)\)", statement.split(',', 1)[0])
    binders = [(v, typ.strip()) for vs, typ in groups for v in vs.split()]
    lists = [v for v, typ in binders if typ.startswith('List ')]
    naturals = [v for v, typ in binders if typ == 'Nat']
    choices = lists or naturals
    if not choices:
        return head + 'constructor <;> grind'
    return ('by\n  intro ' + ' '.join(v for v, _ in binders) +
            '\n  induction ' + choices[0] +
            ' <;> simp_all [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]')


def diagnose(lean, goals, action):
    # Reproduce the six original batches. Attribute each error by source line.
    source, owner, proposed = HEADER, {}, {}
    for goal, statement in goals:
        name = f'candidate_{goal}_{action}'
        proposed[name] = script(statement, action)
        decl = f'section\ntheorem {name} : {statement} := {proposed[name]}\nend\n'
        begin = source.count('\n') + 1
        for line in range(begin, begin + decl.count('\n')):
            owner[line] = name
        source += decl
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / 'Attempt.lean').write_text(source, encoding='utf-8')
        run = subprocess.run([lean, '-j2', '--json', 'Attempt.lean'], cwd=tmp,
                             env=dict(os.environ, LEAN_PATH=tmp), timeout=480,
                             capture_output=True, encoding='utf-8')
    check(run.returncode in (0, 1) and not run.stderr,
          f'Lean process failed ({run.returncode}) {run.stderr[:600]}')
    failed = set()
    for line in run.stdout.splitlines():
        item = json.loads(line)
        if item['severity'] == 'error' or 'declaration uses `sorry`' in item['data']:
            check(item['pos']['line'] in owner, 'unassigned error ' + item['data'])
            failed.add(owner[item['pos']['line']])
    check(bool(run.returncode) == bool(failed), 'diagnostic exit status mismatch')
    print(f'{action:5} {len(proposed):4} {len(proposed)-len(failed):6} {len(failed):6}', flush=True)
    return {k: v for k, v in proposed.items() if k not in failed}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', nargs='?', type=Path, default=Path(__file__).resolve().parent,
                        help='supplement directory containing data/')
    data = parser.parse_args().directory / 'data'

    def read(name):
        with (data / name).open(encoding='utf-8-sig', newline='') as f:
            return list(csv.DictReader(f))

    goals = [(r['goal'], r['statement']) for r in read('goals.csv')]
    encoded = json.dumps(goals, ensure_ascii=False, separators=(',', ':')).encode('utf-8')
    check(hashlib.sha256(encoded).hexdigest() == GOALS, '40-goal input differs from L6')
    prefix = subprocess.check_output(['lean', '--print-prefix'], encoding='utf-8').strip()
    lean = Path(prefix) / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    version = subprocess.check_output([lean, '--short-version'], encoding='utf-8').strip()
    check(version == '4.33.1', 'Use Lean 4.33.1')
    print('Lean 4.33.1, six diagnostic batches of 40 declarations')
    print('Rule   All Passed Failed')
    passed = {}
    for action in ACTIONS:
        passed.update(diagnose(lean, goals, action))

    # Load the expected successes after the six diagnostic runs.
    scripts = json.loads((data / 'scripts.json').read_text(encoding='utf-8'))
    recorded = [f"candidate_{r['goal']}_{r['action']}" for r in read('proofs.csv')]
    ordered = [f'candidate_{g}_{a}' for g, _ in goals for a in ACTIONS
               if f'candidate_{g}_{a}' in passed]
    check(len(passed) == 85 and set(passed) == set(recorded),
          f'new {sorted(set(passed)-set(recorded))}, lost {sorted(set(recorded)-set(passed))}')
    check(recorded == ordered, 'registration order differs or IDs repeat')
    check(scripts == passed, 'successful script text or script IDs differ')
    missing = [g for g, _ in goals if all(f'candidate_{g}_{a}' not in passed for a in ACTIONS)]
    check(missing == ['n05', 'n24'], 'unexpected unsolved goals')
    print('Total  240     85    155')
    print('No passing declaration for n05 and n24.')
    print('PASS. All decisions match the successful pool. Registration order and scripts match.')
    print('Run python3 replay.py --jobs 1 to check successful proofs and monitored sets separately.')


if __name__ == '__main__':
    main()
