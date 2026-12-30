"""Regenerate the fifty strict extensions in scratch. Called by check.py."""
import csv
import hashlib
import importlib.util
import json
import shutil
import tempfile
import textwrap
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
S1 = HERE.parent / 'S1'
BINDER = {
    'propext': '∀ {a b : Prop}, (a ↔ b) → a = b',
    'Classical.choice': '∀ {α : Sort 1}, Nonempty α → α',
    'Quot.sound': '∀ {α : Sort 1} {r : α → α → Prop} {a b : α}, r a b → Quot.mk r a = Quot.mk r b',
}


def names(text):
    return frozenset(text.split()) - {'-'}


def formatted(values):
    return ' '.join(sorted(values)) or '-'


def source(replay, name, statement, script, added):
    """Bind the original proof locally, then ignore the extra arguments."""
    binders = ' '.join('(_ : ' + BINDER[a] + ')' for a in added)
    args = ' '.join('@' + a for a in added)
    body = textwrap.indent(script, '  ').lstrip()
    proof = (f'by\n  let hLocal : {statement} := {body}\n'
             f'  exact (fun {binders} => hLocal) {args}')
    return replay.SOURCE.format(name=name, statement=statement, proof=proof)


def experiment(lean, jobs, scratch):
    spec = importlib.util.spec_from_file_location('replay', S1 / 'replay.py')
    replay = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(replay)
    scripts = json.loads((S1 / 'data/scripts.json').read_text(encoding='utf-8'))
    types = json.loads((S1 / 'data/types.json').read_text(encoding='utf-8'))
    goals = {x['goal']: x['statement'] for x in replay.read_csv('goals.csv')}
    proofs = replay.read_csv('proofs.csv')
    d, a, by_goal, classes = {}, {}, {}, {}
    for row in proofs:
        g = row['goal']
        p = f"candidate_{g}_{row['action']}"
        a[p] = names(row['axiom_set'])
        d[p] = names(row['tracked'])
        by_goal.setdefault(g, []).append(p)
        classes[g, a[p]] = None
    assert len(d) == len(proofs) == 85 and len(classes) == 70
    assert scripts.keys() == types.keys() == d.keys()
    assert set(BINDER) == replay.AX
    requests = [(g, p, t) for g, t in classes for p in by_goal[g] if a[p] < t]
    assert len(requests) == 50
    minimal, chosen = set(), set()
    for ids in by_goal.values():
        for p in ids:
            if not any(d[q] < d[p] for q in ids):
                minimal.add(p)
                chosen.add(min(q for q in ids if d[q] == d[p]))
    assert len(minimal) == 56 and len(chosen) == 51

    # Use exactly the S1 projection and compare the digest of the actual type.
    shutil.copyfile(S1 / 'lean/Probe.lean', scratch / 'Probe.lean')
    replay.run(lean, scratch, scratch, '-DwarningAsError=true', '-o', 'Probe.olean', 'Probe.lean')

    def run_one(request):
        g, p, t = request
        new = 'aug_' + p.removeprefix('candidate_') + '_' + str(len(t))
        added = sorted(t - a[p])
        term = source(replay, new, goals[g], scripts[p], added)
        with tempfile.TemporaryDirectory(dir=scratch) as wd:
            path = Path(wd)
            (path / 'Test.lean').write_text(term, encoding='utf-8')
            replay.run(lean, path, scratch, 'Test.lean')
            raw = json.loads((path / 'graph.json').read_text(encoding='utf-8'))

        assert raw['targets'] == [new] and len(raw['checks']) == 1, new
        tag, (ty, axioms) = raw['checks'][0]
        digest = hashlib.sha256(ty.encode('utf-8')).hexdigest()
        assert tag == new and digest == types[p] and frozenset(axioms) == t, new
        graph = {x: (k, s, v) for x, (k, (s, v)) in raw['rows']}
        assert len(graph) == len(raw['rows']) and graph[new][0] == 'thm', new
        assert all(y in graph for _, s, v in graph.values() for y in s + v), new
        typ = replay.closure(graph, graph[new][1])
        val = replay.closure(graph, graph[new][2])
        assert not any(x.startswith('candidate_') for x in typ | val), new
        actual = frozenset(axioms) | {
            x for x in val - typ if x in replay.AX or
            (graph[x][0] == 'thm' and replay.NAMES.fullmatch(x))
        }
        assert actual == d[p] | t, (new, actual ^ (d[p] | t))
        lost = not any(q in chosen and a[q] == t for q in by_goal[g])
        role = 'yes' if p in chosen else ('tie' if p in minimal else 'nonminimal')
        return [g, p, new, formatted(t), formatted(added), len(actual), formatted(actual),
                'yes' if lost else 'no', role, digest]

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        rows = list(pool.map(run_one, requests))
    assert len(rows) == len({row[2] for row in rows}) == 50
    result = scratch / 'terms.csv'
    with result.open('w', newline='', encoding='utf-8') as f:
        writer = csv.writer(f)
        writer.writerow(['goal', 'seed', 'fresh_id', 'requested', 'added', 'monitored_n',
                         'actual_D', 'lost', 'selected_seed', 'type_sha256'])
        writer.writerows(rows)
    assert result.read_bytes() == (HERE / 'data/terms.csv').read_bytes(), 'terms.csv differs'
    print('PASS 50/50 fresh terms. Type, axioms and monitored names match the archive.')


if __name__ == '__main__':
    raise SystemExit('Run python3 -I -B check.py --lean instead.')
