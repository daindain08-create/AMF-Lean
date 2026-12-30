"""Reconstruct the v2 Lean certificate in memory from S1/S5. Verify its bytes."""
from pathlib import Path
from collections import defaultdict
import csv

if not __debug__:
    raise SystemExit('Use Python without -O.')
here = Path(__file__).resolve().parent
root = here.parent


def read(path):
    with path.open(encoding='utf-8-sig', newline='') as f:
        return list(csv.DictReader(f))


def names(s):
    return frozenset(s.split()) - {'-'}


old = {}
groups = defaultdict(list)
for r in read(root/'S1/data/proofs.csv'):
    g = r['goal']
    p = 'candidate_' + g + '_' + r['action']
    old[p] = g, names(r['axiom_set']), names(r['tracked'])
    groups[g].append(p)

# Match the order defined in the S5 codebook, without parsing its comments.
ids = sorted(old)
profiles = sorted({(g, tuple(sorted(t))) for g, t, _ in old.values()})
tracked = sorted(set().union(*(d for _, _, d in old.values())))
assert (len(ids), len(profiles), len(tracked)) == (85, 70, 316)


def row(g, t, d):
    return profiles.index((g, tuple(sorted(t)))), sum(1 << tracked.index(x) for x in d)


out = defaultdict(list)
for r in read(root/'S5/data/runs_v2.csv'):
    assert r['status'] == 'only_axioms'
    g, p, t = r['goal'], r['seed'], names(r['t'])
    assert g == old[p][0] and old[p][1] <= t
    for field in ('base_D', 'actual_D'):
        out[p].append(row(g, t, names(r[field])))
assert sum(map(len, out.values())) == 270

# For this instance each nonempty group admits a single least profile.
# Choose its first seed as a witness. One old row per group suffices for the lower bound.
chosen, obligations = [], []
for g, ps in sorted(groups.items()):
    k = min(p for p in ps if all(old[p][1] <= old[q][1] for q in ps))
    chosen.append(k)
    obligations.append(row(*old[min(ps)]))
assert len(chosen) == len(obligations) == 38

def refs(seeds):
    return '[' + ', '.join('s' + str(ids.index(p)) for p in seeds) + ']'


lines = ['import Menu', 'namespace FixedCopyV2', 'open Menu',
         'set_option maxRecDepth 10000', 'set_option maxHeartbeats 8000000']
for i, p in enumerate(ids):
    lines.extend(['-- ' + p, f'def s{i} : Seed := ({i}, {out[p]})'])
lines.extend(['def pool : List Seed := ' + refs(ids),
              'def old : List Row := ' + str([row(*old[p]) for p in ids]),
              'def chosen : List Seed := ' + refs(chosen),
              'def obligations : List Row := ' + str(obligations)])
proof = (root / 'S5/Certificate/Proof.inc').read_text(encoding='utf-8')
proof = proof.replace('39', '38').replace('FixedCopy', 'FixedCopyV2')
regenerated = ('\n'.join(lines) + '\n' + proof).encode('utf-8')
assert regenerated == (here/'FixedCopyV2.lean').read_bytes()
print('PASS FixedCopyV2.lean matches the regenerated certificate byte for byte.')
