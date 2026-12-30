"""Check profile hypotheses and count changed classes without using the published optimum."""
import csv
import math
from collections import defaultdict
from pathlib import Path
import sys

def read(path):
    with Path(path).open(encoding='utf-8-sig', newline='') as f:
        return list(csv.DictReader(f))

def names(s):
    return frozenset(s.split()) - {'-'}

def check(proofs_csv, runs_csv):
    groups = defaultdict(dict)
    for row in read(proofs_csv):
        goal = row['goal']
        seed = 'candidate_'+goal+'_'+row['action']
        a = names(row['axiom_set'])
        d = names(row['tracked'])
        assert a == d & {'propext', 'Classical.choice', 'Quot.sound'}
        assert seed not in groups[goal]
        groups[goal][seed] = (a,d)
    expected = {(goal,seed,t) for goal,pool in groups.items()
                for seed,(a,d) in pool.items()
                for t in {x for x,_ in pool.values()} if a <= t}
    observed = set()
    for row in read(runs_csv):
        goal,seed = row['goal'],row['seed']
        a,d = groups[goal][seed]
        t = names(row['t'])
        assert a <= t and names(row['base_D']) == d | t
        assert names(row['actual_D']) == t and row['status'] == 'only_axioms'
        key = goal,seed,t
        assert key not in observed
        observed.add(key)
    assert observed == expected
    choices, unchanged, changed = [], [], []
    for goal,pool in sorted(groups.items()):
        profiles = {x for x,_ in pool.values()}
        least = [p for p,(a,_) in pool.items() if all(a <= t for t in profiles)]
        assert least
        choices.append(len(least))
        for t in profiles:
            target = unchanged if (t,t) in pool.values() else changed
            target.append((goal,sorted(t)))
    assert (len(choices),math.prod(choices),len(changed)) == (38,512,67)
    assert unchanged == [('n07', []), ('n10', []), ('n16', [])]
    print('old IDs',sum(map(len,groups.values())),'routes',len(expected))
    print('least profiles',len(choices),'optimal selections',math.prod(choices))
    print('changed classes for every covering selection',len(changed))
    print('unchanged classes',unchanged)

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    root = Path(__file__).resolve().parent.parent
    check(root/'S1/data/proofs.csv',root/'S5/data/runs_v2.csv')
