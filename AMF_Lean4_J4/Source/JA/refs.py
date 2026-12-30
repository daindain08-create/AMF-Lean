"""Load the 28 sources, in the same order as the English bibliography."""
from pathlib import Path
keys='key author title venue url type location note link'.split()
items=[]
for line in Path('bibliography.psv').read_text(encoding='utf-8').splitlines():
    fields = line.split('|')
    if len(fields) != len(keys):
        raise ValueError('Unexpected source field count')
    items.append(dict(zip(keys,fields)))
if len(items)!=28 or len({x['key'] for x in items})!=28:
    raise ValueError('Expected 28 distinct source keys')
