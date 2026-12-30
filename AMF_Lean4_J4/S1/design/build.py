from pathlib import Path as P
import csv,json,os
if not __debug__: raise SystemExit('Run without -O')
d=P(__file__).resolve().parent.parent;src=d/'design'
def read(n):return list(csv.DictReader((d/'data'/n).open(encoding='utf-8')))
p=read('proofs.csv')
gs=[dict(id=g['goal'],s=g['statement'],p=[dict(id=q['action'],a=q['axiom_set'],d=q['tracked'].split() if q['tracked']!='-' else []) for q in p if q['goal']==g['goal']])for g in read('goals.csv')]
text=json.dumps(gs,separators=(',',':'),ensure_ascii=False).replace('<',r'\u003c')
scripts=(d/'data/scripts.json').read_text(encoding='utf-8').replace('<', r'\u003c')
s=(src/'template.html').read_text(encoding='utf-8').replace('@@CSS@@',(src/'extra.css').read_text(encoding='utf-8')).replace('@@INPUT@@',text).replace('@@SCRIPTS@@',scripts).replace('@@SCRIPT@@',(src/'figure.js').read_text(encoding='utf-8').replace('// EXPLORE', (src/'explore.js').read_text(encoding='utf-8')))
assert not any(word in s for word in ['@@','http:','https:','fetch(','localStorage','appgprj','/workspace','/mnt/','chatgpt','@import','url('])
import sys
if '--write' in sys.argv: (d/'AMF_Lean4_J4_S1.html').write_bytes(s.encode())
else: assert (d/'AMF_Lean4_J4_S1.html').read_bytes()==s.encode()
print('HTML',len(s.encode()))
