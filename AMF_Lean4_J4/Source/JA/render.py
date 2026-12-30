from pathlib import Path as P
import os,re,html,shutil
from playwright.sync_api import sync_playwright
import sys
base = P(__file__).resolve().parent
os.chdir(base)
sys.path.insert(0, str(base))
from refs import items
def source(i):
 x=items[i-1]
 t=lambda k:html.escape(x[k])
 other = ''
 if x['link']:
  label='もう一方の版' if x['type'].endswith('pair') else '原資料'
  other = f'　<a href="{t("link")}">{label}</a>'
 return f"""<div class="bib" id="r{i}"><div class="bl"><b>[{i}]</b> <a href="{t('url')}">{t('title')}</a></div><small>{t('author')}　{t('venue')}{other}</small><div>{t('note')}</div></div>"""
secs=[]
for s in (P('jp.in').read_text(encoding='utf-8')+P('jp2.in').read_text(encoding='utf-8')).strip().split('@@')[1:]:
 title,bod=s.split('\n',1)
 bod=re.sub(r'\[(\d+)([–,]\d+)?\]',lambda m:f'<a href="#r{m.group(1)}">{m.group(0)}</a>',bod)
 secs.append((title,bod))
for i,t in enumerate(['Leanの検査と採用条件','極小集合と証明の保守','依存比較とAIの提案','数学の原典と固定した改訂']):
 secs.append(('参考文献と一次資料　／　'+str(i+1)+' of 4','<h1>'+t+'</h1>'+''.join(source(n)for n in range(7*i+1,7*i+8))))
assert len(secs)==24
B=[]
for i,(title,bod)in enumerate(secs,1):
 B.append(f'<section id="p{i}"><header><b>IHATOV RESEARCH LAB</b><span>AMF for Lean 4　 /　 J4</span></header><div class="body"><div class="kicker">{title}</div>{bod}</div><footer><span>dinastand研究チーム　／　日本語版</span><span>2026.12.29　　{i:02} / {len(secs)}</span></footer></section>')

doc="""<!DOCTYPE html><html lang="ja"><head><meta charset="UTF-8"><meta name="viewport" content="width=device-width,initial-scale=1"><meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; base-uri 'none'"><title>Leanの証明を、どこまで残すべきか　AMF for Lean 4 J4</title><style>"""+P('ja.css').read_text(encoding='utf-8')+"""</style></head><body><nav><a href="#p1">要旨</a><a href="#p3">命題1</a><a href="#p7">命題2</a><a href="#p9">複製</a><a href="#p11">命題3</a><a href="#p15">改訂</a><a href="#p18">結論</a><a href="#p19">付録</a><a href="#p21">文献</a></nav><main>"""+''.join(B)+'</main></body></html>'
f=P('AMF_Lean4_J4_JA.html');f.write_text(doc, encoding='utf-8')
with sync_playwright() as a:
 b=a.chromium.launch(executable_path=os.environ.get('CHROMIUM') or shutil.which('chromium'),args=['--no-sandbox','--disable-gpu'])
 t=b.new_page();err=[];t.on('pageerror',lambda e:err.append(str(e)))
 t.goto(f.resolve().as_uri());t.evaluate('document.fonts.ready')
 t.emulate_media(media='print');t.set_viewport_size({'width':794,'height':1123})
 gaps=t.evaluate("[...document.querySelectorAll('.body')].map(p=>Math.round(p.nextElementSibling.getBoundingClientRect().top-p.getBoundingClientRect().bottom))")
 print('Bottom gaps (px)',gaps,flush=True)
 if err or min(gaps) < 15:
  raise SystemExit(f'Check layout or errors before printing: {err}')
 t.pdf(path=str(f.with_suffix('.pdf')),print_background=True,prefer_css_page_size=True,tagged=True,outline=True)
 b.close()
