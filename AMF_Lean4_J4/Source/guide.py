"""Reconstruct the bilingual index and all v2 seed choices. Use --out NEW_DIRECTORY to render the PDF."""
import csv, io, argparse, math, shutil, os
from pathlib import Path

root=Path(__file__).resolve().parents[1]
if not __debug__: raise SystemExit('Keep assertions enabled.')
def read(path):
    with (root/path).open(encoding='utf-8-sig',newline='') as f:
        return list(csv.DictReader(f))

data=read('S6/data/by_goal.csv')
summaries={(r['goal'],r['policy']):r for r in data}
seeds=read('S1/data/proofs.csv')
def support(s):
    return set(s.split())-{'-'}
records=[]
procedures=['registered','extend','plain','crea','v2']
for n in range(1,41):
    g=f'n{n:02d}'
    xs=[x for x in seeds if x['goal']==g]
    representatives=sorted(x['action'] for x in xs if all(support(x['axiom_set'])<=support(y['axiom_set']) for y in xs))
    s=summaries[g,'v2']
    assert bool(xs)==bool(representatives) and len(representatives)<=2
    assert int(s['optimal_subpools'])==max(1,len(representatives))
    assert (f'candidate_{g}_'+representatives[0] if xs else '')==s['first_optimum']
    m=[int(summaries[g,k]['minimum']) for k in procedures]
    assert m[-1]==int(bool(xs))
    records.append([g,len(xs),int(s['tags']),*m,*((representatives+['',''])[:2])])
assert [sum(r[i] for r in records) for i in range(1,8)]==[85,70,71,51,42,39,38]
assert len([r for r in records if r[-1]])==9
stream=io.StringIO(newline='')
writer=csv.writer(stream)
writer.writerow('goal registered_IDs profiles min_registered min_extension min_control min_v1 min_v2 v2_first v2_alternative'.split())
writer.writerows(records)
b=stream.getvalue().encode()
arg=argparse.ArgumentParser(description=__doc__)
arg.add_argument('--out',type=Path)
opt=arg.parse_args()
if not opt.out:
    assert b==(root/'Index.csv').read_bytes()
    print('PASS index, 38 local choices and nine two-way ties.')
    raise SystemExit
dest=opt.out
dest.mkdir(parents=True,exist_ok=False)
(dest/'Index.csv').write_bytes(b)
from playwright.sync_api import sync_playwright
styles="""
@page{size:A4;margin:0}*{box-sizing:border-box}
body{margin:0;font:10.5pt/1.55 "Noto Sans CJK JP",sans-serif;color:#173549}
section{position:relative;break-after:page;width:210mm;height:296.9mm;padding:14mm 16.5mm}
section:last-child{break-after:auto}header,footer{display:flex;justify-content:space-between;font-weight:600;color:#00675d;font-size:9pt;letter-spacing:.04em}
header{border-bottom:1.5px solid #00675d;padding-bottom:3mm}
footer{position:absolute;bottom:12mm;left:16.5mm;right:16.5mm;border-top:1px solid #adc7c3;padding-top:3mm}
h1{font:700 21pt/1.3 "Noto Serif CJK JP",serif;margin:5mm 0 1.5mm}
h2{font-size:12.8pt;margin:4.8mm 0 1.7mm;border-left:3px solid #00675d;padding-left:3mm}
p{margin:2.3mm 0}.lead{font-weight:600;color:#00675d;font-size:11pt;margin-bottom:4mm}
table{width:100%;border-collapse:collapse;font-size:9.55pt;line-height:1.3;margin:2.7mm 0}
td,th{border-bottom:1px solid #cbdcda;padding:1.03mm 1.6mm;text-align:center}
th{background:#15384b;color:white}tr:nth-child(odd){background:#f2f7f7}
tr.hi{background:#cbebe3;color:#005149;font-weight:bold}
tr.none{color:#687882;background:#fafafa}
td:nth-last-child(-2),td:last-child{text-align:left;font-family:"DejaVu Sans Mono",monospace;font-size:9pt}
.basic td{padding:2.1mm 1.6mm;text-align:left;font:10pt/1.4 "Noto Sans CJK JP",sans-serif}.basic td:first-child{text-align:center;color:#00675d;font-weight:700}
.basic th:nth-child(n+2){text-align:left}
small{font-weight:400;font-size:8.2pt}.sm{font-size:9.7pt;line-height:1.52}
aside{background:#e7f4ef;border-left:3px solid #00675d;padding:2.5mm 3.6mm;font-size:10pt;margin:3mm 0}
code{font:9.4pt "DejaVu Sans Mono",monospace;color:#005449}
.alt{font-weight:bold;color:#00675d}
"""
pages=[]
def page(title,subtitle,body):
    pages.append(f'<section><header><span>IHATOV RESEARCH LAB</span><span>AMF for Lean 4　 /　 J4　 /　 SUPPLEMENT</span></header><article><h1>{title}</h1><p class="lead">{subtitle}</p>{body}</article><footer><span>dinastand research team　 /　 2026.12.29</span><span>0{len(pages)+1}　 /　 03</span></footer></section>')
page('Which 38 proofs can we keep?','電子付録　／　生成元として残せる38本を調べる',"""
<p>Pages 2 and 3 list every optimal selection for copier v2 in compact form. Take one ID at each solved goal, switching freely between the two entries where a substitute appears. Nine independent choices give 2⁹ = 512 selections. Each preserves all earlier positive requests under the L6 monitor. Newly generated declarations are outside the count.</p>
<p>次の2頁で38本の内訳を確認できる。各題の「代表」を1本ずつ残し、「代替」のある9題はどちらを選んでもよい。全512案で以前の「可」を満たせる。新しく作る補助宣言の数は含めない。</p>
<h2>Where to look　／　各資料の役割</h2>
<table class="basic"><tr><th>ID</th><th>Records and checks</th><th>点検できること</th></tr>
<tr><td>S1</td><td>240 attempts and 85 proofs</td><td>登録済みの証明と禁止条件</td></tr>
<tr><td>S2</td><td>Transfer, repair and proposals</td><td>実際の改訂とAI提案の再集計</td></tr>
<tr><td>S3</td><td>Offline application with saved records</td><td>保存案を変えた場合の可否</td></tr>
<tr><td>S4</td><td>Proposition 2 and 50 extensions</td><td>公理参照を補うと何が変わるか</td></tr>
<tr><td>S5</td><td>Copy records, control and v1 certificate</td><td>3方式の記録と39本の証明</td></tr>
<tr><td>S6</td><td>Proposition 3, v2 replay and certificate</td><td>一般補題4本と38本の証明</td></tr></table>
<h2>Try one request　／　禁止名を一つ選ぶ</h2>
<p>In the S3 app choose <b>複製比較</b>. At n23, keep only <code>omega</code>, require three axioms and ban <code>Nat.add_pos_right</code>. The copy passes in v2. Switch to v1, deselect <code>grind</code> and check again. With two axioms, even the full v1 selection fails this ban.</p>
<p>同じ禁止名で3公理を指定すると、v1では <code>grind</code> が必要で、v2では <code>omega</code> だけで足りる。2公理の指定では、v2で初めてこの禁止を満たせる。詳しくは英語版11〜13頁、日本語版10〜12頁を参照。</p>
<aside><b>Recheck　／　再検査</b><br><code>python3 review.py --lean --js --jobs 3</code><br>Run in the extracted folder with Python 3.10+, Node 18+ and Lean 4.33.1. The browser uses saved results.　ブラウザは記録を照合する。再実行の準備は README.md を参照。</aside>
""")
for i in range(2):
    lines=''
    for row in records[i*20:i*20+20]:
        cls='hi' if row[0]=='n23' else ('none' if not row[1] else '')
        lines+=f'<tr class="{cls}">'+''.join('<td>'+str(x)+'</td>' for x in row[:8])+'<td>'+(row[8] or '—')+'</td><td class="alt">'+(row[9] or '—')+'</td></tr>'
    page(('n01 – n20' if not i else 'n21 – n40')+'　／　Optimal seed choices','目標ごとの最小保存本数と、複製 v2 で残す登録ID',"""
<p class="sm">The five middle columns give minimum retained IDs. The last two columns list the v2 action names. Read <code>n23</code> and <code>omega</code> as <code>candidate_n23_omega</code>. A dash means no entry.</p>
<table><tr><th>Goal<br><small>目標</small></th><th>Pool<br><small>元ID</small></th><th>Sets<br><small>組数</small></th><th>Reg.<br><small>登録</small></th><th>Ext.<br><small>補完</small></th><th>Ctrl.<br><small>対照</small></th><th>v1<br><small>複製</small></th><th>v2<br><small>複製</small></th><th>First<br><small>代表</small></th><th>Alt.<br><small>代替</small></th></tr>"""+lines+"""</table>
<p class="sm">Pool counts registered proofs. The Sets column counts observed axiom profiles. Reg. uses registered proofs only. Ext. adds axiom references. Ctrl., v1 and v2 each add one copying procedure to Ext. Empty goals n05 and n24 have no previous positive request.</p>
<p class="sm">「元ID」は登録済み証明数、「組数」は観測した公理集合の種類数。登録、補完、対照、v1、v2の順に最小本数を示す。n05とn24では元の6試行で成功例がなく、保存すべき旧「可」がない。</p>
<aside><b>All 40 goals　／　全40題の合計</b><br>85 IDs　 ·　 70 profiles paired with goals　 ·　 71 / 51 / 42 / 39 / 38<br><code>Index.csv   S1/data/proofs.csv   S6/data/by_goal.csv</code></aside>""")
doc='<!doctype html><meta charset="utf-8"><title>AMF for Lean 4 J4 | Supplement | 38 proofs</title><style>'+styles+'</style>'+''.join(pages)
with sync_playwright() as pw:
    browser=pw.chromium.launch(executable_path=os.environ.get('CHROMIUM') or shutil.which('chromium'),args=['--no-sandbox','--disable-gpu'])
    p=browser.new_page()
    p.emulate_media(media='print')
    p.set_content(doc)
    p.evaluate("document.fonts.ready")
    gaps=p.evaluate("[...document.querySelectorAll('article')].map(e=>e.nextElementSibling.getBoundingClientRect().top-e.getBoundingClientRect().bottom)")
    print(gaps)
    assert min(gaps)>12
    p.pdf(path=str(dest/'AMF_Lean4_J4_Appendix.pdf'),print_background=True,prefer_css_page_size=True,tagged=True,outline=True)
    browser.close()
