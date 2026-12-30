const scripts=JSON.parse($('scripts').textContent);
const labels=[...new Set(data.flatMap(g=>g.p.map(p=>p.a)))];
let page=0,which='n20',mode='first',profile=ax,blocked=new Set(['And.left']),custom=new Set();
const label=a=>a==='-'?'∅':a.split(' ').join(' · ');
const option=(v,l,on)=>'<option value="'+esc(v)+'"'+(on?' selected':'')+'>'+esc(l)+'</option>';
const four=['And.left','And.right','Classical.not_imp','Classical.not_not'];
let watched=new Set(four);
function pages(){
 $('nav').innerHTML=[t('The 71st proof','71本目の証明'),t('Explore 40 goals','全40題を調べる'),t('Vary the monitors','監視範囲を変える')].map((l,i)=>control('page',i,page===i,l)).join('');
 $('scope').textContent=t('Recorded Lean 4.33.1 results · computed offline · Lean runs separately','Lean 4.33.1 の保存記録を端末内で集計　／　Lean の再実行は別手順');
}
function evaluatePool(g,rule,tag,B,ids){
 const kept=rule==='joint'?frontier(g.p,true):rule==='bans'?frontier(g.p,false):rule==='all'?g.p:
 rule==='first'?g.p.filter((x,i,a)=>a.findIndex(y=>x.a===y.a)===i):g.p.filter(x=>ids.has(x.id));
 const rows=g.p.map(p=>{
  const hits=p.d.filter(n=>B.has(n)),match=tag==='*'||p.a===tag;
  return {p,hits,match,ok:match&&!hits.length,held:kept.includes(p)};
 });
 const before=rows.filter(r=>r.ok).map(r=>r.p.id),after=rows.filter(r=>r.ok&&r.held).map(r=>r.p.id);
 return {rows,before,after,lost:before.length>0&&!after.length,kept};
}
function example(k){
 which=k==='both'||k==='swap'?'n20':k;
 profile=which==='n34'||which==='n05'?'*':ax;
 mode=which==='n34'?'manual':k==='both'?'joint':k==='swap'?'bans':'first';
 blocked=new Set(which==='n34'?['And.comm','Nat.add_right_cancel_iff']:k==='swap'||which==='n05'?[]:['And.left']);
 custom=new Set(['simp','omega']);
}
function explore(){
 const g=data.find(x=>x.id===which),e=evaluatePool(g,mode,profile,blocked,custom);
 const U=[...new Set(g.p.flatMap(p=>p.d))].sort(),avail=U.filter(n=>!blocked.has(n));
 const schemes={all:t('All 85','85本すべて'),bans:t('51 · bans only','51本　禁止のみ'),first:t('70 · first per profile','70本　各組の先頭'),joint:t('71 · grouped minima','71本　組ごとの極小'),manual:t('Custom, this goal','この命題で個別に選ぶ')};
 $('reader').innerHTML=`<h1>${t('Which choices survive?','どの証明が使えるか。')}</h1>
 <p class="intro">${t('Choose the archive and the audit independently. Each row explains what the archive kept and what the audit allows. The reference is always the full pool for this goal.','保存方法と監査条件を別々に選ぶ。保存されたか、使えるかを候補ごとに確かめよう。比較の基準は、その命題で成功した全候補。')}</p>
 <section class="box"><div class="pad">
 <div class="seg presets">${[['n20',t('n20 · lost','n20 消失')],['both',t('n20 · kept','n20 維持')],['swap',t('51 · missing profile','51本で失う組')],['n25',t('n25 · replace','n25 選び直し')],['n34',t('n34 · two bans','n34 同時禁止')],['n05',t('n05 · no proof','n05 候補なし')]].map(([k,l])=>'<button data-example="'+k+'">'+l+'</button>').join('')}</div>
 <div class="grid">
 <label>${t('Goal','命題')}<select id="which">${data.map(x=>option(x.id,x.id+'  ·  '+x.p.length+t(' proofs',' 本'),x===g)).join('')}</select></label>
 <label>${t('Archive','保存方法')}<select id="mode">${Object.entries(schemes).map(([k,l])=>option(k,l,k===mode)).join('')}</select></label>
 <label>${t('Exact axiom set','公理集合の完全一致')}<select id="profile">${option('*',t('No restriction','指定なし'),profile==='*')+labels.map(k=>option(k,label(k),profile===k)).join('')}</select></label></div>
 <div class="math anywhere">${esc(g.s)}</div>
 <div class="banrow"><label>${t('Add a banned name','禁止する名前を追加')}<select id="add" ${!avail.length?'disabled':''}>${option('',t('Select a dependency','依存先を選ぶ'),true)+avail.map(n=>option(n,n,false)).join('')}</select></label>
 <button id="clear">${t('Clear bans','禁止を解除')}</button></div>
 <div class="seg chips">${[...blocked].map(n=>'<button data-remove="'+n+'">'+n+' ×</button>').join('')||'<small>'+t('No names forbidden','禁止なし')+'</small>'}</div>
 <div class="answer ${e.lost?'lost':!e.before.length?'neutral':'preserved'}" role="status"><b>${e.lost?t('Availability lost','可から不可に変化'):!g.p.length?t('No successful template','成功した手順なし'):e.before.length?t('Availability preserved','可を維持'):t('Already unavailable in the full pool','全候補でも該当なし')}</b><p class="anywhere">${t('Usable before and after storage','使える候補の変化')}　<code>${names(e.before)} → ${names(e.after)}</code></p></div>
 <p class="hint">${t('Click Keep or Omit to edit a local selection. Changing the goal clears the bans and the local selection.','「残す」「外す」で個別に変更できる。命題を変えると禁止と個別選択を初期化する。')}</p></div>
 ${e.rows.map(({p,ok,held,hits,match})=>`<div class="candidate"><div class="line"><strong><code>${p.id}</code></strong>
 <span class="${ok?'preserved':'muted'}">${ok?t('Eligible','条件に適合'):[!match?t('Axiom mismatch','公理不一致'):'',hits.length?t('Banned','禁止名に依存')+' '+hits.join(', '):''].filter(Boolean).join(' · ')}</span>
 <button data-toggle="${p.id}" aria-pressed="${held}">${held?t('Stored · omit','保存中・外す'):t('Omitted · keep','対象外・残す')}</button></div>
 <p class="hint anywhere">${t('Axioms','公理')}　<code>${label(p.a)}</code></p>
 <details><summary>${t('Lean script and monitored names','Lean の手順と監視名')} (${p.d.length})</summary><div><pre>${esc(scripts['candidate_'+g.id+'_'+p.id])}</pre>
 <p class="anywhere">${p.d.map(n=>'<code class="'+(hits.includes(n)?'lost':'')+'">'+n+'</code>').join(' · ')||'∅'}</p></div></details></div>`).join('')}
 </section><p class="hint">${t('Each count is a global ID count for the fixed archive. Ties use registration order. The custom selection changes this view only. No entries are saved.','本数は固定資料全体の登録ID数。同じ集合では登録順を使う。個別選択はこの画面限りで、元の資料には書き込まない。')}</p>`;
}
function projected(W){
 const filtered=data.map(g=>frontier(g.p.map(p=>({...p,d:p.d.filter(n=>!four.includes(n)||W.has(n))})),true));
 return {total:filtered.reduce((s,g)=>s+g.length,0),n20:filtered[data.findIndex(g=>g.id==='n20')].filter(p=>p.a===ax).map(p=>p.id)};
}
function monitors(){
 const q=projected(watched),left=four.filter(n=>n!=='And.right'&&watched.has(n)),right=watched.has('And.right');
 $('reader').innerHTML=`<h1>${t('When does 71 become 70?','71本が70本になる条件。')}</h1>
 <p class="intro">${t('Set the scope of future audits. A monitored name may be banned later. Removing it here rules out that future request. The axiom labels stay fixed.','将来、禁止できる名前の範囲を決める。チェックを外した名前は禁止の対象から外れる。各証明の公理集合は固定したまま。')}</p>
 <section class="box"><div class="pad"><h2>${t('Four distinguishing names at n20','n20 の2本を区別する4つの名前')}</h2>
 <p>${t('The other 312 names remain monitored. Change the switches and both counts will be recomputed from the 85 proofs.','残る312名は常に監視する。切替えのたびに85本の記録から最小数を計算し直す。')}</p>
 <div class="seg chips">${four.map((n,i)=>control('watch',i,watched.has(n),(watched.has(n)?'✓ ':'＋ ')+n)).join('')}</div>
 <div class="flow"><span><span class="caption">${t('Names in scope','監視名')}</span><b>${312+watched.size}</b></span>${crystal}<span><span class="caption">${t('Minimum IDs','最小保存本数')}</span><b>${q.total}</b></span></div>
 <div class="answer preserved" role="status"><b>n20 · ${t('one minimum selection for the three-axiom class','3公理の組での最小選択例')}　<code>${names(q.n20)}</code></b><p>${left.length&&right?t('Each proof has an exclusive name. A ban can force either proof.','両方に固有の監視名がある。片方ずつ禁止すると、もう一方が必要になる。'):left.length?t('The monitored set of T is smaller. T covers G.','T の監視集合は G の真部分集合。T だけで足りる。'):right?t('The monitored set of G is smaller. G covers T.','G の監視集合は T の真部分集合。G だけで足りる。'):t('Both sets now coincide. Either ID suffices.','二つの監視集合が一致した。どちらか1本で足りる。')}</p></div>
 <p>${t('Across all 70 classes only this pair starts with two incomparable minimal sets. Projecting onto fewer names preserves every inclusion that already held.','70組のうち、初めから包含関係のない極小集合が二つあるのはこの組だけ。監視名を減らしても、もともと成立した包含関係は保たれる。')}</p></div></section>
 <div class="chp">${t('J4 · EXHAUSTIVE CHECK','J4　全列挙による照合')}</div>
 <p>${t('Starting with the three axioms alone, there are 48,828 ways to add two of the other 313 names. Exactly three pairs require 71 IDs. Each combines And.right with a name unique to G. Reproduce the enumeration with','3公理だけの状態にほかの313名から2名を足す方法は48,828通り。71本が必要なのは And.right と G 固有の1名を組にした3通りだけ。全列挙の再現には次を使う。')} <code>python3 sensitivity.py .</code></p>`;
}
function restore(id){
 render();
 const k=$(id);
 if(k&&k.focus)k.focus({preventScroll:true});
}
document.addEventListener('change',ev=>{
 const e=ev.target;
 if(e.id==='which'){which=e.value;blocked.clear();profile='*';custom.clear();if(mode==='manual')mode='all'}
 else if(e.id==='profile')profile=e.value;
 else if(e.id==='mode'){if(e.value==='manual')custom=new Set(data.find(g=>g.id===which).p.map(p=>p.id));mode=e.value}
 else if(e.id==='add'&&e.value)blocked.add(e.value);
 else return;
 restore(e.id);
});
document.addEventListener('click',ev=>{
 const b=ev.target.closest('button');if(!b)return;
 const d=b.dataset;
 if(d.page!==undefined){page=Number(d.page);}
 else if(d.example)example(d.example);
 else if(d.remove)blocked.delete(d.remove);
 else if(b.id==='clear')blocked.clear();
 else if(d.toggle){
   const g=data.find(x=>x.id===which);
   custom=new Set(evaluatePool(g,mode,profile,blocked,custom).kept.map(p=>p.id));
   if(custom.has(d.toggle))custom.delete(d.toggle);else custom.add(d.toggle);mode='manual';
 } else if(d.watch!==undefined){
   const n=four[Number(d.watch)];if(watched.has(n))watched.delete(n);else watched.add(n);
 } else return;
 const top=b.getBoundingClientRect().top;
 render();
 const k=Object.keys(d)[0],next=k?document.querySelector('button[data-'+k+'="'+d[k]+'"]'):$('clear');
 if(next){next.focus({preventScroll:true});if(!d.page)window.scrollBy(0,next.getBoundingClientRect().top-top)}
});
