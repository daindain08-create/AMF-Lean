'use strict';
const data=JSON.parse(document.getElementById('dataset').textContent);
const $=x=>document.getElementById(x);
let ja=false,goal='n20',keep='G',ban=1;
const t=(a,b)=>ja?b:a;
const ax='Classical.choice Quot.sound propext';
const bans=[[],['And.left'],['And.right'],['And.left','And.right']];
const names=xs=>xs.length?xs.join(', '):'∅';
const esc=s=>s.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;');
function frontier(group,exact){
 return group.filter((p,i)=>!group.some((q,j)=>
   (!exact||p.a===q.a)&&q.d.every(x=>p.d.includes(x))&&
   (q.d.length<p.d.length||q.d.length===p.d.length&&j<i)));
}
const stats=data.map(g=>{
 const simple=frontier(g.p,false),joint=frontier(g.p,true);
 const classes=p=>new Set(p.map(x=>x.a)).size;
 return [g.id,g.p.length,simple.length,classes(g.p),joint.length,classes(g.p)-classes(simple)];
});
const sum=i=>stats.reduce((v,r)=>v+r[i],0);
function compare(id,selected,banID){
 const g=data.find(x=>x.id===id);
 const pair=g.p.filter(x=>x.a===ax).map(x=>({...x,name:x.id==='grind'?'G':'T'}));
 const full=pair.filter(p=>!p.d.some(n=>bans[banID].includes(n))).map(p=>p.name);
 const retained=full.filter(k=>selected.includes(k));
 return {full,retained,loss:full.length>0&&!retained.length,pair};
}
const crystal='<svg viewBox="0 0 100 100" role="img" aria-label="AMF"><circle cx="50" cy="50" r="46" fill="#e9f1ff" stroke="#a4bcf1" stroke-dasharray="2 4"/><path d="M1 50h98" stroke="#1d5edb" stroke-width="2"/><g stroke="#fff" stroke-width=".6"><path fill="#1a40aa" d="M50 10 83 34 83 67 50 90 17 67 17 34Z"/><path fill="#78c9ff" d="M50 10 17 34 40 45Z"/><path fill="#5c99ff" d="M50 10 40 45 83 34Z"/><path fill="#1638b9" d="M40 45 83 34 57 64Z"/><path fill="#4379fc" d="M17 34 40 45 17 67Z"/><path fill="#3155ce" d="M17 67 40 45 57 64Z"/><path fill="#4876f5" d="M17 67 57 64 50 90Z"/><path fill="#2b62e4" d="M57 64 83 67 83 34Z"/><path fill="#c6efff" d="M50 10 40 45 60 40Z"/></g></svg>';
const control=(kind,key,on,text)=>'<button data-'+kind+'="'+key+'" aria-pressed="'+on+'">'+text+'</button>';
// EXPLORE
function render(){
 const flags=['raw','all'].filter(id=>$(id)?.open);
 document.documentElement.lang=ja?'ja':'en';
 $('language').textContent=t('日本語','English');
 $('foot').textContent=t('Offline · fixed data · review draft','オフライン版　／　固定データ　／　査読用草稿');
 pages();if(page===1)return explore();if(page===2)return monitors();
 const g=data.find(x=>x.id===goal),r=compare(goal,keep,ban),[G,T]=r.pair;
 const state=bans.map((b,i)=>compare(goal,keep,i));
 const fail=state.findIndex(o=>o.loss);
 const answer=o=>o.loss?t('Lost','消失'):o.full.length?t('Kept','維持'):t('None in pool','元からなし');
 const diff=(p,q)=>p.d.filter(v=>!q.d.includes(v));
 const bl=[t('None','禁止なし'),'And.left','And.right',t('Both','両方')];
 $('reader').innerHTML=`
 <h1>${t('Is the 71st proof necessary?','71本目の証明は、本当に必要か。')}</h1>
 <p class="intro">${t('Two proofs of the same statement use the same three axioms. Keep one before you know which dependency a future audit will forbid. Will a proof still be available whenever the original pair could satisfy the audit?','同じ命題を、同じ3公理で証明した2本がある。将来どの依存先が禁止されるか分からないうちに、1本を選んでみよう。証明が使えるかどうかの答えを、いつでも保てるだろうか。')}</p>
 <section class="box">
 <div class="top"><div class="seg">${control('goal','n20',goal==='n20',t('n20 · Main case','n20　主例'))}${control('goal','n25',goal==='n25',t('n25 · Contrast','n25　比較例'))}</div><div class="math">${esc(g.s)}</div></div>
 <div class="cols">
 <div class="left"><h2>${t('Which proofs will you keep?','どの証明を残す？')}</h2>
 <div class="choices">${['G','T','GT'].map((k,i)=>control('keep',k,keep===k,'<span class="badge">'+['G','T','G + T'][i]+'</span>'+(i===2?t('Both proofs','両方を残す'):'<code>'+['grind','constructor &lt;;&gt; grind'][i]+'</code>'))).join('')}</div>
 <p class="hint">${t('Exact axiom set required','必要な公理集合を厳密に指定')}<br><code>Classical.choice · Quot.sound · propext</code></p>
 <p class="hint">${t('A third proof, S, uses only propext. It fails this exact requirement.','もう1本の証明 S は propext だけを使うため、この完全一致条件から外れる。')}</p>
 </div>
 <div class="right"><div class="choiceLine"><h2>${t('Choose a ban','禁止条件を選ぶ')}</h2><small>${t('Select any row','行ごとに試せます')}</small></div>
 <table><thead><tr><th>${t('Ban','禁止名')}</th><th>${t('Original','元の候補')}</th><th>${t('Stored','保存後')}</th><th>${t('Availability','可否')}</th></tr></thead>
 <tbody>${state.map((o,i)=>'<tr data-ban="'+i+'" class="'+(ban===i?'active':'')+'"><td>'+control('ban',i,ban===i,bl[i])+'</td><td>'+names(o.full)+'</td><td>'+names(o.retained)+'</td><td class="'+(o.loss?'lost':'preserved')+'">'+answer(o)+'</td></tr>').join('')}</tbody></table>
 <div class="flow"><span><span class="caption">${t('Usable before','元の候補で使える')}</span><b>${names(r.full)}</b></span>${crystal}<span class="${r.loss?'lost':''}"><span class="caption">${t('Usable after','保存後に使える')}</span><b>${names(r.retained)}</b></span></div>
 </div></div>
 <div class="explain" aria-live="polite"><h3>${t('Selected ban','選んだ禁止条件')}　${bl[ban]}　<span class="${r.loss?'lost':'preserved'}">${answer(r)}</span></h3>
 <p>${!r.full.length?t('Neither candidate was usable in the original class. The empty answer is correct.','元の集合でも該当する証明はない。保存後に空になるのは正しい。'):r.loss?t('The only usable proof was discarded. The storage decision changed a yes into a no.','使えた唯一の候補を捨てたため、判定が「可能」から「不可能」に変わった。'):t('At least one usable proof remains. Preserving availability need not preserve all proof IDs.','使える証明が1本以上残った。可否を保つために、常に同じ証明名を残す必要はない。')}</p>
 <div class="answer ${fail>=0?'lost':'preserved'}"><b>${fail>=0?t('Counterexample','反例')+' · '+bl[fail]:t('Works for every monitored ban','どの監視名の禁止にも対応')}</b>
 <p>${goal==='n20'?t('Banning And.left forces T. Banning And.right forces G. Any single representative fails one of these requests.','And.left の禁止では T だけ、And.right の禁止では G だけが使える。片方だけを残せば、必ずどちらかの要求に答えられない。'):t('Every name used by T is also used by G. Keeping T alone is sufficient for all bans. Keeping G alone fails.','T の依存先はすべて G に含まれる。T だけを残せばどの禁止にも対応できる。G だけでは足りない。')}</p></div>
 <p class="hint anywhere"><b>${t('Only in G','G に固有')}</b>　<code>${names(diff(G,T))}</code>　 <b>${t('Only in T','T に固有')}</b>　<code>${names(diff(T,G))}</code></p>
 </div></section>
 <div class="chp">${t('TABLE 2 RECOMPUTED FROM 85 PROOFS','表2　85本の証明から再計算')}</div>
 <div class="kpis">${[t('Arbitrary bans only','禁止のみ'),t('Exact sets only','公理一致のみ'),t('Both requirements','両条件')].map((l,i)=>'<div><b>'+sum(i+2)+'</b><span>'+l+'</span></div>').join('')}</div>
 <p>${t('The 70 observed pairs of a goal and an axiom set each require a witness even with no bans. The highlighted class of n20 requires two. The other 69 classes each have a single adequate representative. This gives a lower and upper bound of 71.','禁止なしでも、観測された「命題と公理集合」の70組には各1本が必要になる。n20 の上記の組には2本が必要で、残る69組は各1本で足りる。したがって最小数は71本になる。')}</p>
 <details id="raw"><summary>${t('Inspect all monitored names for this goal','この命題で監視した名前をすべて見る')}</summary><div>${g.p.map(p=>'<h3>'+p.id+' · '+p.d.length+'</h3><p class="anywhere"><code>'+names(p.d)+'</code></p>').join('')}</div></details>
 <details id="all"><summary>${t('Show all 40 goals and the counting rule','40題の集計と計算規則を見る')}</summary><div>
 <p>${t('Within each goal, group by exact axiom set when required. Keep one copy of every inclusion-minimal monitored set in each group. Banning the complement of such a set forces an equal representative. Conversely, every eligible candidate has a minimal set below it that avoids the same ban.','目標ごとに、完全一致が必要なら公理集合で分け、各組で包含極小の依存集合を1つずつ代表させる。各極小集合の補集合を禁止すると、同じ依存集合を持つ候補が必要になる。逆に使える候補があれば、その部分集合となる極小集合の代表も同じ禁止を回避できる。')}</p>
 <p>${t('Bans-only pruning drops 19 observed profiles across 14 goals. Choosing the first proof per profile fails under some bans at n20 and n25. Only n20 requires an additional proof.','禁止だけに対応する保存では14題の19組を失う。各組の先頭を取ると n20 と n25 で判断が変わり得る。追加の1本が必要なのは n20 だけ。')}</p>
 <div class="list"><table><thead><tr>${(ja?['命題','全体','禁止','一致','両方','消失組']:['Goal','Pool','Bans','Exact','Both','Lost¹']).map(h=>'<th>'+h+'</th>').join('')}</tr></thead><tbody>${stats.map(v=>'<tr class="'+(['n20','n25'].includes(v[0])?'active':'')+'">'+v.map(a=>'<td>'+a+'</td>').join('')+'</tr>').join('')}</tbody></table></div><small>${t('¹ Profiles lost after bans-only pruning.','消失組は、禁止だけに対応する保存で失われる公理集合の数。')}</small></div></details>
 <p class="hint">${t('Fixed J4 study pool, Lean 4.33.1. This page compares recorded sets locally. No Lean runs in the browser. The result counts registered IDs. Storage volume and undiscovered proofs are outside its scope. The ZIP contains the CSVs, a Python enumeration and a separate Lean replay.','J4の候補と監視範囲に限定。記録した集合を端末内で比較する。ブラウザでLeanは実行しない。数えるのは登録IDであり、保存容量や未発見の証明は対象外。ZIPにはCSV、Pythonによる全列挙、Lean 4.33.1 による再検査を収録。')}</p>`;
 for(const id of flags)$(id).open=true;
}
document.addEventListener('click',ev=>{
 const b=ev.target.closest('button,[data-ban]');if(!b)return;
 if(b.id==='language')ja=!ja;
 else if(b.dataset.goal)goal=b.dataset.goal;
 else if(b.dataset.keep)keep=b.dataset.keep;
 else if(b.dataset.ban!==undefined)ban=Number(b.dataset.ban);
 else return;
 const from=b.getBoundingClientRect().top;render();
 if(b.id!=='language'){
  const k=Object.keys(b.dataset)[0],match=document.querySelector('button[data-'+k+'="'+b.dataset[k]+'"]');
  if(match){match.focus({preventScroll:true});if(b.tagName==='BUTTON')window.scrollBy(0,match.getBoundingClientRect().top-from)}
 }
});
render();
