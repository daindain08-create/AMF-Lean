/* Run the embedded decision logic in Node, without a network or a browser.
   The independent checks enumerate all local subpools and survivor masks. */
const fs=require('node:fs'),vm=require('node:vm'),assert=require('node:assert/strict');
const html=fs.readFileSync('AMF_Lean4_J4_Desk.html','utf8'),state={};
for(const id of ['policy','records','extensions','copies']){
 const code=html.split('<script id="'+id+'">')[1].split('</script>')[0];
 vm.runInNewContext(code,state,{timeout:5000});
}
const A=state.AMF,goals=state.J0.goals;
const eq=(a,b)=>a.length===b.length&&a.every(x=>b.includes(x));
let count=0,rows=0,totals=[0,0,0,0];
for (const g of goals){
 const P=g.proofs,L=P.length,full=(1<<L)-1,bits=f=>P.reduce((s,p,i)=>s|(f(p,i)?1<<i:0),0);
 const live=new Map([[full,[]]]);
 for(const n of g.watch)for(const [k,b] of [...live]){
   const m=k&bits(p=>!p.deps.includes(n));if(!live.has(m))live.set(m,[...b,n])
 }
 const profiles=[...new Map(P.map(p=>[p.axioms.join(' '),p.axioms])).values()];
 const masks=profiles.map(q=>bits(p=>eq(q,p.axioms)));
 const subpools=Array.from({length:full+1},(_,m)=>m).sort((x,y)=>x.toString(2).split('1').length-y.toString(2).split('1').length||x-y);
 const opt=Q=>subpools.find(k=>Q.every(m=>!m||(m&k)));
 const keeps=[full,opt([...live.keys()]),opt(masks),opt(masks.flatMap(m=>Array.from(live.keys(),x=>x&m)))];
 for(const [j,mode] of ['all','plain','one','class'].entries()){
   const real=A.registry(g).reduce((s,r,i)=>s|(r.kept[mode]?1<<i:0),0);
   assert.equal(real,keeps[j]);totals[j]+=P.filter((p,i)=>real&(1<<i)).length;
   for(const ax of [null,...profiles])for(const [mask,ban] of live){
     const want=mask&real&(ax===null?full:bits(p=>eq(p.axioms,ax)));
     const answer=A.judge(g,ax,ban,mode);
     assert.equal(answer.reduce((s,r,i)=>s|(r.ok?1<<i:0),0),want);
     assert.equal(A.proposal(answer,null),want?'hold':'hit');
     assert.equal(A.proposal(answer,'unknown'),'invalid');
     P.forEach((p,i)=>assert.equal(A.proposal(answer,p.id),want&(1<<i)?'hit':'forbidden'));
     count++;rows+=P.length+2;
   }
 }
}
assert.deepEqual(totals,[85,51,70,71]);
const sample=JSON.parse(fs.readFileSync('example.json','utf8'));
const g=A.validate(sample).goals[0];
for(const [i,want] of ['Witness.G,Witness.T','Witness.T','Witness.G',''].entries()){
 const ban=['And.left','And.right'].filter((x,k)=>i&(1<<k));
 assert.equal(A.judge(g,g.proofs[1].axioms,ban,'all').filter(r=>r.ok).map(r=>r.p.id).join(),want)
}
for(const edit of [x=>x.lean='3.0',x=>x.goals[0].watch.pop(),x=>x.goals[0].proofs[0].axioms.push('sorryAx'),x=>x.goals.push(x.goals[0]),x=>x.goals[0].proofs[1].id='Witness.T',x=>x.goals[0].proofs.splice(0),x=>x.goals[0].watch.push('propext'),x=>x.goals[0].statement='',x=>x.goals[0].proofs[1].deps.push('And.left')]){
 const x=structuredClone(sample);edit(x);assert.throws(()=>A.validate(x));
}
console.log('PASS. S3 decisions',count,'proposal results',rows,'retained',totals.join('/'),'four bridge cases and nine rejected inputs.');

// The displayed extensions are a separate archive. For each exact request
// enumerate masks over the UNION of the old and augmented candidates. Bans
// indistinguishable on old records alone may separate the augmented terms.
const measured=state.AMFMeasured;
const original=JSON.stringify(state.J0);
const addedByScope={plain:new Set(),all:new Set()};
const changed=new Set();
let lost=0,present=0,comparisons=0;
const ids=a=>Array.from(a,p=>p.id).sort();
const passes=(p,ban)=>!p.deps.some(x=>ban.includes(x));
const sameIDs=(a,b)=>assert.deepEqual(ids(a),ids(b));
for(const c of measured.classes){
  const G=goals.find(g=>g.id===c.goal), ax=c.ax;
  const fixed=G.proofs.filter(p=>eq(p.axioms,ax));
  const selected=new Set(A.registry(G).filter(r=>r.kept.plain).map(r=>r.p.id));
  const absent=!fixed.some(p=>selected.has(p.id));
  const usable=G.proofs.filter(p=>p.axioms.every(a=>ax.includes(a)));
  // Compute the expected support union from S1 alone. Neither the stored S4
  // supports nor the selected_seed flags feed into this side of the test.
  const pool=usable.map(p=>({
    id: eq(p.axioms,ax)?p.id:'aug_'+G.id+'_'+p.id+'_'+ax.length,
    base:p.id, deps:[...new Set([...p.deps,...ax])]
  }));
  const masks=new Map([[pool.map(p=>p.id).join(),[]]]);
  for(const name of G.watch)for(const ban of [...masks.values()]){
    const trial=[...ban,name];
    const key=pool.filter(p=>passes(p,trial)).map(p=>p.id).join();
    if(!masks.has(key))masks.set(key,trial);
  }
  const gains=new Set();
  for(const scope of ['plain','all']){
    const expected=pool.filter(p=>scope==='all'||selected.has(p.base));
    for(const ban of masks.values()){
      const {before,after}=A.pad(G,ax,ban,scope,measured.terms);
      const survivors=lst=>lst.filter(r=>r.ok).map(r=>r.row);
      sameIDs(before.map(r=>r.row),fixed);
      sameIDs(after.map(r=>r.row),expected);
      sameIDs(survivors(before),fixed.filter(p=>passes(p,ban)));
      sameIDs(survivors(after),expected.filter(p=>passes(p,ban)));
      for(const r of [...before,...after]){
        assert.ok(eq(r.row.axioms,ax));
        assert.ok(eq(r.hits,r.row.deps.filter(d=>ban.includes(d))));
        assert.equal(!!r.term,r.row.id.startsWith('aug_'));
        if(r.term)addedByScope[scope].add(r.term.id);
      }
      const oldYes=survivors(before).length>0, newYes=survivors(after).length>0;
      assert.ok(!oldYes||newYes);
      if(!oldYes&&newYes)gains.add(scope);
      comparisons++;
    }
    if(c.one){
      const pair=A.pad(G,ax,[c.one],scope,measured.terms);
      assert.ok(!pair.before.some(r=>r.ok)&&pair.after.some(r=>r.term&&r.ok));
    }
  }
  assert.equal(gains.size,c.one?2:0);
  if(c.one){changed.add(c.goal);if(absent)lost++;else present++;}
  else assert.ok(!absent);
}
assert.deepEqual([measured.classes.length,lost,present,changed.size,addedByScope.plain.size,addedByScope.all.size],[70,19,13,24,35,50]);
const target=goals.find(g=>g.id==='n20'), both=['And.left','And.right'];
for(const scope of ['plain','all']){
  const result=A.pad(target,g.proofs[1].axioms,both,scope,measured.terms);
  assert.deepEqual(ids(result.before.map(r=>r.row)),['grind','split']);
  assert.equal(result.before.filter(r=>r.ok).length,0);
  assert.deepEqual(ids(result.after.filter(r=>r.ok).map(r=>r.row)),['aug_n20_simp_3']);
  // The imported bridge example has the SAME goal ID and exact tag.
  assert.throws(()=>A.pad(g,g.proofs[1].axioms,both,scope,measured.terms));
  assert.throws(()=>A.pad(target,[],[],scope,measured.terms));
}
assert.equal(JSON.stringify(state.J0),original);
console.log('PASS. S3 comparisons',comparisons,'across 70 classes and two seed pools. Extensions 35/50, new YES 19+13 on 24 goals. n20 and imported-data isolation verified.');

// S5. Rebuild both sides from archived supports. Enumerate all retained seed
// subsets, including the empty one, and all distinct joint effects of bans.
// Neither the archived optimum nor the app's inclusion test drives the oracle.
{
 const C=state.AMFCopies, result=[], optimal={};
 const canon=xs=>Array.from(new Set(xs)).sort().join();
 let queries=0;
 for(const rule of ['registered','extend','plain','crea','v2']){
   let total=0,ways=1,changed=0;optimal[rule]={};
   for(const G of goals){
     const P=G.proofs, first=C.summary[rule][G.id];
     const choices=Array.from({length:1<<P.length},(_,m)=>({
       kept:Array.from(P).filter((p,j)=>m&(1<<j)).map(p=>p.id),
       missing:new Set(),reported:new Set(),gains:0
     }));
     for(const {ax:t} of measured.classes.filter(c=>c.goal===G.id)){
       const old=P.filter(p=>eq(t,p.axioms)), paths=[];
       for(const p of P){
         if(rule==='registered'&&!eq(p.axioms,t))continue;
         if(p.axioms.some(a=>!t.includes(a)))continue;
         paths.push({id:p.id,deps:[...p.deps,...t]});
       }
       for(const r of C.runs[rule]||[]){
         if(r.g===G.id&&eq(t,r.t)&&r.d!==null)paths.push({id:r.id,deps:r.d});
       }
       const all=[...old,...paths], key=b=>all.map(p=>+passes(p,b)).join('');
       const masks=new Map([[key([]),[]]]);
       for(const name of G.watch)for(const ban of [...masks.values()]){
         const next=[...ban,name],k=key(next);
         if(!masks.has(k))masks.set(k,next);
       }
       for(const h of choices){
         let gained=false;
         for(const ban of masks.values()){
           const oldIds=old.filter(p=>passes(p,ban)).map(p=>p.id);
           const newIds=paths.filter(p=>h.kept.includes(p.id)&&passes(p,ban)).map(p=>p.id);
           if(!newIds.length)for(const id of oldIds)h.missing.add(id);
           if(!oldIds.length&&newIds.length)gained=true;
           const r=A.recopy(G,t,ban,rule,h.kept);
           assert.equal(canon(r.prior),canon(oldIds));
           assert.equal(canon(r.after),canon(newIds));
           h.reported.add(canon(r.missing));
           queries++;
         }
         if(gained)h.gains++;
       }
     }
     if(P.length)for(const h of choices)assert.deepEqual([...h.reported],[canon(h.missing)]);
     const feasible=choices.filter(h=>!h.missing.size);
     const min=Math.min(...feasible.map(h=>h.kept.length));
     const best=feasible.filter(h=>h.kept.length===min);
     const selected=best.find(h=>eq(h.kept,first.ids));
     assert.ok(selected);
     assert.equal(selected.gains,first.extra);
     assert.ok(best.every(h=>h.gains===first.extra));
     optimal[rule][G.id]=best.map(h=>h.kept);
     assert.equal(best.length,first.ways);
     total+=min;ways*=best.length;changed+=selected.gains;
   }
   result.push([total,ways,changed]);
 }
 assert.deepEqual(result,[[71,256,0],[51,32,32],[42,512,62],[39,512,67],[38,512,67]]);
 const H=goals.find(p=>p.id==='n23'),tag=n=>H.proofs.find(p=>p.axioms.length===n).axioms;
 const ban=['Nat.add_pos_right'];
 const a=A.recopy(H,tag(3),ban,'crea',['omega']);
 assert.equal(canon(a.prior),'grind');assert.equal(a.after.length,0);
 assert.equal(canon(a.missing),'grind');
 const b=A.recopy(H,tag(2),[],'crea',['grind']);
 assert.equal(canon(b.prior),'omega');assert.equal(b.after.length,0);
 assert.equal(canon(b.missing),'omega');
 assert.equal(canon(A.recopy(H,tag(3),ban,'v2').after),'omega');
 const v2=A.recopy(H,tag(3),ban,'v2'), route=v2.bySeed.find(r=>r.id==='omega').paths[1];
 assert.deepEqual([route.n,route.fresh,route.ctors,route.recs,route.d.length],[598,600,1,1,3]);
 assert.equal(C.runs.v2.filter(x=>x.n!==x.fresh).length,23);
 assert.equal(C.runs.v2.filter(x=>eq(x.t,x.d)).length,135);
 assert.equal(canon(A.recopy(H,tag(2),ban,'crea').after),'');
 assert.equal(canon(A.recopy(H,tag(2),ban,'v2').after),'omega');
 // Joint ban effects, including all local optimal choices on either side.
 const gains={crea:new Set(),v2:new Set()},diff=new Set();
 let joint=0;
 for(const {goal,ax:t} of measured.classes){
   const G=goals.find(g=>g.id===goal);
   const all=G.proofs.filter(p=>p.axioms.every(a=>t.includes(a))).map(p=>({deps:[...p.deps,...t]}));
   for(const rule of ['crea','v2'])for(const x of C.runs[rule]){
     if(x.g===G.id&&eq(x.t,t)&&x.d!==null)all.push({deps:x.d});
   }
   const key=b=>all.map(r=>+passes(r,b)).join('');
   const masks=new Map([[key([]),[]]]);
   for(const n of G.watch)for(const b of [...masks.values()]){
     const next=[...b,n];if(!masks.has(key(next)))masks.set(key(next),next);
   }
   const id=goal+'/'+t.length;
   const truth=(rule,b)=>optimal[rule][goal].map(keep=>A.recopy(G,t,b,rule,keep).after.length>0);
   const flag=new Set();
   for(const b of masks.values()){
     const old=G.proofs.some(p=>eq(t,p.axioms)&&passes(p,b));
     const [left,right]=['crea','v2'].map(rule=>{
       const vals=truth(rule,b);
       if(!old&&vals.some(Boolean))gains[rule].add(id);
       return vals;
     });
     if(left.some(Boolean))assert.ok(right.every(Boolean));
     for(let i=0;i<left.length;i++)for(let j=0;j<right.length;j++){
       if(!left[i]&&right[j])flag.add(i+','+j);
       joint++;
     }
   }
   if(flag.size){
     assert.equal(flag.size,optimal.crea[goal].length*optimal.v2[goal].length);
     assert.ok(truth('crea',ban).every(v=>!v)&&truth('v2',ban).every(Boolean));
     diff.add(id);
   }
 }
 assert.equal(gains.crea.size,67);
 assert.deepEqual(gains.crea,gains.v2);
 assert.deepEqual([...diff].sort(),['n12/3','n14/2','n14/3','n23/2','n26/2','n26/3','n39/2','n39/3']);
 console.log('PASS. Additional v1/v2 optimum pairs and ban effects',joint,'with 8 distinct changes in 5 goals and the same 67 changed classes.');
 const n20=A.recopy(target,tag(3),['Eq.symm'],'crea');
 assert.ok(!n20.prior.length&&n20.after.length);
 assert.throws(()=>A.recopy(g,tag(3),[],'crea'));
 assert.throws(()=>A.recopy(H,tag(3),[],'crea',['unknown']));
 assert.throws(()=>A.recopy(H,tag(3),['unknown'],'crea'));
 assert.equal(JSON.stringify(state.J0),original);
 console.log('PASS. S3 copy comparisons',queries,'over all seed subsets and joint ban effects. Minimum seed counts 71/51/42/39/38, both n23 witnesses and import isolation verified.');
}
