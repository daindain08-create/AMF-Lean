let fs=require('fs'),assert=require('node:assert/strict'),vm=require('node:vm');
const html=fs.readFileSync(process.argv[2]||'AMF_Lean4_J4_S1.html','utf8');
const scripts=Array.from(html.matchAll(/<script[^>]*>([^]*?)<\/script>/g));
let raw=scripts[0][1],body=scripts[2][1];
const nodes={scripts:{textContent:scripts[1][1]},nav:{},scope:{},dataset:{textContent:raw},foot:{},language:{},reader:{}};
let frame={document:{documentElement:{},getElementById:k=>nodes[k],addEventListener:()=>{}},assert,console};
vm.runInNewContext(body+`
assert.equal(sum(1),85);
assert.equal(sum(2),51);
assert.equal(sum(3),70);
assert.equal(sum(4),71);
assert.equal(sum(5),19);
assert.equal(stats.filter(v=>v[5]>0).length,14);
assert.equal(stats.filter(r=>r[4]>r[3]).map(r=>r[0]).join(' '),'n20');
for(ja of [true,false])for(goal of ['n20','n25'])for(keep of ['G','T','GT'])for(ban of [0,1,2,3]){
 let result=compare(goal,keep,ban);
 let expected=(goal==='n20'?['GT','T','G','']:['GT','T','T','T'])[ban];
 let kept=expected.split('').filter(c=>keep.includes(c)).join('');
 assert.equal(result.full.join(''),expected);assert.equal(result.retained.join(''),kept);assert.equal(result.loss,!!expected&&!kept);
 render();
 assert(!$('reader').innerHTML.includes('undefined'));
 assert($('reader').innerHTML.includes(goal));
}
console.log('48 language-state combinations, aggregate and differences passed.');
`,frame);
Object.assign(nodes,{which:{},mode:{},profile:{},add:{}});
vm.runInNewContext(`
for (let i=0;i<16;i++){
 watched=new Set(four.filter((n,k)=>i&(1<<k)));
 const got=projected(watched);assert.equal(got.total,(i&2)&&(i&13)?71:70)
}
let conditions=0,variants=0;
for (const g of data){
 const un=[...new Set(g.p.flatMap(x=>x.d))];
 const tests=new Map([[(1<<g.p.length)-1,[]]]);
 for(const n of un)for(const [mask,list] of [...tests]){
   const v=g.p.reduce((bits,p,i)=>bits|(p.d.includes(n)?0:1<<i),0);
   if(!tests.has(mask&v))tests.set(mask&v,[...list,n]);
 }
 for (const ban of tests.values())for (const tag of ['*',...labels]){
   for (const k of ['joint','all','first','bans','manual']){
     const E=evaluatePool(g,k,tag,new Set(ban),new Set());
     const before=g.p.filter(p=>(tag==='*'||tag===p.a)&&ban.every(n=>!p.d.includes(n))).map(p=>p.id);
     assert.equal(before.join(),E.before.join());
     assert.equal(E.lost,!!E.before.length&&!E.after.length)
     if(k==='joint'||k==='all'||(k==='bans'&&tag==='*')||(k==='first'&&!ban.length))assert(!E.lost);
     if(k==='manual')assert(!E.after.length);
     conditions++;
   }
 }
 for(ja of [true,false])for (mode of ['joint','all','first','bans','manual']){
   which=g.id;profile='*';blocked.clear();page=1;render();
   assert(!$('reader').innerHTML.includes('undefined'));variants++
 }
}
for (const [whichExample,missing] of [['n20',true],['n25',true],['n34',true],['n05',false],['both',false],['swap',true]]){
 example(whichExample);const g=data.find(x=>x.id===which);
 assert.equal(evaluatePool(g,mode,profile,blocked,custom).lost,missing);
}
console.log('PASS',conditions,'query and policy combinations,',variants,'bilingual explorer views, 16 monitor sets and 6 presets.')
`,frame);
