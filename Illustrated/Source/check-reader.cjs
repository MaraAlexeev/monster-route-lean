// Page routing edit by GPT-6 (variant unverified) · 2026-12-18 · Earlier source authorship and date unverified
// Local, offline smoke test. Use a disposable headless browser with no personal profile.
const {chromium}=require('playwright'),path=require('path'),fs=require('fs'),assert=require('assert');
const {pathToFileURL}=require('url');
(async()=>{
 const file='../../docs/route.html';
 const dest=fs.mkdtempSync(path.join(require('os').tmpdir(),'monster-reader-')); console.log(dest);
 const browser=await chromium.launch({executablePath:process.env.CHROME||undefined,headless:true,args:['--disable-background-networking','--disable-sync','--no-first-run']});
 try{
 for(const [name,width,height] of [['phone',390,844],['desk',1440,980]]){
 const p=await browser.newPage({viewport:{width,height},offline:true,reducedMotion:'reduce'});
 const errors=[];p.on('pageerror',e=>errors.push(String(e)));
 await p.route(/^https?:/,route=>route.abort());
 await p.goto(pathToFileURL(path.join(__dirname,file)).href);
 await p.evaluate(()=>document.fonts.ready);
 const has=async s=>await p.locator(s).count();
 const report=await p.evaluate(()=>({width:document.documentElement.scrollWidth,screen:innerWidth,math:document.querySelectorAll('math').length,overflow:[...document.querySelectorAll('p,h2,h3,li,figure')].filter(e=>e.scrollWidth>e.clientWidth+2).slice(0,10).map(e=>e.textContent.trim().slice(0,50)),roots:document.querySelector('.root-art img').naturalWidth}));
 console.log(name,report);assert(report.roots>0);
 const intro=p.locator('#paper > p').first();
 const introBox=await intro.boundingBox();
 assert(introBox && introBox.x>=0 && introBox.x+introBox.width<=width && introBox.height<height);
 const end=await p.locator('#paper > p').nth(2).boundingBox();
 assert(end && end.x>=0 && end.x+end.width<=width);
 const introHeight=Math.ceil(end.y+end.height-introBox.y)+3;
 assert(introHeight<=height);
 await p.evaluate(y=>window.scrollTo({top:Math.floor(y),behavior:'instant'}),introBox.y);
 await p.screenshot({path:path.join(dest,name+'-opening.png'),clip:{x:0,y:0,width,height:introHeight}});
 await p.evaluate(()=>window.scrollTo({top:0,behavior:'instant'}));
 if(report.width>width+1)console.log(await p.evaluate(()=>[...document.querySelectorAll('body *')].filter(e=>e.getBoundingClientRect().right>innerWidth+1&&!e.closest('.scroll,.plot-scroll,.math.display,math')).slice(0,20).map(e=>[e.tagName,e.className?.toString(),Math.round(e.getBoundingClientRect().right),e.textContent.trim().slice(0,50)])));
 await p.screenshot({path:path.join(dest,name+'.png')});
 await p.evaluate(()=>document.querySelector('#alternatives').scrollIntoView({block:'start'}));
 await p.screenshot({path:path.join(dest,name+'-alternatives.png')});
 await p.locator('#statements').scrollIntoViewIfNeeded();
 await p.evaluate(()=>document.querySelector('#statements').scrollIntoView({block:'start'}));
 await p.screenshot({path:path.join(dest,name+'-math.png')});
 const math=await p.evaluate(()=>({unrendered:document.querySelectorAll('span.math:not(:has(math))').length,wide:[...document.querySelectorAll('math[display="inline"]')].filter(e=>e.scrollWidth>e.clientWidth+3).map(e=>e.querySelector("annotation")?.textContent),unresolved:[...document.querySelectorAll('a[href^="#"]')].filter(a=>!document.getElementById(a.hash.slice(1))).map(a=>a.hash)}));
 console.log('Math and anchors',math);assert.deepStrictEqual(math.unresolved,[]);
 assert.deepStrictEqual(math.wide,[]);assert.deepStrictEqual(report.overflow,[]);assert.equal(report.width,width);assert.equal(math.unrendered,0);
 const ring=p.locator('#circle-turns');
 await ring.screenshot({path:path.join(dest,name+'-circle.png')});
 const checkTurn=async(a,match)=>{
   assert.equal(await p.textContent('#turn-degrees'),a+'°');
   assert.equal(await p.textContent('#turn-match'),match?'Exact match':'No match');
 };
 await checkTurn(15,false);
 await p.click('#turn-plain'); await checkTurn(15,true);
 assert(!(await p.locator('#turn-dots').isVisible()));
 await p.click('#turn-marked'); await checkTurn(15,false);
 for(const a of [90,180,270,0]){await p.click('#turn-quarter');await checkTurn(a,true)}
 await p.locator('#turn-angle').focus();await p.keyboard.press('ArrowRight');await checkTurn(1,false);
 const box=await p.locator('#turn-dial').boundingBox();
 await p.mouse.click(box.x+box.width*.84,box.y+box.height/2);
 await checkTurn(90,true);
 await p.click('#turn-reset');await checkTurn(15,false);
 await p.locator('.monster-order').screenshot({path:path.join(dest,name+'-number.png')});
 assert.equal((await p.locator('.monster-order').textContent()).replace(/,/g,''),'808017424794512875886459904961710757005754368000000000');
 const menu=p.locator('#edges + .subnav');
 await menu.locator('summary').focus();await p.keyboard.press('Enter');
 const target=menu.locator('a[href="#grid"]');
 assert(await target.isVisible());await target.click();
 assert.equal(await p.evaluate(()=>location.hash),'#grid');
 await menu.locator('summary').click();
 await p.selectOption('#orbit','7');assert.equal(await has('#orbit-overlay circle'),30);await p.selectOption('#orbit','-1');
 await p.evaluate(()=>{document.querySelector('#read-progress').style.visibility='hidden'});
 for(const f of ['route','alcove','boxes','mirror','torsion','involutions']){
  if(!await has('#fig-'+f))continue;
  await p.locator('#fig-'+f).evaluate(el=>el.scrollIntoView({block:'start'}));
  await p.screenshot({path:path.join(dest,name+'-'+f+'.png')});
 }
 const iv=p.locator('#fig-involutions');
 if(await iv.count()){
  assert.deepEqual(await iv.locator('.iv-value span:visible').allTextContents(),['768','384','192','96','48','24']);
  assert.deepEqual(await iv.locator('.iv-bar').evaluateAll(b=>b.map(t=>t.children.length)),[32,16,8,4,2,1]);
  await iv.locator('input[value=plain]').check();
  assert.deepEqual(await iv.locator('.iv-value span:visible').allTextContents(),['744','360','168','72','24','0']);
  assert.equal(await iv.locator('.iv-extra:visible').count(),0);
  await iv.locator('input[value=shifted]').check();
 }
 // Check the arithmetic independently of the Python diagram generator.
 const totals=await p.evaluate(()=>{
   const el=id=>document.getElementById('pp-'+id),check=(v,m)=>{if(!v)throw Error(m)};
   const set=(id,v)=>{el(id).value=String(v);el(id).dispatchEvent(new Event('change'))};
   const all=(e,s)=>Array.from(e.querySelectorAll(s));
   const opts=id=>Array.from(el(id).options,o=>o.value);
   let boards=0,mirrors=0,heats=0;
   for(const c of opts('step')){
     set('step',c); const [n,d,e]=c.split('-').map(Number);
     const grids=all(el('boxes-view'),'svg');check(grids.length===2,'two neighbors');
     grids.forEach((g,j)=>{
       const f=j?e:d,cells=all(g,'[data-shared],[data-own]');check(cells.length===n,'size');
       const labels=new Set();
       for(const t of cells){
         const pos=t.dataset.shared||t.dataset.own;labels.add(pos);
         const [a,b]=pos.split(',').map(Number);
         check(a<n&&b<n&&a%f===0&&b%(n/f)===0,'support');
         check(!!t.dataset.shared===(a%d===0&&b%(n/e)===0),'kernel');
       }
       check(labels.size===n,'duplicate');
     });boards++;
   }
   for(const n of opts('n').map(Number)){
     set('n',n);const vals=all(el('mirror-view'),'[data-q]');check(vals.length===9,'charge window');
     for(const t of vals){
       const q=+t.dataset.q,[a,b]=t.dataset.label.slice(1,-1).split(',').map(Number);
       const S=Math.abs(q)%2;
       check((a+b-S)%n===0&&(q-S+2*b)%(2*n)===0,'wrong highest space');
       check(vals.find(v=>+v.dataset.q===-q).dataset.label==='('+b+', '+a+')','mirror');
     }mirrors++;
   }
   for(const p of opts('prime').map(Number)){
     set('prime',p);check(opts('unit').length===p-1,'units');
     for(let r=1;r<p;r++)for(const st of opts('stage')){
       set('unit',r);set('stage',st);
       const cells=all(el('torsion-view'),'[data-ak]');check(cells.length===(p-1)**2,'coefficient table');
       let total=0;
       for(const cell of cells){
         const [a,k]=cell.dataset.ak.split(',').map(Number);
         let d=0;
         for(let h=1;h<=k;h++)if(k%h===0&&(h*r*a-k)%p===0)d+=h;
         if(k===1)total+=d;
         const v=st==='result'?(k===1?'1':'0'):st==='bound'&&r*a%p===1?(k===1?'≤1':'0'):d?String(d):'·';
         check(cell.dataset.val===v&&cell.textContent===v,'weight or count');
       }
       check(total===1,'forced polar solution');heats++;
     }
   }
   set('step','6-6-2');set('n',6);set('prime',5);set('unit',1);set('stage','sum');
   return [boards,mirrors,heats];
 });
 assert.deepEqual(totals,[7,4,39]);console.log('Neighbors, mirrors and pole tables',totals);
  if(await has('#wall')){
  await p.selectOption('#wall','5');await p.click('#plus');assert((await p.textContent('#sum')).endsWith('36'));
  await p.click('#reset');assert((await p.textContent('#sum')).endsWith('30'));
 }
 if(name==='phone'&&await has('.zoom')){const z=p.locator('.zoom').first();await z.click();assert.equal(await has('.plot-scroll.large'),1);await z.click()}
 assert.deepStrictEqual(errors,[]);assert.equal(math.unrendered,0);assert(report.width<=width+1);await p.close();
 }
 // Approximate a 160 mm text block on paper. Exercise the real print hooks.
 const print=await browser.newPage({viewport:{width:605,height:920},offline:true,reducedMotion:'reduce'});
 await print.goto(pathToFileURL(path.join(__dirname,file)).href);
 await print.emulateMedia({media:'print'});
 await print.evaluate(()=>{window.dispatchEvent(new Event('beforeprint'));return document.fonts.ready});
 const clipped=await print.evaluate(()=>[...document.querySelectorAll('.math.display,.scroll,pre,figure,figure .plot-scroll')]
   .filter(e=>e.scrollWidth>e.clientWidth+2).map(e=>[e.tagName,e.scrollWidth,e.clientWidth,(e.querySelector('annotation')||e).textContent.trim().slice(0,100)]));
 console.log('Print width check',clipped);assert.deepStrictEqual(clipped,[]);
 await print.evaluate(()=>window.dispatchEvent(new Event('afterprint')));
 await print.close();
 const nojs=await browser.newPage({javaScriptEnabled:false,offline:true,viewport:{width:375,height:800}});
 await nojs.goto(pathToFileURL(path.join(__dirname,file)).href);
 assert(await nojs.locator('#turn-dots').isVisible());
 assert.equal(await nojs.locator('#turn-match').textContent(),'No match');
 assert.equal(await nojs.locator('figure.plate').count(),6);
 assert.equal(await nojs.locator('.pp-art svg:visible').count(),4);
 assert.equal(await nojs.locator('.controls.js:visible').count(),0);
 await nojs.close();
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
