(()=>{
const $=s=>document.querySelector(s), all=s=>Array.from(document.querySelectorAll(s));
const ns='http://www.w3.org/2000/svg', minus=x=>String(x).replace('-','−');
function reveal(){if(location.hash==='#illustrations')$('#illustrations').open=true;if(location.hash==='#contents')$('#toc').open=true}
window.addEventListener('hashchange',reveal);reveal();
for(const a of all('.top a'))a.addEventListener('click',()=>{$(a.hash==='#contents'?'#toc':'#illustrations').open=true});
let openBefore=[];
window.addEventListener('beforeprint',()=>{openBefore=all('details:not([open])');openBefore.forEach(d=>d.open=true)});
window.addEventListener('afterprint',()=>openBefore.forEach(d=>d.open=false));
function attr(el,props){for(const [key,val] of Object.entries(props))el.setAttribute(key,val)}
function draw(name,props){const e=document.createElementNS(ns,name);attr(e,props);return e}
function orbit(){
 const layer=$('#orbit-overlay'), k=Number($('#orbit').value);
 layer.replaceChildren();
 $('#orbit-note').textContent=k<0?'All 240 roots · eight orbits of length 30':('Orbit '+(k+1)+' of 8 · one step rotates by 12°');
 if(k<0)return;
 const points=DATA.rings[k].slice().sort((a,b)=>Math.atan2(a[1]-240,a[0]-240)-Math.atan2(b[1]-240,b[0]-240));
 layer.append(draw('rect',{width:480,height:480,fill:'#fbfaf5',opacity:.82}));
 layer.append(draw('polygon',{points:points.map(p=>p.join(',')).join(' '),fill:'none',stroke:'#98411e','stroke-width':1.7}));
 for(const [x,y] of points) layer.append(draw('circle',{cx:x,cy:y,r:k<2?2.7:4.4,fill:'#a83d19',stroke:'#fff','stroke-width':.7}));
}
$('#orbit').addEventListener('change',orbit);
all('.plot-scroll').forEach(plot=>{
 const b=document.createElement('button');b.className='zoom';b.textContent='Enlarge diagram';b.setAttribute('aria-pressed','false');
 b.onclick=()=>{const large=plot.classList.toggle('large');b.setAttribute('aria-pressed',String(large));b.textContent=large?'Fit diagram to page':'Enlarge diagram';if(large)plot.scrollLeft=(plot.scrollWidth-plot.clientWidth)/2};
 plot.before(b);
});
if($('#wall')){
 const labels=DATA.marks.map(()=>1), nodes=all('[data-wall]');
 function update(){
  let i=+$('#wall').value;
  nodes.forEach((el,j)=>{el.classList.toggle('active',i===j);el.querySelector('.label').textContent='× '+labels[j]});
  $('#minus').disabled=labels[i]===1; $('#plus').disabled=labels[i]>=99;
  const v=DATA.marks.map((m,k)=>m*labels[k]);$('#sum').textContent=v.join(' + ')+' = '+v.reduce((a,b)=>a+b,0);
 }
 $('#wall').onchange=update;
 nodes.forEach((el,i)=>el.onclick=()=>{$('#wall').value=i;update()});
 for(let [s,n] of [['#minus',-1],['#plus',1]])$(s).onclick=()=>{labels[+$('#wall').value]+=n;update()};
 $('#reset').onclick=()=>{labels.fill(1);$('#wall').value=0;update()};update();
}
if($('#pp-boxes-view')){
 const value=k=>$('#pp-'+k).value;
 function show(key,state){
   const template=$('template[data-plate="'+key+'"][data-view="'+state+'"]');
   $('#pp-'+key+'-view').replaceChildren(template.content.cloneNode(true));
 }
 $('#pp-step').onchange=()=>show('boxes',value('step'));
 $('#pp-n').onchange=()=>show('mirror',value('n'));
 const heat=()=>show('torsion',[value('prime'),value('unit'),value('stage')].join('-'));
 $('#pp-prime').onchange=()=>{
   const p=+value('prime'),r=Math.min(+value('unit'),p-1);
   $('#pp-unit').replaceChildren(...Array.from({length:p-1},(_,i)=>new Option(String(i+1),String(i+1))));
   $('#pp-unit').value=r;heat();
 };
 $('#pp-unit').onchange=$('#pp-stage').onchange=heat;
 $('#pp-step').onchange();$('#pp-n').onchange();$('#pp-prime').onchange();
}
const bar=$('#read-progress');function progress(){bar.style.width=100*window.scrollY/Math.max(1,document.documentElement.scrollHeight-innerHeight)+'%'}
window.addEventListener('scroll',progress,{passive:true});progress();
document.documentElement.classList.add('enhanced');
})();

(()=>{
 const by=id=>document.getElementById('turn-'+id);
 const dial=by('dial'), range=by('angle');
 let marked=true;
 function turn(deg){
   const a=(Math.round(deg)%360+360)%360, match=!marked||a%90===0;
   range.value=a;range.setAttribute('aria-valuetext',a+' degrees');
   by('moving').setAttribute('transform','rotate('+a+' 150 150)');
   by('plain').setAttribute('aria-pressed',String(!marked));
   by('marked').setAttribute('aria-pressed',String(marked));
   for(const key of ['targets','dots'])by(key).style.display=marked?'':'none';
   by('degrees').textContent=a+'°';
   by('match').textContent=match?'Exact match':'No match';
   by('match').setAttribute('fill',match?'#0b6066':'#943b1e');
   by('explain').textContent='At '+a+'° '+(marked?
      (match?'each dot falls on a starting position. ':'the dots miss their original positions. ')+'Only 0°, 90°, 180° and 270° work.':
      'the circle fits its old outline. Every angle works, including angles between the marks on this dial.');
 }
 by('plain').onclick=()=>{marked=false;turn(range.value)};
 by('marked').onclick=()=>{marked=true;turn(range.value)};
 range.oninput=()=>turn(range.value);
 by('quarter').onclick=()=>turn(90*(1+Math.floor(+range.value/90)));
 by('reset').onclick=()=>{marked=true;turn(15)};
 function drag(e){
   const p=new DOMPoint(e.clientX,e.clientY).matrixTransform(dial.getScreenCTM().inverse());
   if(Math.hypot(p.x-150,p.y-150)>24)turn(Math.atan2(p.x-150,150-p.y)*180/Math.PI);
 }
 dial.onpointerdown=e=>{if(e.isPrimary&&e.button===0){dial.setPointerCapture(e.pointerId);drag(e)}};
 dial.onpointermove=e=>{if(dial.hasPointerCapture(e.pointerId))drag(e)};
 turn(15);
})();
