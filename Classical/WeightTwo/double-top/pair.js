(() => {
  const el = id => document.getElementById(id);
  const d2 = 196884, d3 = 21493760, d4 = 864299970, d5 = 20245856256;
  const counts = [d2,d3,d4+d2*(d2-1)/2,d5+d2*d3];
  const second = [0,d3,d5,4252023300096];
  const notes = [
    "At energy two the map vanishes. All 196,884 antisymmetric states are unpaired.",
    "The same number of states occurs on both sides. Applying the operator twice gives the identity.",
    "The antisymmetric space contains all weight-four states and every antisymmetric pair of weight-two states. Together they have exactly the dimension of weight five.",
    "Weight five and pairs from weights two and three together account for weight seven in the original theory."
  ];
  const bs = Array.from(document.querySelectorAll("[data-pair]"));
  function draw(n) {
    bs.forEach(b => b.setAttribute("aria-pressed",Number(b.dataset.pair)===n));
    el("in").textContent = counts[n-2].toLocaleString("en-US");
    el("out").textContent = second[n-2].toLocaleString("en-US");
    el("tag").textContent = "Original weight "+(2*n-3);
    el("arrow").textContent = n===2?"≠":"=";
    el("explain").textContent = notes[n-2];
    el("square").textContent = n+" − 2 = "+(n-2);
  }
  bs.forEach(b => b.addEventListener("click",()=>draw(Number(b.dataset.pair))));
  draw(2);
})();

(() => {
  const contents = document.getElementById('toc');
  const compact = matchMedia('(max-width:920px)');
  const size = () => {contents.open = !compact.matches};
  size();
  compact.addEventListener('change', size);
  const links = Array.from(contents.querySelectorAll('a[href^="#"]'));
  const chapters = links.map(a => document.getElementById(a.hash.slice(1)));
  links.forEach(link => link.addEventListener('click', () => {
    if (compact.matches) contents.open = false;
  }));
  function markChapter(){
    let i=0;
    chapters.forEach((c,j) => {if (c.getBoundingClientRect().top < 160) i=j});
    links.forEach((a,j) => j===i ? a.setAttribute('aria-current','location') : a.removeAttribute('aria-current'));
  }
  markChapter();
  addEventListener('scroll',markChapter,{passive:true});
})();
