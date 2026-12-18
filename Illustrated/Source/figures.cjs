// Page routing edit by GPT-6 (variant unverified) · 2026-12-18 · Earlier source authorship and date unverified
// Render static versions of the same six figures for GitHub Markdown.
const { chromium } = require('playwright');
const path = require('node:path');
const { pathToFileURL } = require('node:url');
(async () => {
  const browser = await chromium.launch({headless:true, executablePath:process.env.CHROME || undefined});
  try {
    const page = await browser.newPage({viewport:{width:1440,height:1050},deviceScaleFactor:2,offline:true,reducedMotion:'reduce'});
    const errors=[];
    page.on('pageerror',e=>errors.push(String(e)));
    await page.goto(pathToFileURL(path.resolve(__dirname,'../../docs/route.html')).href);
    await page.evaluate(()=>document.fonts.ready);
    await page.addStyleTag({content:'.controls,.iv-choice,#read-progress,.zoom{display:none!important} .plate{background:white} .iv-print{display:block;text-align:center}'});
    await page.locator('figure.plate .controls').evaluateAll(controls => {
      for (const control of controls) {
        const note = document.createElement('p');
        note.style.cssText='text-align:center;font-variant-numeric:tabular-nums';
        note.textContent = {
          'fig-boxes':'Order 6, comparing divisors 6 and 2',
          'fig-mirror':'Order 6',
          'fig-torsion':'Prime 5, unit 1'
        }[control.closest('figure').id] || '';
        control.replaceWith(note);
      }
    });
    const figures=await page.locator('figure.plate').all();
    if(figures.length!==6) throw Error('Expected six figures');
    for(const f of figures) {
      const name=(await f.getAttribute('id')).replace(/^fig-/,'');
      await f.screenshot({path:path.resolve(__dirname,'../figures/'+name+'.png'),animations:'disabled'});
    }
    if(errors.length) throw Error(errors.join('\n'));
  } finally { await browser.close(); }
})().catch(e=>{ console.error(e); process.exitCode=1; });
