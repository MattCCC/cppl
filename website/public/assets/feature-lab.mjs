// Progressive enhancement: all examples and explanations exist in static HTML.
// This module never executes user code or claims to run the CPPL verifier.
for (const lesson of document.querySelectorAll('[data-lesson]')) {
  const q = s => lesson.querySelector(s);
  const copy = q('[data-copy-lesson]');
  if (navigator.clipboard?.writeText) {
    copy.hidden = false;
    copy.addEventListener('click', async () => {
      try {
        await navigator.clipboard.writeText(q('[data-lesson-code] code').textContent);
        q('[data-copy-status]').textContent = 'Copied code.';
      } catch { q('[data-copy-status]').textContent = 'Copy failed. Select the code manually.'; }
    });
  }
  const steps = [...lesson.querySelectorAll('.proof-steps li')];
  const previous = q('[data-step-prev]'), next = q('[data-step-next]');
  const controls = q('.lesson-controls');
  let count = 1;
  function update() {
    steps.forEach((step,i)=>{ step.hidden = i >= count; });
    previous.disabled = count === 1;
    next.disabled = count === steps.length;
    q('[data-step-status]').textContent = `${count} / ${steps.length}`;
  }
  controls.hidden = false;
  previous.addEventListener('click',()=>{ if (count>1) count--; update(); });
  next.addEventListener('click',()=>{ if (count<steps.length) count++; update(); });
  update();
}

const panels=[...document.querySelectorAll('[data-lesson]')];
const picker=document.querySelector('#lesson-picker');
const all=document.querySelector('#all-lessons');
if(panels.length&&picker&&all){
  const byId=new Map(panels.map(p=>[p.id,p]));
  picker.disabled=false;all.hidden=false;
  let showAll=false;
  function select(id,scroll=false){
    const active=byId.get(id)||panels[0];
    picker.value=active.id;
    panels.forEach(p=>{p.hidden=!showAll&&p!==active;});
    all.textContent=showAll?'Show selected lesson':'Show all lessons';
    all.setAttribute('aria-pressed',String(showAll));
    if(scroll)active.scrollIntoView({block:'start'});
  }
  const hash=()=>location.hash.slice(1);
  picker.addEventListener('change',()=>{showAll=false;location.hash=picker.value;select(picker.value,true);});
  all.addEventListener('click',()=>{showAll=!showAll;select(picker.value);});
  window.addEventListener('hashchange',()=>{if(byId.has(hash())){showAll=false;select(hash(),true);}});
  select(hash(),byId.has(hash()));
}
