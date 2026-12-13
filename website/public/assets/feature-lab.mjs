// Progressive enhancement: all examples and explanations exist in static HTML.
// This module never executes user code or claims to run the C++L verifier.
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
