import {scenarios} from './quiz-data.mjs';
for(const root of document.querySelectorAll('[data-quiz]')){
  const q=s=>root.querySelector(s),buttons=[...root.querySelectorAll('[data-answer]')],next=q('[data-next]'),feedback=q('[data-feedback]');
  let index=0,score=0,answered=false;
  function show(){
    const done=index===scenarios.length;answered=false;
    q('[data-progress]').textContent=done?'Quiz complete':`Question ${index+1} of ${scenarios.length}`;
    q('[data-question]').textContent=done?`${score} of ${scenarios.length} correct. Read the trust guide to deepen your understanding.`:scenarios[index][0];
    for(const button of buttons){button.hidden=done;button.disabled=done;button.classList.remove('chosen');}
    feedback.hidden=true;next.hidden=!done;next.textContent=done?'Try again':'Next →';
  }
  for(const button of buttons)button.addEventListener('click',()=>{
    if(answered||index>=scenarios.length)return;answered=true;
    const [,answer,why]=scenarios[index],correct=button.dataset.answer===answer;if(correct)score++;
    button.classList.add('chosen');for(const b of buttons)b.disabled=true;
    feedback.textContent=(correct?'Correct.':`Correct answer: ${answer}.`)+` ${why}`;feedback.hidden=false;next.hidden=false;next.focus();
  });
  next.addEventListener('click',()=>{if(index===scenarios.length){index=0;score=0;}else if(answered)index++;show();if(index<scenarios.length)buttons[0].focus();else next.focus();});show();
}
