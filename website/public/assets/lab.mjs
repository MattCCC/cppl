import { examples, evaluate, codeFor } from './examples.mjs';

for (const root of document.querySelectorAll('[data-lab]')) {
  const q = s => root.querySelector(s);
  let ex=examples[0],fixed=false,erased=false,input=ex.initial;
  const slider=q('[data-input]'),copy=q('[data-action=copy]');
  function update() {
    const code=codeFor(ex,fixed,erased), result=evaluate(ex.id,input,fixed);
    const lines=document.createDocumentFragment();
    code.split('\n').forEach((line,i)=>{
      const row=document.createElement('span'),number=document.createElement('span'),text=document.createElement('span');
      row.className='codeline';number.className='lineno';number.setAttribute('aria-hidden','true');number.textContent=i+1;
      text.className=/verified|expects|ensures/.test(line)?'proofline':/return|if/.test(line)?'runline':'';text.textContent=line||' ';
      row.append(number,text);lines.append(row,document.createTextNode('\n'));
    });
    q('[data-code]').replaceChildren(lines);
    for(const button of root.querySelectorAll('[data-example]')){button.disabled=false;button.setAttribute('aria-pressed',String(button.dataset.example===ex.id));}
    for(const button of root.querySelectorAll('[data-action]'))button.disabled=false;
    q('[data-action=buggy]').setAttribute('aria-pressed',String(!fixed));
    q('[data-action=corrected]').setAttribute('aria-pressed',String(fixed));
    const erase=q('[data-action=erase]');erase.disabled=!fixed;erase.setAttribute('aria-pressed',String(erased));
    const condition=q('[data-condition]');condition.className=result.holds?'ok':'bad';condition.textContent=result.holds?'● Sample satisfies condition':'● Sample violates condition';
    q('[data-result]').textContent=result.defined?`result = ${result.result}`:'undefined behavior';
    const strong=document.createElement('strong');strong.textContent=input;
    q('[data-label]').replaceChildren(`${ex.param} = `,strong,ex.id==='clamp'?'':' · fixed other input = 100');
    slider.disabled=false;slider.min=ex.min;slider.max=ex.max;slider.value=input;
    q('[data-explain-title]').textContent=fixed?'Why the repair works':'Counterexample';q('[data-explain]').textContent=fixed?ex.reason:ex.counter;
    q('[data-note]').textContent='Educational simulation, not a CPPL compiler or proof certificate.'+(erased?' Illustrative erasure of the corrected example.':'');
    copy.textContent='Copy';copy.disabled=!navigator.clipboard;
  }
  root.addEventListener('click',async event=>{
    const button=event.target.closest('button');if(!button||!root.contains(button)||button.disabled)return;
    if(button.dataset.example){ex=examples.find(x=>x.id===button.dataset.example);input=ex.initial;fixed=false;erased=false;}
    else switch(button.dataset.action){
      case 'buggy':fixed=false;erased=false;break;
      case 'corrected':fixed=true;break;
      case 'erase':if(fixed)erased=!erased;break;
      case 'copy':{const code=codeFor(ex,fixed,erased);try{await navigator.clipboard.writeText(code);if(code===codeFor(ex,fixed,erased))copy.textContent='Copied';}catch{copy.textContent='Copy failed';}return;}
      default:return;
    }
    update();
  });
  slider.addEventListener('input',()=>{input=Number(slider.value);update();});update();
}
