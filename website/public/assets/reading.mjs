// Optional enhancement on learning articles. No storage, telemetry or network.
const article=document.querySelector('article.markdown');
if(article){
  if(navigator.clipboard?.writeText){
    for(const pre of article.querySelectorAll('pre')){
      const code=pre.querySelector('code');if(!code)continue;
      const wrapper=document.createElement('div');wrapper.className='reading-code';
      const bar=document.createElement('div');bar.className='reading-codebar';
      const label=document.createElement('span');label.textContent=code.classList.contains('language-sh')?'Shell':'Code example';
      const button=document.createElement('button');button.type='button';button.className='button';button.textContent='Copy';button.setAttribute('aria-label','Copy code example');
      const status=document.createElement('span');status.className='copy-feedback';status.setAttribute('role','status');
      button.addEventListener('click',async()=>{try{await navigator.clipboard.writeText(code.textContent);status.textContent='Copied';}catch{status.textContent='Copy unavailable; select text.';}});
      bar.append(label,status,button);pre.before(wrapper);wrapper.append(bar,pre);
    }
  }
  // Generate a useful local contents list from the real rendered heading IDs.
  if(!article.querySelector('.topic-toc')){
    const headings=[...article.querySelectorAll('h2[id],h3[id]')];
    if(headings.length>2){const details=document.createElement('details');details.className='reading-toc';const summary=document.createElement('summary');summary.textContent='On this page';const nav=document.createElement('nav');nav.setAttribute('aria-label','On this page');
      for(const h of headings){const a=document.createElement('a');a.textContent=h.textContent.replace(/\s*#\s*$/,'');a.href='#'+encodeURIComponent(h.id);if(h.tagName==='H3')a.className='toc-sub';nav.append(a);}
      details.append(summary,nav);headings[0].before(details);
    }
  }
}
