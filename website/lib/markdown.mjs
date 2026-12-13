import MarkdownIt from 'markdown-it';
import katex from 'katex';
import { esc } from './site.mjs';

// Only math delimiter recognition is custom; Markdown parsing is delegated to
// markdown-it. Code spans and code fences remain literal. Raw HTML is disabled.
function mathPlugin(md) {
  const formula = (source, displayMode) => {
    try {
      return katex.renderToString(source, { displayMode, output:'mathml', throwOnError:true, trust:false, strict:'warn', maxExpand:1000, maxSize:20 });
    } catch {
      // Preserve source instead of silently dropping unsupported TeX.
      return `<code class="math-error">${esc(source)}</code>`;
    }
  };
  md.inline.ruler.before('escape', 'cppl_math_inline', (state,silent) => {
    const start=state.pos, src=state.src;
    const parens=src.startsWith('\\(',start);
    if (!parens && (src[start]!=='$'||src[start+1]==='$'||!src[start+1]||/\s/.test(src[start+1]))) return false;
    const open=parens?2:1, close=parens?'\\)':'$';
    let end=start+open;
    while ((end=src.indexOf(close,end))!==-1) {
      if (src.slice(start,end).includes('\n')) return false;
      if (!parens && (src[end-1]==='\\'||/\s/.test(src[end-1])||/\d/.test(src[end+1]||''))) {end++;continue;}
      break;
    }
    if(end<0||end===start+open||end+close.length>state.posMax)return false;
    if(!silent){const t=state.push('cppl_math_inline','math',0);t.content=src.slice(start+open,end);}
    state.pos=end+close.length;return true;
  });
  md.block.ruler.before('fence','cppl_math_block',(state,start,end,silent)=>{
    const from=state.bMarks[start]+state.tShift[start], to=state.eMarks[start];
    const line=state.src.slice(from,to).trimEnd();
    const open=line.startsWith('$$')?'$$':line.startsWith('\\[')?'\\[':null;
    if(!open || state.sCount[start]-state.blkIndent>=4)return false;
    const close=open==='$$'?'$$':'\\]';
    let content=line.slice(open.length), next=start+1;
    if(content.trimEnd().endsWith(close)){content=content.trimEnd().slice(0,-close.length);}
    else {
      let found=false;
      for(;next<end;next++){
        const l=state.src.slice(state.bMarks[next]+state.tShift[next],state.eMarks[next]);
        if(l.trimEnd().endsWith(close)){content+='\n'+l.trimEnd().slice(0,-close.length);next++;found=true;break;}
        content+='\n'+l;
      }
      if(!found)return false;
    }
    if(silent)return true;
    const t=state.push('cppl_math_block','math',0);t.block=true;t.content=content.trim();t.map=[start,next];state.line=next;return true;
  },{alt:['paragraph','reference','blockquote','list']});
  md.renderer.rules.cppl_math_inline=(tokens,i)=>formula(tokens[i].content,false);
  md.renderer.rules.cppl_math_block=(tokens,i)=>`<div class="math-display">${formula(tokens[i].content,true)}</div>\n`;
  const fence=md.renderer.rules.fence;
  md.renderer.rules.fence=(tokens,i,...args)=>/^(math|latex|tex)$/i.test(tokens[i].info.trim())?`<div class="math-display">${formula(tokens[i].content,true)}</div>\n`:fence(tokens,i,...args);
}

// A deliberately small lexical highlighter for the site's own C++/C++L examples.
// This is presentation only, not a parser or a compiler; other languages remain plain.
const lex = /\/\*[\s\S]*?\*\/|\/\/[^\n]*|"(?:\\[\s\S]|[^"\\])*"|'(?:\\[\s\S]|[^'\\])*'|\b(?:0x[\da-fA-F]+|\d+(?:\.\d+)?)(?:[uUlLfF]+)?\b|@[ZN]\b|\b[A-Za-z_][A-Za-z_0-9]*\b/g;
const words = new Set('verified pure expects ensures result old law proof proves invariant decreases type where self ghost let refl exact apply rewrite assume cases omit contradiction induction decompose components forall exists Eq readable writable validate trusted unsafe assert return if else while for break continue switch case default auto const constexpr consteval void bool char short int long unsigned signed float double struct class public private namespace using template typename true false nullptr new delete try catch throw static inline noexcept'.split(' '));
function highlight(source,lang) {
  if(!/^(?:c\+\+|cpp|cxx|c|cppl|c\+\+l|h|hpp)$/i.test(lang)) return '';
  let out='',last=0;
  for(const m of source.matchAll(lex)) {
    const token=m[0], type=token.startsWith('//')||token.startsWith('/*')?'comment':/^['"]/.test(token)?'string':/^\d/.test(token)?'number':(words.has(token)||token==='@Z'||token==='@N')?'keyword':'';
    out+=esc(source.slice(last,m.index))+(type?`<span class="hljs-${type}">${esc(token)}</span>`:esc(token));last=m.index+token.length;
  }
  return out+esc(source.slice(last));
}

// GitHub-style heading slugs, including Unicode and stable duplicate suffixes.
export function headingId(text,used) {
  const base=text.toLowerCase().trim().replace(/[^\p{L}\p{M}\p{N}\p{Pc}\-\s]/gu,'').replace(/\s/g,'-')||'section';
  let id=base,n=1;while(used.has(id))id=`${base}-${n++}`;used.add(id);return id;
}
export function createMarkdownRenderer() {
  const md = new MarkdownIt({ html:false, linkify:true, typographer:false, highlight });
  md.use(mathPlugin);
  md.core.ruler.push('cppl_headings',(state)=>{
    const used=new Set();
    for(let i=0;i<state.tokens.length;i++){
      const token=state.tokens[i];
      if(token.type==='heading_open') {
        const content=state.tokens[i+1]?.children||[];
        token.attrSet('id',headingId(content.filter(t=>['text','code_inline','cppl_math_inline','image'].includes(t.type)).map(t=>t.content).join(''),used));
      }
      // Render GitHub-style task markers without an interactive form control.
      if(token.type==='inline' && state.tokens[i-1]?.type==='paragraph_open' && state.tokens[i-2]?.type==='list_item_open') {
        const t=token.children?.[0],match=t?.type==='text'&&t.content.match(/^\[([ xX])\]\s+/);
        if(match)t.content=(match[1]===' '?'☐ ':'☑ ')+t.content.slice(match[0].length);
      }
    }
  });
  const link=md.renderer.rules.link_open||((t,i,o,_env,self)=>self.renderToken(t,i,o));
  md.renderer.rules.link_open=(tokens,i,options,env,self)=>{
    const token=tokens[i],href=token.attrGet('href')||'';
    const target=env.resolveHref?env.resolveHref(href):href;
    token.attrSet('href',md.validateLink(target)?target:'#');
    return link(tokens,i,options,env,self);
  };
  // Avoid external tracking and broken image-relative URLs in imported documents.
  md.renderer.rules.image=(tokens,i,_options,env)=>{
    const t=tokens[i],src=t.attrGet('src')||'',target=env.resolveHref?env.resolveHref(src):src;
    return `<a href="${esc(md.validateLink(target)?target:'#')}">View image: ${esc(t.content||'source image')} ↗</a>`;
  };
  md.renderer.rules.table_open=()=>'<div class="table-scroll"><table>\n';
  md.renderer.rules.table_close=()=>'</table></div>\n';
  return (source,env={})=>md.render(source,env);
}
