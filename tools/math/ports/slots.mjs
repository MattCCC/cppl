// Each slot denotes a dependency in the original type, not a metavariable
// that may be instantiated with any convenient C++L value.
import {bare} from './law.mjs';

export function symbol(law,id){
  const node=law.nodes[id];
  const head=node[0]==='apply'?law.nodes[node[3]]:node;
  if(['symbol','inductive','constructor','project'].includes(head[0]))return bare(head[1].slice(2));
  if(head[0]==='opaque')return 'opaque';
  return head[0];
}

export function slots(law,draft){
  const result=new Set();
  if(draft.text!==null){
    for(const m of draft.text.matchAll(/\{\{(?:[A-Za-z]+:)?([0-9]+)\}\}/g)){
      const id=Number(m[1]);
      if(!law.nodes[id])throw Error('dangling target dependency');
      result.add(symbol(law,id));
    }
  }
  return [...result].sort();
}

// A human-readable view of an unresolved template. Numeric links still
// identify the exact source nodes, including arguments hidden by notation.
export function display(law,draft){
  return draft.text?.replace(/\{\{(?:[A-Za-z]+:)?([0-9]+)\}\}/g,
    (_,id)=>'{{'+symbol(law,Number(id))+'#'+id+'}}')??'';
}
