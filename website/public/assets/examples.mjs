export const examples = [
{id:'clamp',title:'Bound a value',law:'result <= 10u',param:'x',min:0,max:20,initial:15,type:'unsigned',signature:'unsigned clamp(unsigned x)',broken:'return x;',fixed:'if (x <= 10u)\n    return x;\nreturn 10u;',premise:null,reason:'If x is at most 10, returning x preserves the limit. Otherwise returning 10 satisfies the same limit.',counter:'x = 11 violates the result bound.'},
{id:'discount',title:'Prevent a negative price',law:'result >= 0',param:'discount',min:0,max:200,initial:150,type:'int',signature:'int final_price(int price, int discount)',broken:'return price - discount;',fixed:'if (discount > price)\n    return 0;\nreturn price - discount;',premise:'price >= 0 && discount >= 0',reason:'The guarded path returns zero. On the other path, discount is between zero and price, so subtraction stays in the signed range.',counter:'price = 100, discount = 150 yields -50.'},
{id:'division',title:'Guard division',law:'result >= 0u',param:'divisor',min:0,max:12,initial:0,type:'unsigned',signature:'unsigned share(unsigned total, unsigned divisor)',broken:'return total / divisor;',fixed:'if (divisor == 0u)\n    return 0u;\nreturn total / divisor;',premise:null,reason:'The zero-divisor path does not divide. The other path establishes divisor != 0, which is needed for defined execution.',counter:'divisor = 0 makes the operation undefined.'}
];
export function evaluate(id, input, fixed){
  if(!Number.isInteger(input))throw Error('Integer required');const e=examples.find(x=>x.id===id);if(!e||input<e.min||input>e.max)throw Error('Out of demo range');
  if(id==='clamp'){const result=fixed?Math.min(input,10):input;return{result,holds:result<=10,defined:true};}
  if(id==='discount'){const result=fixed?Math.max(100-input,0):100-input;return{result,holds:result>=0,defined:true};}
  if(input===0&&!fixed)return{result:null,holds:false,defined:false};
  const result=input===0?0:Math.trunc(100/input);return{result,holds:true,defined:true};
}
export function codeFor(e,fixed,erased=false){return `${erased?'':'verified '}${e.signature}${!erased&&e.premise?'\n    expects ('+e.premise+')':''}${erased?'':'\n    ensures ('+e.law+')'}\n{\n${(fixed?e.fixed:e.broken).split('\n').map(s=>'    '+s).join('\n')}\n}`;}
