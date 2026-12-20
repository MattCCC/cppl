// An open Law retains elaborated source expressions inside the Law
// signature. These files are never sent to the C++L frontend. Do not elide
// implicit parameters or replace overloaded operations with C++ operators.
export function surface(law,targetName){
  if(law.sort!=='prop')throw Error('not a proposition');
  const scope=[],params=[],hypotheses=[],nodes=law.nodes;
  const opaque=law.gaps.includes('unsupported');
  function show(root){
    // Use an explicit stack for deep Lambdas, products, lets and projection
    // chains. A let binds its name in its body only.
    const work=[root], text=[];
    while(work.length){
      const action=work.pop();
      if(typeof action==='string'){text.push(action);continue;}
      if(typeof action==='object'){
        if(action.enter)scope.push(action.enter);
        else scope.pop();
        continue;
      }
      const [kind,token,,...args]=nodes[action];
      const atom=token.slice(2);
      switch(kind){
      case 'ref':
        text.push(opaque?token:(scope[scope.length-Number(atom)-1]??token));
        break;
      case 'symbol':case 'number':text.push(atom);break;
      case 'sort':text.push('Sort('+atom+')');break;
      case 'inductive':case 'constructor':text.push(token);break;
      case 'apply':case 'opaque':{
        const start=kind==='apply'?1:0;
        work.push(')');
        for(let i=args.length-1;i>=start;i--){
          work.push(args[i]);
          if(i!==start)work.push(', ');
        }
        work.push('(',kind==='apply'?args[0]:token);
        break;
      }
      case 'project':work.push(')',args[0],token+'(');break;
      case 'explicit':case 'implicit':case 'strict':case 'instance':case 'lambda':case 'let':{
        const id='x'+scope.length;
        work.push(')',{leave:true},args.at(-1),{enter:id},', ');
        if(kind==='let')work.push(args[1],' := ');
        work.push(args[0],'('+kind+' '+id+' : ');
        break;
      }
      default:throw Error('unsupported display node');
      }
    }
    return text.join('');
  }
  for(const [role,,type] of law.binders){
    const proof=role==='expects', id=(proof?'h':'x')+scope.length;
    const domain=show(type);
    if(proof)hypotheses.push(id+' : ('+domain+')');
    else params.push(domain+' '+id);
    scope.push(id);
  }
  return 'law '+targetName+'('+params.join(', ')+')'+
    (hypotheses.length?' expects ('+hypotheses.join(', ')+')':'')+' proves ('+show(law.result)+');';
}
