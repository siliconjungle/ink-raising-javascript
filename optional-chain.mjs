// Lower ChainEvaluation using the ordinary machine's existing value/reference
// stacks. A callee result is always [function, receiver], including a grouped
// chain's short-circuit result. No application-library or host behavior enters
// this compiler helper.
export function emitOptionalChain(node,mode,api) {
  const {emit,patch,expression,reference,spreadArguments,propertyName,fail}=api;
  const exits=[];
  function empty() {
    emit(0,0,0,mode==='delete'?'v.Value.Boolean(true)':'v.Value.Undefined');
    if(mode==='callee')emit(0);
  }
  function guard(optional,count) {
    if(!optional)return;
    // Method preparation leaves function,receiver. Copy the function for the
    // nullish test without reading a getter or converting a key a second time.
    emit(57,count-1);const present=emit(14);
    for(let i=0;i<count;i++)emit(5);
    empty();exits.push(emit(11));patch(present);
  }
  function fromValue(output) {
    if(output==='callee')emit(0);
    else if(output==='delete'){emit(5);emit(0,0,0,'v.Value.Boolean(true)');}
  }
  function fromReference(output) {
    if(output==='callee')emit(31);
    else if(output==='delete')emit(36);
    else {emit(7);emit(8);}
  }
  function part(current,output) {
    // Parentheses end this chain's short-circuit propagation. They can still
    // preserve a member reference for an enclosing call or delete operation.
    if(current.type==='ChainExpression'){emitOptionalChain(current,output,api);return;}
    if(current.type==='MemberExpression') {
      if(current.property.type==='PrivateIdentifier')fail(current,'Private class names remain open');
      if(current.object.type==='Super')reference(current);
      else {
        part(current.object,'value');guard(current.optional,1);
        if(current.computed)expression(current.property);else propertyName(current.property);
        emit(30);
      }
      fromReference(output);return;
    }
    if(current.type==='CallExpression'&&current.callee.type!=='Super') {
      part(current.callee,'callee');guard(current.optional,2);
      if(current.arguments.some(a=>a.type==='SpreadElement'))spreadArguments(current.arguments,1);
      else {current.arguments.forEach(expression);emit(32,current.arguments.length);}
      fromValue(output);return;
    }
    expression(current);fromValue(output);
  }
  part(node.expression,mode);
  exits.forEach(jump=>patch(jump));
}
