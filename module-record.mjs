// Static binding metadata is separate from ordinary pattern runtime machinery.
export function bindingNames(node,fail) {
  if(node.type==='Identifier')return [node.name];
  if(node.type==='AssignmentPattern')return bindingNames(node.left,fail);
  if(node.type==='RestElement')return bindingNames(node.argument,fail);
  if(node.type==='ArrayPattern')return node.elements.flatMap(p=>p?bindingNames(p,fail):[]);
  if(node.type==='ObjectPattern')return node.properties.flatMap(p=>bindingNames(p.type==='RestElement'?p.argument:p.value,fail));
  fail(node,'Binding pattern remains open: '+node.type);
}
export function parameterExpressions(node) {
  if(node.type==='AssignmentPattern')return true;
  if(node.type==='RestElement')return parameterExpressions(node.argument);
  if(node.type==='ObjectPattern')return node.properties.some(p=>p.computed||parameterExpressions(p.type==='RestElement'?p.argument:p.value));
  if(node.type==='ArrayPattern')return node.elements.some(p=>p&&parameterExpressions(p));
  return false;
}

// Static module records describe binding relationships, not copied values.
export function moduleRecord(tree,fail) {
  const imports=[],localExports=[],indirectExports=[],stars=[],requests=[],statements=[];
  const request=node=>{
    if(node.attributes?.length)fail(node,'Import attributes and synthetic module hosts remain open');
    const name=node.source.value;
    if(!requests.includes(name))requests.push(name);
    return name;
  };
  const name=node=>node.name??node.value;
  const hidden='\0ink.module.default';
  for(const node of tree.body) {
    if(node.type==='ImportDeclaration') {
      const source=request(node);
      for(const item of node.specifiers) {
        imports.push({request:source,imported:item.type==='ImportNamespaceSpecifier'?null:item.type==='ImportDefaultSpecifier'?'default':name(item.imported),local:item.local.name,namespace:item.type==='ImportNamespaceSpecifier'});
      }
    } else if(node.type==='ExportAllDeclaration') {
      const source=request(node);
      if(node.exported)indirectExports.push({exported:name(node.exported),request:source,imported:null,namespace:true});
      else stars.push(source);
    } else if(node.type==='ExportNamedDeclaration') {
      const source=node.source?request(node):null;
      for(const item of node.specifiers) {
        if(source!==null)indirectExports.push({exported:name(item.exported),request:source,imported:name(item.local)});
        else localExports.push({exported:name(item.exported),local:name(item.local)});
      }
      if(node.declaration) {
        const d=node.declaration;statements.push(d);
        if(d.type==='VariableDeclaration')for(const item of d.declarations) {
          for(const name of bindingNames(item.id,fail))localExports.push({exported:name,local:name});
        } else localExports.push({exported:d.id.name,local:d.id.name});
      }
    } else if(node.type==='ExportDefaultDeclaration') {
      const d=node.declaration;
      if((d.type==='FunctionDeclaration'||d.type==='ClassDeclaration')&&d.id) {
        localExports.push({exported:'default',local:d.id.name});statements.push(d);
      } else {
        localExports.push({exported:'default',local:hidden});
        if(d.type==='FunctionDeclaration')statements.push({...d,id:{type:'Identifier',name:hidden},inkName:'default'});
        else statements.push({type:'VariableDeclaration',kind:'const',declarations:[{id:{type:'Identifier',name:hidden},inkName:'default',init:d.type==='ClassDeclaration'?{...d,type:'ClassExpression'}:d}]});
      }
    } else statements.push(node);
  }
  return {imports,localExports,indirectExports,stars,requests,statements};
}
