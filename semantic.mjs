import {parse, version as acornVersion} from 'acorn';
import {validateUnit, WebDiagnostic} from '@ink/web-ir';
import {fileURLToPath} from 'node:url';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {moduleRecord,bindingNames,parameterExpressions} from './module-record.mjs';
import {emitOptionalChain} from './optional-chain.mjs';
import {machinePath,valuePath,runtimeFile} from '@ink/web-runtime';
const dependencies=Object.freeze(Object.fromEntries(['module-record.mjs','optional-chain.mjs'].map(file=>['packages/raising-javascript/'+file,createHash('sha256').update(readFileSync(new URL(file,import.meta.url))).digest('hex')])));
const implementation = createHash('sha256').update(readFileSync(fileURLToPath(import.meta.url))).digest('hex');

const runtime = machinePath;
const values = valuePath;
const units = text => Array.from({length: text.length}, (_, i) => text.charCodeAt(i));
const bits = n => { const b = new DataView(new ArrayBuffer(8)); b.setFloat64(0,n,true); return b.getBigUint64(0,true).toString(); };
const U = 'v.Value.Undefined';
const operators = new Map(Object.entries({'+':1,'-':2,'*':3,'/':4,'%':5,'===':7,'!==':8,'<':9,'<=':10,'>':11,'>=':12,'&':15,'|':16,'^':17,'<<':18,'>>':19,'>>>':20,in:21,'==':22,'!=':23}));
// These names have specified intrinsic behavior which is not implemented yet.
// Reject them rather than treating missing runtime bindings as ReferenceError.
const pendingGlobals = new Set(('globalThis Function Boolean Number BigInt Math Date String RegExp Array Int8Array Uint8Array Uint8ClampedArray Int16Array Uint16Array Int32Array Uint32Array BigInt64Array BigUint64Array Float16Array Float32Array Float64Array ArrayBuffer SharedArrayBuffer DataView Atomics JSON Promise Proxy Intl WeakRef FinalizationRegistry Error AggregateError EvalError RangeError ReferenceError SyntaxError TypeError URIError SuppressedError Iterator AsyncIterator DisposableStack AsyncDisposableStack eval isFinite isNaN parseFloat parseInt decodeURI decodeURIComponent encodeURI encodeURIComponent escape unescape console window document navigator fetch setTimeout clearTimeout requestAnimationFrame WebAssembly').split(' '));

// This analysis only decides whether an unavailable-global diagnostic applies.
// Execution still resolves actual lexical cells, including hoisting and TDZ.
function bindingScopes(tree) {
  const scopes=new WeakMap(),parameterBodies=new WeakSet();
  const scope=(parent,variables=false)=>({parent,variables,bindings:new Set()});
  function bind(pattern,target) {
    if(!pattern)return;
    if(pattern.type==='Identifier')target.bindings.add(pattern.name);
    else if(pattern.type==='RestElement')bind(pattern.argument,target);
    else if(pattern.type==='AssignmentPattern')bind(pattern.left,target);
    else if(pattern.type==='ArrayPattern')pattern.elements.forEach(p=>bind(p,target));
    else if(pattern.type==='ObjectPattern')pattern.properties.forEach(p=>bind(p.type==='RestElement'?p.argument:p.value,target));
  }
  function visit(node,parent) {
    let current=parent;
    if(['FunctionDeclaration','FunctionExpression','ArrowFunctionExpression'].includes(node.type)) {
      if(node.type==='FunctionDeclaration')bind(node.id,parent);
      current=scope(parent,true);
      if(node.type!=='ArrowFunctionExpression')current.bindings.add('arguments');
      if(node.type==='FunctionExpression')bind(node.id,current);
      node.params.forEach(p=>bind(p,current));
      if(node.params.some(parameterExpressions)&&node.body.type==='BlockStatement')parameterBodies.add(node.body);
    } else if(['ClassDeclaration','ClassExpression'].includes(node.type)) {
      if(node.type==='ClassDeclaration')bind(node.id,parent);
      current=scope(parent);bind(node.id,current);
    } else if(node.type==='StaticBlock') {
      current=scope(parent,true);
    } else if(['BlockStatement','ForStatement','ForInStatement','ForOfStatement','SwitchStatement','CatchClause'].includes(node.type)) {
      current=scope(parent,parameterBodies.has(node));
      if(node.type==='CatchClause')bind(node.param,current);
    }
    scopes.set(node,current);
    if(node.type==='ImportDeclaration')node.specifiers.forEach(item=>bind(item.local,current));
    if(node.type==='VariableDeclaration') {
      let target=current;
      if(node.kind==='var')while(!target.variables)target=target.parent;
      node.declarations.forEach(d=>bind(d.id,target));
    }
    for(const child of Object.values(node)) {
      if(Array.isArray(child))for(const item of child)if(item&&typeof item.type==='string')visit(item,current);
      if(child&&typeof child.type==='string')visit(child,current);
    }
  }
  visit(tree,scope(null,true));
  return (node,name)=> {
    for(let current=scopes.get(node);current;current=current.parent)if(current.bindings.has(name))return true;
    return false;
  };
}

/** General state-machine path, currently a strict-module synchronous subset.
 * All execution is ordinary Ink. No generated eval/host JavaScript interpreter.
 * A step budget suspends Running state; it never changes source termination.
 */
export function emitSemanticInk(unit,options={}) {return compile(unit,options,false);}
// Internal unlinked fragment: callers must resolve and schedule its module
// records before it can be admitted as an executable project.
export function emitModuleFragment(unit,options={}) {return compile(unit,options,true);}
export function normalizeIntrinsicsProfile(profile='ecma-initial') {
  if(!['ecma-initial','web-strict'].includes(profile))throw new WebDiagnostic('ink-intrinsics-profile','Expected ecma-initial or web-strict intrinsic profile');
  return profile;
}
export function normalizeLibraryOptions({libraryCalls=false,libraryGlobals=[]}={}) {
  if(typeof libraryCalls!=='boolean'||!Array.isArray(libraryGlobals))throw new WebDiagnostic('ink-library-configuration','Expected libraryCalls boolean and libraryGlobals identifier list');
  const existing=new Set(['undefined','NaN','Infinity','Object','Reflect','Symbol','Map','Set','WeakMap','WeakSet']);
  const seen=new Set();
  for(const name of libraryGlobals){
    let declaration;
    try{if(typeof name!=='string')throw Error();declaration=parse('let '+name+';',{ecmaVersion:2026,sourceType:'module'}).body;}catch{throw new WebDiagnostic('ink-library-global','Library globals must be strict-module identifiers');}
    if(declaration.length!==1||declaration[0].type!=='VariableDeclaration'||declaration[0].declarations.length!==1||declaration[0].declarations[0].id.type!=='Identifier'||declaration[0].declarations[0].id.name!==name||existing.has(name)||seen.has(name))throw new WebDiagnostic('ink-library-global','Duplicate, reserved or invalid library global: '+name);
    seen.add(name);
  }
  return {enabled:libraryCalls||libraryGlobals.length>0,globals:[...libraryGlobals]};
}
function compile(unit, {entries, sourceType = 'module',intrinsicsProfile,libraryCalls,libraryGlobals}, moduleMode) {
  validateUnit(unit, new Set(['javascript']));
  const profile=normalizeIntrinsicsProfile(intrinsicsProfile);
  const libraries=normalizeLibraryOptions({libraryCalls,libraryGlobals});
  if (sourceType !== 'module') throw new WebDiagnostic('ink-semantic-unsupported', 'Script/global-object and sloppy-mode semantics remain open; this path admits strict ECMAScript modules');
  let tree;
  try { tree = parse(unit.source, {ecmaVersion:2026, sourceType:'module'}); }
  catch (error) { throw new WebDiagnostic('javascript-early-error', error.message, {filename:unit.filename,start:error.pos ?? 0}); }
  const bound=bindingScopes(tree);
  const fail = (node,message) => {throw new WebDiagnostic('ink-semantic-unsupported', message, {filename:unit.filename,start:node?.start ?? 0,length:node ? node.end-node.start : 0});};
  const code = [], functions = [], queue = [], names = ['undefined','NaN','Infinity','Object','Reflect','Symbol','Map','Set','WeakMap','WeakSet'], publicNames = [];
  const key = name => {let id=names.indexOf(name);if(id<0){id=names.length;names.push(name);}return id;};
  libraries.globals.forEach(key);
  const emit = (op,a=0,b=0,value=U) => {const id=code.length;code.push({op,a,b,value});return id;};
  const mark = () => code.length, patch = (at,to=mark()) => {code[at].a=to;};
  const identifier = node => {if(node?.type!=='Identifier')fail(node,'Destructuring and property references remain open');return node.name;};
  function nameRead(node) {
    const name=identifier(node);
    if(moduleMode&&['require','module','exports','__filename','__dirname'].includes(name)&&!bound(node,name))fail(node,'CommonJS/Node module host binding remains open: '+name);
    if(pendingGlobals.has(name)&&!bound(node,name)&&!libraries.globals.includes(name))fail(node,'Intrinsic or platform behavior remains open: '+name);
    return key(name);
  }
  const unwrap = node => node.type==='ExportNamedDeclaration' ? node.declaration : node;
  const module=moduleMode?moduleRecord(tree,fail):null;
  const statements=moduleMode?module.statements:tree.body;
  if(moduleMode)module.imports.forEach(item=>key(item.local));
  if(!moduleMode)for(const node of tree.body) {
    if(node.type==='ExportNamedDeclaration') {
      if(node.source)fail(node,'Executable dependency linking remains open');
      if(['FunctionDeclaration','ClassDeclaration'].includes(node.declaration?.type)) publicNames.push({source:node.declaration.id.name,local:node.declaration.id.name});
      else if(node.declaration?.type==='VariableDeclaration') for(const d of node.declaration.declarations)for(const name of bindingNames(d.id,fail))publicNames.push({source:name,local:name});
      for(const s of node.specifiers)publicNames.push({source:s.exported.name ?? s.exported.value,local:identifier(s.local)});
    } else if(node.type==='ImportDeclaration'||node.type==='ExportAllDeclaration'||node.type==='ExportDefaultDeclaration')fail(node,'Executable import/default-export linking remains open');
  }
  function addFunction(node,inferred='',method=false,fieldName=null) {
    if(node.async||node.generator)fail(node,'Async/generator function scheduling remains open');
    const parameters=node.params.flatMap(p=>bindingNames(p,fail).map(key));
    const parameterCode=node.params.some(p=>p.type!=='Identifier');
    const firstOptional=node.params.findIndex(p=>p.type==='AssignmentPattern'||p.type==='RestElement');
    const arity=firstOptional<0?node.params.length:firstOptional;
    const id=functions.length;
    const arrow=node.type==='ArrowFunctionExpression';
    functions.push({entry:0,parameters,name:units(node.inkName ?? node.id?.name ?? inferred),arrow,constructable:!arrow&&!method,parameterCode,arity});
    queue.push({node,id,fieldName});
    return id;
  }
  let context={depth:0,handlers:0,loops:[],cleanups:[],function:false},temporary=0;
  const privateKey=kind=>key('\0'+kind+':'+temporary++);
  function closure(node,inferred='',method=false) {emit(19,addFunction(node,inferred,method),node.type==='FunctionExpression'&&node.id ? key(node.id.name)+1 : 0);}
  function reference(node) {
    if(node.type==='Identifier'){emit(2,nameRead(node));return;}
    if(node.type!=='MemberExpression'||node.optional||node.property.type==='PrivateIdentifier')fail(node,'Reference syntax remains open: '+node.type);
    if(node.object.type==='Super')emit(37);else expression(node.object);
    if(node.computed)expression(node.property);else emit(0,0,0,`v.Value.Text([${units(identifier(node.property))}])`);
    emit(node.object.type==='Super'?53:30);
  }
  function object(node) {
    emit(33);
    for(const p of node.properties) {
      if(p.type==='SpreadElement') {
        emit(6);expression(p.argument);emit(33);emit(58);emit(5);continue;
      }
      emit(6);
      if(p.computed){expression(p.key);emit(34);}
      else {
        const name=p.key.type==='Identifier'?p.key.name:String(p.key.value);
        emit(0,0,0,`v.Value.Text([${units(name)}])`);
      }
      const kind=p.kind==='get'?1:p.kind==='set'?2:!p.computed&&!p.method&&!p.shorthand&&(p.key.name??p.key.value)==='__proto__'?3:0;
      const functionValue=['FunctionExpression','ArrowFunctionExpression','ClassExpression'].includes(p.value.type);
      const infer=functionValue&&!p.value.id&&!p.shorthand&&kind!==3;
      if(p.value.type==='ClassExpression')classValue(p.value,'',infer);
      else if(functionValue)closure(p.value,'',p.method||p.kind!=='init');else expression(p.value);
      emit(35,kind,(infer&&p.value.type!=='ClassExpression'?1:0)+(p.method||p.kind!=='init'?2:0));
    }
  }
  function assignmentValue(node,inferred) {
    if(node.type==='FunctionExpression'||node.type==='ArrowFunctionExpression')closure(node,inferred);
    else if(node.type==='ClassExpression')classValue(node,inferred);else expression(node);
  }
  function patternTarget(node,mode) {
    if(mode==='initialize')emit(2,key(identifier(node)));else reference(node);
  }
  function patternStored(mode) {
    emit(mode==='initialize'?59:4);
    if(mode!=='initialize')emit(5);
  }
  function closeAfterThrow(abrupt) {
    patch(abrupt);
    const closeError=emit(23);context.handlers++;
    emit(57,1);emit(61,5);emit(24);context.handlers--;
    emit(22);patch(closeError);emit(5);emit(22);
  }
  function arrayPattern(node,mode) {
    emit(61,1); // GetIterator, including the next getter, precedes cleanup.
    const abrupt=emit(23);context.handlers++;
    for(const element of node.elements) {
      if(!element){emit(6);emit(61,3);continue;}
      const value=element.type==='RestElement'?element.argument:element;
      const target=value.type==='AssignmentPattern'?value.left:value;
      const leaf=target.type==='Identifier'||target.type==='MemberExpression';
      if(leaf)patternTarget(target,mode);
      emit(6);emit(61,element.type==='RestElement'?4:2);
      pattern(value,mode,leaf);
    }
    emit(24);context.handlers--;
    emit(61,5); // Normal close consumes the retained private record.
    const end=emit(11);
    // Stack: record, original throw. Closing side effects run, but an existing
    // throw wins even if return's getter/call throws or its result is primitive.
    closeAfterThrow(abrupt);
    patch(end);
  }
  // Consumes a value. Prepare leaf references before GetV/default evaluation;
  // nested patterns begin only after their value has been read.
  function pattern(node,mode,prepared=false) {
    if(node.type==='AssignmentPattern') {
      const leaf=node.left.type==='Identifier'||node.left.type==='MemberExpression';
      if(leaf&&!prepared)patternTarget(node.left,mode);
      emit(6);emit(0);emit(10,7);const supplied=emit(12);
      emit(5);
      if(node.left.type==='Identifier')assignmentValue(node.right,node.left.name);else expression(node.right);
      patch(supplied);pattern(node.left,mode,prepared||leaf);return;
    }
    if(node.type==='Identifier'||node.type==='MemberExpression') {
      if(!prepared)patternTarget(node,mode);
      patternStored(mode);return;
    }
    if(node.type==='ArrayPattern'){arrayPattern(node,mode);return;}
    if(node.type!=='ObjectPattern')fail(node,'Binding/assignment pattern remains open: '+node.type);
    emit(56);
    const rest=node.properties.at(-1)?.type==='RestElement';
    if(rest)emit(33); // Private exclusion set, inaccessible to source callbacks.
    for(const property of node.properties) {
      if(property.type==='RestElement') {
        patternTarget(property.argument,mode);
        emit(33);emit(57,2);emit(57,2);emit(58);patternStored(mode);continue;
      }
      emit(57,rest?1:0);
      if(property.computed){expression(property.key);emit(34);}
      else emit(0,0,0,`v.Value.Text([${units(property.key.name??String(property.key.value))}])`);
      if(rest) {
        emit(57,2);emit(57,1);emit(0,0,0,'v.Value.Boolean(true)');emit(35);
      }
      const target=property.value.type==='AssignmentPattern'?property.value.left:property.value;
      const leaf=target.type==='Identifier'||target.type==='MemberExpression';
      if(leaf)patternTarget(target,mode);
      emit(30);emit(7);emit(8);pattern(property.value,mode,leaf);
    }
    if(rest)emit(5);
    emit(5);
  }
  function classValue(node,inferred='',propertyName=false) {
    for(const p of node.body.body) {
      if(!['MethodDefinition','PropertyDefinition','StaticBlock'].includes(p.type)||p.key?.type==='PrivateIdentifier')fail(p,'Private class names remain open');
    }
    emit(15);context.depth++;
    if(node.id)emit(17,key(node.id.name),0);
    if(node.superClass){expression(node.superClass);emit(51);}
    const constructor=node.body.body.find(p=>p.kind==='constructor');
    const empty={type:'FunctionExpression',id:null,params:[],defaultDerived:!!node.superClass,body:{type:'BlockStatement',body:[]}};
    closure(constructor?.value??empty,node.id?.name??inferred);emit(42);
    if(node.superClass)emit(52);
    if(propertyName)emit(45);
    for(const p of node.body.body) {
      if(p.kind==='constructor')continue;
      if(p.type==='StaticBlock') {
        emit(6);
        closure({type:'FunctionExpression',id:null,params:[],body:{type:'BlockStatement',body:p.body}},'',true);
        emit(46,1,1);continue;
      }
      if(p.type==='PropertyDefinition') {
        emit(6);
        if(p.computed){expression(p.key);emit(34);}
        else emit(0,0,0,`v.Value.Text([${units(p.key.type==='Identifier'?p.key.name:String(p.key.value))}])`);
        const anonymous=p.value&&['FunctionExpression','ArrowFunctionExpression','ClassExpression'].includes(p.value.type)&&!p.value.id;
        const fieldName=anonymous?key('\0ink.field.name.'+functions.length):null;
        if(anonymous){emit(15);context.depth++;emit(17,fieldName,0);emit(6);emit(3,fieldName);}
        const initializer={type:'FunctionExpression',id:null,params:[],body:p.value??{type:'BlockStatement',body:[]}};
        emit(19,addFunction(initializer,'',true,fieldName));
        if(anonymous){emit(16);context.depth--;}
        emit(46,p.static?1:0,0);continue;
      }
      emit(6);if(!p.static)emit(43);
      if(p.computed){expression(p.key);emit(34);}
      else emit(0,0,0,`v.Value.Text([${units(p.key.type==='Identifier'?p.key.name:String(p.key.value))}])`);
      closure(p.value,'',true);emit(44,p.kind==='get'?1:p.kind==='set'?2:0);
    }
    if(node.id){emit(6);emit(3,key(node.id.name));}
    emit(47);
    emit(16);context.depth--;
  }
  function array(node) {
    emit(38);
    if(node.elements.some(element=>element?.type==='SpreadElement')) {
      for(const element of node.elements) {
        if(!element){emit(60,1);continue;}
        expression(element.type==='SpreadElement'?element.argument:element);
        emit(element.type==='SpreadElement'?61:60);
      }
      return;
    }
    node.elements.forEach((element,index)=>{
      if(!element)return;
      emit(6);emit(0,0,0,`v.Value.Text([${units(String(index))}])`);expression(element);emit(35);
    });
    emit(39,node.elements.length);
  }
  function spreadArguments(items,mode) {
    emit(38);
    for(const item of items) {
      expression(item.type==='SpreadElement'?item.argument:item);
      emit(item.type==='SpreadElement'?61:60);
    }
    emit(62,mode);
  }
  function short(node) {
    expression(node.left);emit(6);
    const jump=emit(node.operator==='&&'?12:node.operator==='||'?13:14);
    emit(5);expression(node.right);patch(jump);
  }
  function chain(node,mode='value') {
    emitOptionalChain(node,mode,{emit,patch,expression,reference,spreadArguments,fail,propertyName:property=>emit(0,0,0,`v.Value.Text([${units(identifier(property))}])`)});
  }
  function expression(node) {
    switch(node.type) {
      case 'Literal':
        if(node.bigint!==undefined) {
          let n=BigInt(node.bigint), s=n.toString();
          // Source Int literals have bounded token storage; accumulate arbitrary
          // BigInt digits in ordinary Ink without converting through binary64.
          emit(0,0,0,`v.Value.BigInteger(foldl([${[...s].join(',')}],Int(0),fn(digit)=>fn(value)=>value*Int(10)+Int(digit)))`);return;
        }
        if(node.regex)fail(node,'RegExp objects remain open');
        if(node.value===null)emit(0,0,0,'v.Value.Null');
        else if(typeof node.value==='boolean')emit(0,0,0,`v.Value.Boolean(${node.value})`);
        else if(typeof node.value==='number')emit(0,0,0,`v.Value.Number(f64_from_bits(${bits(node.value)}))`);
        else if(typeof node.value==='string')emit(0,0,0,`v.Value.Text([${units(node.value)}])`);
        else fail(node,'Unsupported literal');return;
      case 'Identifier':emit(1,nameRead(node));return;
      case 'TemplateLiteral': {
        // Convert each substitution before evaluating the next one. Ordinary
        // addition alone would use the wrong ToPrimitive hint for objects.
        const text=quasi=>emit(0,0,0,`v.Value.Text([${units(quasi.value.cooked)}])`);
        text(node.quasis[0]);
        node.expressions.forEach((value,index)=>{
          expression(value);emit(28);emit(10,1);
          text(node.quasis[index+1]);emit(10,1);
        });return;
      }
      case 'ThisExpression':emit(37);return;
      case 'MetaProperty':
        if(node.meta.name!=='new'||node.property.name!=='target')fail(node,'Import metadata requires executable project context');
        emit(41);return;
      case 'ObjectExpression':object(node);return;
      case 'ArrayExpression':array(node);return;
      case 'ClassExpression':classValue(node);return;
      case 'MemberExpression':reference(node);emit(7);emit(8);return;
      case 'ChainExpression':chain(node);return;
      case 'FunctionExpression':case 'ArrowFunctionExpression':closure(node);return;
      case 'LogicalExpression':short(node);return;
      case 'ConditionalExpression': {
        expression(node.test);const no=emit(12);expression(node.consequent);const end=emit(11);patch(no);expression(node.alternate);patch(end);return;
      }
      case 'SequenceExpression':node.expressions.forEach((e,i)=>{expression(e);if(i<node.expressions.length-1)emit(5);});return;
      case 'CallExpression': {
        if(node.optional)fail(node,'Optional-call semantics remain open');
        if(node.callee.type==='Super') {
          emit(48);
          if(node.arguments.some(arg=>arg.type==='SpreadElement'))spreadArguments(node.arguments,3);
          else {for(const arg of node.arguments)expression(arg);emit(49,node.arguments.length);}
          return;
        }
        const grouped=node.callee.type==='ChainExpression',member=grouped||node.callee.type==='MemberExpression';
        if(grouped)chain(node.callee,'callee');
        else if(member){reference(node.callee);emit(31);}else expression(node.callee);
        if(node.arguments.some(arg=>arg.type==='SpreadElement'))spreadArguments(node.arguments,member?1:0);
        else {node.arguments.forEach(expression);emit(member?32:20,node.arguments.length);}
        return;
      }
      case 'NewExpression': {
        expression(node.callee);
        if(node.arguments.some(arg=>arg.type==='SpreadElement'))spreadArguments(node.arguments,2);
        else {for(const argument of node.arguments)expression(argument);emit(40,node.arguments.length);}
        return;
      }
      case 'UnaryExpression': {
        if(node.operator==='delete') {
          if(node.argument.type==='ChainExpression')chain(node.argument,'delete');
          else if(node.argument.type==='MemberExpression'){reference(node.argument);emit(36);}else {expression(node.argument);emit(5);emit(0,0,0,'v.Value.Boolean(true)');}
          return;
        }
        if(node.operator==='typeof'&&node.argument.type==='Identifier'){emit(27,nameRead(node.argument));return;}
        const op={'!':1,'+':2,'-':3,'~':4,typeof:5,void:6}[node.operator];
        if(!op)fail(node,'Unsupported unary operation: '+node.operator);
        expression(node.argument);emit(9,op);return;
      }
      case 'UpdateExpression':reference(node.argument);emit(25,node.operator==='++'?1:0,node.prefix?0:1);return;
      case 'AssignmentExpression': {
        if(node.left.type==='ObjectPattern'||node.left.type==='ArrayPattern') {
          if(node.operator!=='=')fail(node,'Compound destructuring assignment is invalid');
          expression(node.right);emit(6);pattern(node.left,'assign');return;
        }
        reference(node.left);
        if(node.operator==='=') {assignmentValue(node.right,node.left.name);emit(4);return;}
        emit(7);
        if(['&&=','||=','??='].includes(node.operator)) {
          emit(6);const skip=emit(node.operator==='&&='?12:node.operator==='||='?13:14);
          emit(5);assignmentValue(node.right,node.left.name);emit(4);const end=emit(11);
          patch(skip);emit(8);patch(end);return;
        }
        const op=operators.get(node.operator.slice(0,-1));
        if(!op)fail(node,'Unsupported compound operation: '+node.operator);
        expression(node.right);emit(10,op);emit(4);return;
      }
      case 'BinaryExpression': {
        if(node.operator==='instanceof'){expression(node.left);expression(node.right);emit(64);return;}
        const op=operators.get(node.operator);if(!op)fail(node,'Unsupported binary operation: '+node.operator);
        expression(node.left);expression(node.right);emit(10,op);return;
      }
      default:fail(node,'Executable syntax remains open: '+node.type);
    }
  }
  function varNames(node,result=new Set()) {
    if(!node)return result;
    if(['FunctionDeclaration','FunctionExpression','ArrowFunctionExpression','ClassDeclaration','ClassExpression'].includes(node.type))return result;
    if(node.type==='VariableDeclaration'&&node.kind==='var')for(const d of node.declarations)for(const name of bindingNames(d.id,fail))result.add(name);
    for(const [k,v] of Object.entries(node))if(!['start','end','loc'].includes(k)) {
      if(Array.isArray(v))v.forEach(x=>{if(x&&typeof x.type==='string')varNames(x,result);});
      else if(v&&typeof v.type==='string')varNames(v,result);
    }
    return result;
  }
  function declarations(statements,body=false) {
    if(body)for(const name of varNames({type:'BlockStatement',body:statements}))emit(18,key(name));
    const items=statements.map(unwrap).filter(Boolean);
    for(const s of items) {
      if(s.type==='VariableDeclaration'&&s.kind!=='var')for(const d of s.declarations)for(const name of bindingNames(d.id,fail))emit(17,key(name),s.kind==='let'?1:0);
      if(s.type==='FunctionDeclaration')emit(body?18:17,key(identifier(s.id)),1);
      if(s.type==='ClassDeclaration')emit(17,key(identifier(s.id)),1);
    }
    for(const s of items)if(s.type==='FunctionDeclaration') {
      if(body)emit(2,key(s.id.name));closure(s,s.id.name);emit(body?4:3,key(s.id.name));if(body)emit(5);
    }
  }
  function scope(statements,{enter=false,body=false}={}) {
    if(enter){emit(15);context.depth++;}
    declarations(statements,body);
    for(const s of statements)statement(s);
    if(enter){emit(16);context.depth--;}
  }
  function variables(node) {
    for(const d of node.declarations) {
      if(d.id.type!=='Identifier') {
        expression(d.init);pattern(d.id,node.kind==='var'?'assign':'initialize');continue;
      }
      const id=key(identifier(d.id));
      if(node.kind==='var') {if(!d.init)continue;emit(2,id);assignmentValue(d.init,d.inkName??d.id.name);emit(4);emit(5);}
      else {if(d.init)assignmentValue(d.init,d.inkName??d.id.name);else emit(0);emit(3,id);}
    }
  }
  function unwind(depth,handlers,{target=null,preserve=false}={}) {
    let currentDepth=context.depth,currentHandlers=context.handlers;
    const crossed=context.cleanups.slice(target?.cleanupBase??0);
    for(const item of crossed.toReversed()) {
      while(currentDepth>item.depth){emit(16);currentDepth--;}
      while(currentHandlers>item.handlerBase){emit(24);currentHandlers--;}
      // Return retains its already-evaluated value above each private record.
      // A close throw can still reach enclosing source catches not yet exited.
      if(item.finalizer)finalizerCall(item);
      else if(item.iterator)emit(61,preserve?7:5);else if(preserve)emit(63,3);else emit(5);
    }
    while(currentDepth>depth){emit(16);currentDepth--;}
    while(currentHandlers>handlers){emit(24);currentHandlers--;}
  }
  function finalizerCall(item) {
    // Mode 3 saves the linked next-PC in a private function-local cell. The
    // following direct jump is relocated normally by the module linker.
    emit(54,item.continuation,3);item.calls.push(emit(11));
  }
  function catchStatement(node) {
    const handler=emit(23);context.handlers++;statement(node.block);emit(24);context.handlers--;
    const end=emit(11);patch(handler);emit(15);context.depth++;
    if(node.handler.param){for(const name of bindingNames(node.handler.param,fail))emit(17,key(name),1);pattern(node.handler.param,'initialize');}else emit(5);
    scope(node.handler.body.body);emit(16);context.depth--;patch(end);
  }
  function tryStatement(node) {
    if(!node.finalizer){catchStatement(node);return;}
    const item={finalizer:true,depth:context.depth,handlerBase:context.handlers,continuation:privateKey('finally'),calls:[]};
    const handler=emit(23);context.handlers++;context.cleanups.push(item);
    if(node.handler)catchStatement(node);else statement(node.block);
    emit(24);context.handlers--;context.cleanups.pop();
    finalizerCall(item);const end=emit(11);
    // The exception handler has already restored this outer lexical/stack
    // boundary. Preserve its thrown value separately from finalizer returns.
    patch(handler);const thrown=privateKey('throw');emit(18,thrown);emit(2,thrown);emit(4);emit(5);
    finalizerCall(item);emit(1,thrown);emit(22);
    const entry=mark();item.calls.forEach(call=>patch(call,entry));
    statement(node.finalizer);emit(54,item.continuation,4);patch(end);
  }
  function iterationHead(node) {
    const declaration=node.left.type==='VariableDeclaration'?node.left:null;
    if(declaration&&!['var','let','const'].includes(declaration.kind))fail(node,'Iteration resource declarations remain open');
    const binding=declaration?declaration.declarations[0].id:node.left;
    const lexical=declaration&&declaration.kind!=='var';
    if(lexical) {
      // The RHS sees fresh TDZ bindings. Resolve a reference here, then restore
      // the outer environment before its GetValue or iterator acquisition.
      emit(15);context.depth++;
      for(const name of bindingNames(binding,fail))emit(17,key(name),1);
      const ref=node.right.type==='Identifier'||node.right.type==='MemberExpression';
      if(ref)reference(node.right);else expression(node.right);
      emit(16);context.depth--;
      if(ref){emit(7);emit(8);}
    } else expression(node.right);
    return {declaration,binding,lexical};
  }
  function forIn(node,labels=[]) {
    const {declaration,binding,lexical}=iterationHead(node);
    emit(63,0);
    const info={depth:context.depth,handlers:context.handlers,handlerBase:context.handlers,breaks:[],continues:[],iteration:true,enumeration:true,breakable:true,labels};
    context.loops.push(info);context.cleanups.push(info);info.cleanupBase=context.cleanups.length;
    const next=mark();emit(6);emit(63,1);emit(57,1);emit(63,2);
    const exhausted=emit(13);
    if(lexical) {
      emit(15);context.depth++;
      for(const name of bindingNames(binding,fail))emit(17,key(name),declaration.kind==='let'?1:0);
    }
    pattern(binding,lexical?'initialize':'assign');statement(node.body);
    if(lexical){emit(16);context.depth--;}
    info.continues.forEach(x=>patch(x,next));emit(11,next);
    patch(exhausted);emit(5);
    info.breaks.forEach(x=>patch(x));emit(5);context.loops.pop();context.cleanups.pop();
  }
  function forOf(node,labels=[]) {
    if(node.await)fail(node,'Async iterator scheduling remains open');
    const {declaration,binding,lexical}=iterationHead(node);
    emit(61,1);
    const handlerBase=context.handlers,abrupt=emit(23);context.handlers++;
    const info={depth:context.depth,handlers:context.handlers,handlerBase,breaks:[],continues:[],iteration:true,iterator:true,breakable:true,labels};
    context.loops.push(info);context.cleanups.push(info);info.cleanupBase=context.cleanups.length;
    const next=mark();emit(6);emit(61,2);emit(57,1);emit(61,6);
    const exhausted=emit(13);
    if(lexical) {
      emit(15);context.depth++;
      for(const name of bindingNames(binding,fail))emit(17,key(name),declaration.kind==='let'?1:0);
    }
    pattern(binding,lexical?'initialize':'assign');statement(node.body);
    if(lexical){emit(16);context.depth--;}
    info.continues.forEach(x=>patch(x,next));emit(11,next);
    info.breaks.forEach(x=>patch(x));emit(24);emit(61,5);const broken=emit(11);
    patch(exhausted);emit(5);emit(24);emit(5);const finished=emit(11);
    context.handlers--;context.loops.pop();context.cleanups.pop();closeAfterThrow(abrupt);
    patch(broken);patch(finished);
  }
  function loop(node,labels=[]) {
    const forLoop=node.type==='ForStatement', doLoop=node.type==='DoWhileStatement';
    let lexical=false, clone=false;
    if(forLoop&&node.init?.type==='VariableDeclaration'&&node.init.kind!=='var') {
      lexical=true;clone=node.init.kind==='let';emit(15);context.depth++;
      for(const d of node.init.declarations)for(const name of bindingNames(d.id,fail))emit(17,key(name),clone?1:0);
    }
    if(forLoop&&node.init){if(node.init.type==='VariableDeclaration')variables(node.init);else {expression(node.init);emit(5);}}
    if(clone)emit(29);
    const test=mark(), exits=[];
    if(!doLoop&&(!forLoop||node.test)){expression(node.test);exits.push(emit(12));}
    const info={depth:context.depth,handlers:context.handlers,cleanupBase:context.cleanups.length,breaks:[],continues:[],iteration:true,breakable:true,labels};context.loops.push(info);
    statement(node.body);
    const next=mark();info.continues.forEach(x=>patch(x,next));
    if(clone)emit(29);
    if(forLoop&&node.update){expression(node.update);emit(5);}
    if(doLoop){expression(node.test);emit(13,test);}else emit(11,test);
    exits.concat(info.breaks).forEach(x=>patch(x));context.loops.pop();
    if(lexical){emit(16);context.depth--;}
  }
  function switchStatement(node,labels=[]) {
    // The discriminant resolves in the outer environment; all case selectors
    // and bodies share one newly instantiated lexical scope.
    expression(node.discriminant);emit(15);context.depth++;
    declarations(node.cases.flatMap(c=>c.consequent));
    const info={depth:context.depth,handlers:context.handlers,cleanupBase:context.cleanups.length,breaks:[],iteration:false,breakable:true,labels};
    context.loops.push(info);
    const selected=[];
    for(const [index,clause] of node.cases.entries())if(clause.test) {
      emit(6);expression(clause.test);emit(10,7);
      selected.push({index,jump:emit(13)});
    }
    emit(5);const unmatched=emit(11);
    // Each selection removes the saved discriminant exactly once. Fallthrough
    // enters the next body directly, without evaluating another case selector.
    for(const item of selected) {patch(item.jump);emit(5);item.body=emit(11);}
    const dispatch=new Map(selected.map(item=>[item.index,item.body]));
    let defaultBody=null;
    for(const [index,clause] of node.cases.entries()) {
      if(dispatch.has(index))patch(dispatch.get(index));
      if(!clause.test)defaultBody=mark();
      for(const s of clause.consequent)statement(s);
    }
    patch(unmatched,defaultBody??mark());info.breaks.forEach(x=>patch(x));
    context.loops.pop();emit(16);context.depth--;
  }
  function labelled(node) {
    const labels=[];
    while(node.type==='LabeledStatement'){labels.push(node.label.name);node=node.body;}
    if(['WhileStatement','DoWhileStatement','ForStatement'].includes(node.type)){loop(node,labels);return;}
    if(node.type==='ForOfStatement'){forOf(node,labels);return;}
    if(node.type==='ForInStatement'){forIn(node,labels);return;}
    if(node.type==='SwitchStatement'){switchStatement(node,labels);return;}
    const info={depth:context.depth,handlers:context.handlers,cleanupBase:context.cleanups.length,breaks:[],iteration:false,breakable:false,labels};
    context.loops.push(info);statement(node);info.breaks.forEach(x=>patch(x));context.loops.pop();
  }
  function statement(node) {
    if(!node)return;
    switch(node.type) {
      case 'ExportNamedDeclaration':if(node.declaration)statement(node.declaration);return;
      case 'FunctionDeclaration':case 'EmptyStatement':return;
      case 'VariableDeclaration':variables(node);return;
      case 'ClassDeclaration':classValue(node);emit(3,key(node.id.name));return;
      case 'BlockStatement':scope(node.body,{enter:true});return;
      case 'ExpressionStatement':expression(node.expression);emit(5);return;
      case 'ReturnStatement': {
        if(!context.function)fail(node,'Return outside function');
        const saved=context.cleanups.some(item=>item.finalizer)?privateKey('return'):null;
        if(saved!==null){emit(18,saved);emit(2,saved);}
        if(node.argument)expression(node.argument);else emit(0);
        if(saved!==null){emit(4);emit(5);unwind(0,0);emit(1,saved);}
        else if(context.cleanups.length)unwind(0,0,{preserve:true});
        emit(21);return;
      }
      case 'ThrowStatement':expression(node.argument);emit(22);return;
      case 'IfStatement': {
        expression(node.test);const no=emit(12);statement(node.consequent);
        if(node.alternate){const end=emit(11);patch(no);statement(node.alternate);patch(end);}else patch(no);return;
      }
      case 'WhileStatement':case 'DoWhileStatement':case 'ForStatement':loop(node);return;
      case 'ForOfStatement':forOf(node);return;
      case 'ForInStatement':forIn(node);return;
      case 'LabeledStatement':labelled(node);return;
      case 'SwitchStatement':switchStatement(node);return;
      case 'BreakStatement':case 'ContinueStatement': {
        const breaking=node.type==='BreakStatement';
        const current=node.label?context.loops.findLast(x=>x.labels?.includes(node.label.name)&&(breaking||x.iteration)):
          context.loops.findLast(x=>breaking?x.breakable:x.iteration);
        if(!current)fail(node,'Control-flow target is unavailable');
        unwind(current.depth,current.handlers,{target:current});(node.type==='BreakStatement'?current.breaks:current.continues).push(emit(11));return;
      }
      case 'TryStatement':tryStatement(node);return;
      default:fail(node,'Executable statement remains open: '+node.type);
    }
  }
  declarations(statements,true);
  const instantiateEnd=mark();
  for(const s of statements)statement(s);
  emit(26);const evaluationEnd=mark();
  for(let i=0;i<queue.length;i++) {
    const {node,id,fieldName}=queue[i];functions[id].entry=mark();context={depth:0,handlers:0,loops:[],cleanups:[],function:true};
    // Module functions are strict: their own immutable arguments binding is
    // initialized before parameter expressions. Arrows resolve an outer cell.
    if(!functions[id].arrow)emit(54,key('arguments'),2);
    if(functions[id].parameterCode)for(const [index,param]of node.params.entries()) {
      emit(54,index,param.type==='RestElement'?1:0);
      pattern(param.type==='RestElement'?param.argument:param,'initialize');
    }
    if(node.params.some(parameterExpressions)) {
      // Parameter-created closures keep the parameter environment; body vars
      // occupy a child function environment. Copy only overlapping var cells.
      emit(55);
      for(const name of varNames(node.body))if(functions[id].parameters.includes(key(name))) {
        emit(1,key(name));emit(18,key(name));emit(2,key(name));emit(4);emit(5);
      }
    }
    if(node.defaultDerived){emit(48);emit(50);emit(21);}
    else if(node.body.type==='BlockStatement')scope(node.body.body,{enter:true,body:true});
    else {
      if(fieldName!==null&&fieldName!==undefined) {
        emit(1,fieldName);
        if(node.body.type==='ClassExpression')classValue(node.body,'',true);
        else {closure(node.body);emit(45);}
      } else expression(node.body);
      emit(21);
    }
    emit(0);emit(21);
  }
  const exports=(entries ?? publicNames.map(x=>x.source)).map(source=> {
    const exported=publicNames.find(x=>x.source===source),local=exported?.local ?? source;
    if(typeof source!=='string'||!names.includes(local))fail(null,'Entry is not a captured module binding: '+source);
    return {source,key:key(local),ink:'web_invoke',parameters:'List<Value>',result:'resumable State'};
  });
  const program={version:15,names,code,functions};
  const frontend={name:'@ink/raising-javascript',implementation_sha256:implementation,dependencies:{...dependencies},intrinsics_profile:profile,parser:{name:'acorn',version:acornVersion,ecmaVersion:2026,sourceType:'module'}};
  if(libraries.enabled){frontend.library_protocol=1;frontend.library_globals=libraries.globals.map(name=>({name,key:key(name)}));}
  const description='Strict synchronous module subset in an isolated partial ECMAScript realm: bindings, closures, calls, initial strict unmapped arguments objects, default/rest parameters, object/array binding and assignment patterns with synchronous iterator closing, object spread/rest, initial Symbol identities/registry/prototype behavior, generic array/argument spread with initial array/string iterators, synchronous for-of with abrupt iterator closing, private for-in enumeration, mutation, loops, labelled block/iteration control, switch, catch, shared synchronous finally blocks, object literals, properties, accessors, receivers, ordinary primitive conversion, abstract/strict equality and relational operators, optional property/call/delete chains with grouped references, untagged template literals, sparse arrays with initial methods, ordinary/derived class construction, super references, public fields, static blocks and new.target. Running budget exhaustion is suspension. Async iterator loops, sloppy/mapped arguments, full array algorithms, private names, complete intrinsics, async, platform libraries and source correspondence remain open.';
  if(moduleMode)return {program,frontend,module:{...module,statements:undefined},instantiateEnd,evaluationEnd};
  return renderSemanticProgram({program,identity:unit.identity,exports,frontend,scope:description});
}
export function renderSemanticProgram({program,identity,exports,frontend,scope,extraImports=[],wrapperSource=null}) {
  const start=frontend.intrinsics_profile==='web-strict'?'start_web_strict':'start';
  const {code,functions,names}=program,unit={identity};
  const lists = (xs,render) => `[${xs.map(render).join(',\n')}]`;
  const instruction=c=> {
    if(c.value!==U) return c.op===0&&!c.a&&!c.b ? `m.op_value(${c.value})` : `m.Instruction{operation:${c.op},a:${c.a},b:${c.b},value:${c.value}}`;
    return c.b ? `m.op_ab(${c.op},${c.a},${c.b})` : c.a ? `m.op_a(${c.op},${c.a})` : `m.op(${c.op})`;
  };
  function nameExpression(chars) {
    if(chars.length<4)return `[${chars}]`;
    const words=[];
    for(let i=0;i<chars.length;i+=4){let word=0n;for(let j=0;j<4&&i+j<chars.length;j++)word|=BigInt(chars[i+j])<<BigInt(j*16);words.push(word.toString());}
    return `m.name_words([${words}],${chars.length})`;
  }
  const files={},imports=[];
  function instructionTable(items) {
    const values=[],words=[],literalIndices=new Map();
    for(const c of items) {
      let a=c.a;
      if(c.op===0){
        if(!literalIndices.has(c.value)){literalIndices.set(c.value,values.length);values.push(c.value);}
        a=literalIndices.get(c.value);
      }
      if(c.op>=64||a>=65536||c.b>=1024||c.op!==0&&c.value!==U)return lists(items,instruction);
      words.push(c.op+a*64+c.b*4194304);
    }
    const pairs=[];
    for(let i=0;i<words.length;i+=2)pairs.push((BigInt(words[i])|(BigInt(words[i+1]??0)<<32n)).toString());
    return `m.packed_instruction_pairs([${pairs}],[${values}],${items.length})`;
  }
  const combine=parts=>parts.length===1?parts[0]:`(${combine(parts.slice(0,Math.floor(parts.length/2)))}).concat(${combine(parts.slice(Math.floor(parts.length/2)))})`;
  function table(kind,items,type,render,renderItems=xs=>lists(xs,render)) {
    if(items.length<=128)return renderItems(items);
    const parts=[],moduleKind=kind==='functions'?'Functions':'Names';
    for(let i=0;i<items.length;i+=128) {
      const index=i/128,name=`raised-${unit.identity}-${kind}-${index}.ink`,alias=kind+index;
      files[name]=`module Ink.Web.Raised${moduleKind}_${unit.identity}_${index};\nimport ${JSON.stringify(runtime)} as m;\nfn ${kind}()->List<${type}>{return ${renderItems(items.slice(i,i+128))};}\n`;
      imports.push(`import ${JSON.stringify('./'+name)} as ${alias};`);parts.push(alias+'.'+kind+'()');
    }
    return combine(parts);
  }
  function functionTable(items) {
    const words=[],parameters=[],chars=[];
    const pair=(low,high)=>{
      for(const n of [low,high])if(!Number.isInteger(n)||n<0||n>4294967295)throw new WebDiagnostic('module-budget','Function metadata exceeds the U32 word domain');
      return (BigInt(low)|(BigInt(high)<<32n)).toString();
    };
    for(const f of items){
      words.push(pair(f.entry,f.arity),pair(parameters.length,f.parameters.length),pair(chars.length,f.name.length),String((f.arrow?1:0)+(f.constructable?2:0)+(f.parameterCode?4:0)));
      for(const p of f.parameters)parameters.push(p);for(const unit of f.name)chars.push(unit);
    }
    const names=[];
    for(let i=0;i<chars.length;i+=4){let word=0n;for(let j=0;j<4&&i+j<chars.length;j++)word|=BigInt(chars[i+j])<<BigInt(j*16);names.push(word.toString());}
    return `m.function_table([${words}],[${parameters}],[${names}],${chars.length})`;
  }
  let codeSource;
  if(code.length<=512)codeSource=instructionTable(code);
  else {
    const parts=[];
    for(let i=0;i<code.length;i+=1024) {
      const index=i/1024,name=`raised-${unit.identity}-code-${index}.ink`,alias='chunk'+index;
      files[name]=`module Ink.Web.RaisedCode_${unit.identity}_${index};\nimport ${JSON.stringify(runtime)} as m;\nimport ${JSON.stringify(values)} as v;\nfn code()->List<m.Instruction>{return ${instructionTable(code.slice(i,i+1024))};}\n`;
      imports.push(`import ${JSON.stringify('./'+name)} as ${alias};`);parts.push(alias+'.code()');
    }
    codeSource=combine(parts);
  }
  const namesSource=table('names',names,'List<u32>',n=>nameExpression(units(n)));
  const functionsSource=table('functions',functions,'m.Function',null,functionTable);
  const libraryImports=frontend.library_protocol===1?`import ${JSON.stringify(runtimeFile('library-machine.ink'))} as library;\nimport ${JSON.stringify(runtimeFile('completion.ink'))} as completion;\n`:'';
  const librarySource=frontend.library_protocol===1?`fn web_start()->library.State{return library.start(web_program(),${frontend.intrinsics_profile==='web-strict'},[${frontend.library_globals.map(item=>item.key)}]);}\n`+
    'fn web_register(state:library.State,key:u32,name:List<u32>,arity:u32)->Result<library.Allocated,completion.Failure>{return library.register(state,key,name,arity);}\n'+
    'fn web_expose(state:library.State,key:u32,value:v.Value)->Result<library.State,completion.Failure>{return library.expose(state,key,value);}\n'+
    'fn web_advance(state:library.State,budget:u32)->library.State{return library.advance(web_program(),state,budget);}\n'+
    'fn web_invoke(state:library.State,key:u32,arguments:List<v.Value>)->library.State{return library.invoke(web_program(),state,key,arguments);}\n'+
    'fn web_reply(state:library.State,ticket:Int,value:v.Value,throwing:Bool)->Result<library.State,completion.Failure>{return library.reply(state,ticket,value,throwing);}\n'+
    'fn web_callback(state:library.State,ticket:Int,callee:v.Value,receiver:v.Value,arguments:List<v.Value>)->Result<library.State,completion.Failure>{return library.callback(web_program(),state,ticket,callee,receiver,arguments);}\n'+
    'fn web_observe(state:library.State)->library.Observation{return library.observe(state);}\n':null;
  const source=`module Ink.Web.RaisedMachine_${unit.identity};\nimport ${JSON.stringify(runtime)} as m;\nimport ${JSON.stringify(values)} as v;\n${libraryImports}${extraImports.length?extraImports.join('\n')+'\n':''}${imports.join('\n')}\n`+
    `fn web_program()->m.Program { return m.Program{version:${program.version},names:${namesSource},\ncode:${codeSource},\nfunctions:${functionsSource}}; }\n`+
    (wrapperSource??librarySource??(`fn web_start()->m.State {return m.${start}(web_program());}\nfn web_advance(state:m.State,budget:u32)->m.State {return m.advance(web_program(),state,budget);}\n`+
    `fn web_invoke(state:m.State,key:u32,arguments:List<v.Value>)->m.State {return m.invoke(web_program(),state,key,arguments);}\nfn web_observe(state:m.State)->m.Observation {return m.observe(state);}\n`));
  return {source,files,exports,program,frontend,scope};
}
