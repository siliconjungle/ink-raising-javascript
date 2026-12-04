import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {digest,validateUnit,WebDiagnostic} from '@ink/web-ir';
import {emitModuleFragment,renderSemanticProgram,normalizeIntrinsicsProfile,normalizeLibraryOptions} from './semantic.mjs';
import {modulesPath,runtimeFile} from '@ink/web-runtime';
const sha=path=>createHash('sha256').update(readFileSync(path)).digest('hex');
const implementation=sha(fileURLToPath(import.meta.url));
const recordImplementation=sha(fileURLToPath(new URL('./module-record.mjs',import.meta.url)));
const library=modulesPath;
const ambiguous=Symbol('ambiguous');
// Source identifiers cannot collide with this cached per-module namespace cell.
const namespaceBinding='\0ink.module.namespace';
const nameOperands=new Set([1,2,3,17,18,27]);
const pcOperands=new Set([11,12,13,14,23]);

/** Raise a captured JS module graph without evaluating source or build scripts.
 * Library definitions compile normally. Static resolution never copies values.
 */
export function emitProjectInk(project,{entries,maxSteps=1_000_000,intrinsicsProfile,libraryCalls,libraryGlobals}={}) {
  const profile=normalizeIntrinsicsProfile(intrinsicsProfile);
  const libraries=normalizeLibraryOptions({libraryCalls,libraryGlobals});
  if(!Number.isSafeInteger(maxSteps)||maxSteps<1||maxSteps>10_000_000)throw new WebDiagnostic('module-budget','Invalid module linking step allowance');
  if(project?.format!=='ink-web-project-v1')throw new WebDiagnostic('module-project','Expected a captured project');
  const {identity,...payload}=project;
  if(digest(payload)!==identity)throw new WebDiagnostic('module-identity','Captured project changed');
  if(!Array.isArray(project.modules)||project.modules.length===0||project.modules.length>4096)throw new WebDiagnostic('module-budget','Module graph must contain 1 through 4096 modules');
  const inputs=new Map();
  for(const module of project.modules) {
    validateUnit(module.unit);
    if(typeof module.filename!=='string'||inputs.has(module.filename))throw new WebDiagnostic('module-project','Module identities must be unique strings');
    inputs.set(module.filename,module);
  }
  const fail=(code,message,id)=>{throw new WebDiagnostic(code,message,{filename:id});};
  const fragments=new Map(),records=new Map(),resolutions=new Map();
  const fragment=id=>{
    if(fragments.has(id))return fragments.get(id);
    const input=inputs.get(id);if(!input)fail('module-resolution','Missing captured module',id);
    if(/\.(?:cts|cjs)$/i.test(id))fail('module-host','CommonJS/CTS module execution remains open',id);
    if(input.unit.dialect!=='javascript')fail('module-dialect','Executable '+input.unit.dialect+' project modules require their corresponding transformation/host',id);
    const result=emitModuleFragment(input.unit,{intrinsicsProfile:profile,libraryCalls:libraries.enabled,libraryGlobals:libraries.globals}),edges=new Map();
    for(const edge of input.imports) {
      if(edges.has(edge.specifier)&&edges.get(edge.specifier)!==edge.filename)fail('module-resolution','Conflicting request resolution: '+edge.specifier,id);
      edges.set(edge.specifier,edge.filename);
    }
    fragments.set(id,result);records.set(id,result.module);resolutions.set(id,edges);return result;
  };
  const target=(id,request)=>{
    fragment(id);const child=resolutions.get(id).get(request);
    if(!inputs.has(child))fail('module-resolution','Missing resolved runtime dependency: '+request,id);
    return child;
  };
  // Iterative postorder evaluates each synchronous dependency once, including
  // cycles. Every module is instantiated before this order starts executing.
  const seen=new Set(),order=[],stack=[{id:project.entry,exit:false}];
  while(stack.length) {
    const item=stack.pop();
    if(item.exit){order.push(item.id);continue;}
    if(seen.has(item.id))continue;
    seen.add(item.id);const f=fragment(item.id);
    stack.push({...item,exit:true});
    for(const request of [...f.module.requests].reverse())stack.push({id:target(item.id,request),exit:false});
  }
  let remaining=maxSteps;
  function resolve(id,exported,visited=new Set(),depth=0) {
    if(--remaining<0||depth>256)fail('module-budget','Export resolution allowance exceeded; no binding was omitted',id);
    const pair=JSON.stringify([id,exported]);if(visited.has(pair))return null;visited.add(pair);
    const record=records.get(id),local=record.localExports.find(e=>e.exported===exported);
    if(local) {
      const imported=record.imports.find(e=>e.local===local.local);
      return imported?(imported.namespace?{module:target(id,imported.request),local:namespaceBinding}:resolve(target(id,imported.request),imported.imported,visited,depth+1)):{module:id,local:local.local};
    }
    const indirect=record.indirectExports.find(e=>e.exported===exported);
    if(indirect)return indirect.namespace?{module:target(id,indirect.request),local:namespaceBinding}:resolve(target(id,indirect.request),indirect.imported,visited,depth+1);
    if(exported==='default')return null;
    let found=null;
    for(const request of record.stars) {
      const value=resolve(target(id,request),exported,visited,depth+1);
      if(value===ambiguous)return ambiguous;
      if(value) {
        if(found&&(found.module!==value.module||found.local!==value.local))return ambiguous;
        found=value;
      }
    }
    return found;
  }
  const requireExport=(id,exported)=>{
    const value=resolve(id,exported);
    if(!value||value===ambiguous)fail('module-export',(value===ambiguous?'Ambiguous':'Missing')+' exported binding: '+exported,id);
    return value;
  };
  const linkedImports=[];
  for(const id of seen) {
    const record=records.get(id);
    for(const item of record.indirectExports)if(!item.namespace)requireExport(target(id,item.request),item.imported);
    for(const item of record.imports)linkedImports.push({module:id,local:item.local,target:item.namespace?{module:target(id,item.request),local:namespaceBinding}:requireExport(target(id,item.request),item.imported)});
  }
  const namespaceExports=new Map();
  for(const root of seen) {
    const exportedNames=new Set(),exportSeen=new Set(),pending=[root];
    while(pending.length) {
      if(--remaining<0)fail('module-budget','Export enumeration allowance exceeded; no name was omitted',root);
      const id=pending.pop();if(exportSeen.has(id))continue;exportSeen.add(id);
      const record=records.get(id);
      for(const item of [...record.localExports,...record.indirectExports])if(id===root||item.exported!=='default')exportedNames.add(item.exported);
      pending.push(...record.stars.map(request=>target(id,request)));
    }
    namespaceExports.set(root,[...exportedNames].sort().flatMap(source=>{
      const binding=resolve(root,source);return binding&&binding!==ambiguous?[{source,...binding}]:[];
    }));
  }
  const available=namespaceExports.get(project.entry);
  const selected=(entries??available.map(e=>e.source)).map(source=>{
    const value=available.find(e=>e.source===source);if(!value)fail('module-export','Entry is not an unambiguous export: '+source,project.entry);return value;
  });
  const ids=[...seen],indices=new Map(ids.map((id,index)=>[id,index]));
  const names=['undefined','NaN','Infinity','Object','Reflect','Symbol','Map','Set','WeakMap','WeakSet',...libraries.globals],intern=new Map(names.map((name,index)=>[name,index]));
  const key=name=>{if(!intern.has(name)){intern.set(name,names.length);names.push(name);}return intern.get(name);};
  const code=[],functions=[],modules=[];
  for(const id of ids) {
    const f=fragments.get(id),base=code.length,functionBase=functions.length,map=f.program.names.map(key);
    const pc=value=>base+value+(value>=f.instantiateEnd?1:0);
    const emit=item=>{
      const c={...item};
      if(nameOperands.has(c.op)||c.op===54&&c.b>=2)c.a=map[c.a];
      if(pcOperands.has(c.op))c.a=pc(c.a);
      if(c.op===19){c.a+=functionBase;if(c.b)c.b=map[c.b-1]+1;}
      code.push(c);
    };
    for(let i=0;i<f.program.code.length;i++) {
      if(i===f.instantiateEnd)code.push({op:26,a:0,b:0,value:'v.Value.Undefined'});
      emit(f.program.code[i]);
    }
    functions.push(...f.program.functions.map(fn=>({...fn,entry:pc(fn.entry),parameters:fn.parameters.map(k=>map[k])})));
    modules.push({instantiate:base,evaluate:pc(f.instantiateEnd)});
  }
  const environment=id=>indices.get(id)+1;
  const imports=linkedImports.map(item=>({environment:environment(item.module),key:key(item.local),target_environment:environment(item.target.module),target_key:key(item.target.local)}));
  const namespaces=ids.map(id=>({environment:environment(id),key:key(namespaceBinding),exports:namespaceExports.get(id).map(item=>({name:key(item.source),target_environment:environment(item.module),target_key:key(item.local)}))}));
  const exports=selected.map((item,index)=>({source:item.source,key:index,environment:environment(item.module),binding_key:key(item.local),ink:'web_invoke',parameters:'List<Value>',result:'resumable project State'}));
  const evaluationOrder=order.map(id=>indices.get(id)),program={version:15,names,code,functions};
  const frontend={name:'@ink/raising-javascript-project',implementation_sha256:implementation,module_record_sha256:recordImplementation,intrinsics_profile:profile,link_budget:{max_steps:maxSteps,max_resolution_depth:256},modules:ids.map(id=>({id,input_identity:inputs.get(id).unit.identity,frontend:fragments.get(id).frontend}))};
  if(libraries.enabled){frontend.library_protocol=1;frontend.library_project_protocol=1;frontend.library_globals=libraries.globals.map(name=>({name,key:key(name)}));}
  const pair=(low,high)=>{
    if(![low,high].every(n=>Number.isInteger(n)&&n>=0&&n<=4294967295))fail('module-budget','Linked metadata exceeds the U32 field domain; no index was narrowed');
    return (BigInt(low)|(BigInt(high)<<32n)).toString();
  };
  const compact=(kind,items,encode)=>`p.${kind}_words([${items.flatMap(encode).join(',')}])`;
  const sharedExports=[],exportIndices=new Map();
  const namespaceLiteral='['+namespaces.map(item=>{
    const indices=item.exports.map(e=>{
      const key=[e.name,e.target_environment,e.target_key].join(':');
      if(!exportIndices.has(key)){
        if(sharedExports.length>=4294967295)fail('module-budget','Shared namespace table exceeds the U32 list capacity');
        exportIndices.set(key,sharedExports.length);sharedExports.push(e);
      }
      return exportIndices.get(key);
    });
    return `p.Namespace{environment:${item.environment},key:${item.key},exports:p.namespace_select(namespace_entries,[${indices}])}`;
  }).join(',')+']';
  const projectSource=`fn web_project()->p.Project{let namespace_entries=${compact('namespace_export',sharedExports,e=>[pair(e.name,e.target_environment),pair(e.target_key,0)])};return p.Project{program:web_program(),modules:${compact('module',modules,e=>pair(e.instantiate,e.evaluate))},imports:${compact('import',imports,e=>[pair(e.environment,e.key),pair(e.target_environment,e.target_key)])},namespaces:${namespaceLiteral},exports:${compact('export',exports,e=>pair(e.environment,e.binding_key))},order:[${evaluationOrder}]};}\n`;
  const normalWrappers=`fn web_start()->p.State{return p.${profile==='web-strict'?'start_web_strict':'start'}(web_project());}\nfn web_advance(state:p.State,budget:u32)->p.State{return p.advance(web_project(),state,budget);}\n`+
    'fn web_invoke(state:p.State,key:u32,arguments:List<v.Value>)->p.State{return p.invoke(web_project(),state,key,arguments);}\nfn web_read_export(state:p.State,key:u32)->p.State{return p.read_export(web_project(),state,key);}\nfn web_observe(state:p.State)->m.Observation{return p.observe(state);}\n';
  const libraryWrappers=libraries.enabled?`fn web_start()->project_library.State{return project_library.start(web_project(),${profile==='web-strict'},[${frontend.library_globals.map(item=>item.key)}]);}\n`+
    'fn web_register(state:project_library.State,key:u32,name:List<u32>,arity:u32)->Result<project_library.Allocated,completion.Failure>{return project_library.register(state,key,name,arity); }\n'+
    'fn web_expose(state:project_library.State,key:u32,value:v.Value)->Result<project_library.State,completion.Failure>{return project_library.expose(state,key,value); }\n'+
    'fn web_advance(state:project_library.State,budget:u32)->project_library.State{return project_library.advance(web_project(),state,budget); }\n'+
    'fn web_invoke(state:project_library.State,key:u32,arguments:List<v.Value>)->project_library.State{return project_library.invoke(web_project(),state,key,arguments); }\n'+
    'fn web_read_export(state:project_library.State,key:u32)->project_library.State{return project_library.read_export(web_project(),state,key); }\n'+
    'fn web_reply(state:project_library.State,ticket:Int,value:v.Value,throwing:Bool)->Result<project_library.State,completion.Failure>{return project_library.reply(state,ticket,value,throwing); }\n'+
    'fn web_callback(state:project_library.State,ticket:Int,callee:v.Value,receiver:v.Value,arguments:List<v.Value>)->Result<project_library.State,completion.Failure>{return project_library.callback(web_project(),state,ticket,callee,receiver,arguments); }\n'+
    'fn web_observe(state:project_library.State)->library.Observation{return project_library.observe(state); }\n':null;
  const wrapperSource=projectSource+(libraryWrappers??normalWrappers);
  return {...renderSemanticProgram({program,identity:digest({project:identity,entries:exports.map(e=>e.source),frontend}),exports,frontend,scope:'Synchronous JS module graph with live immutable imports, cached namespace objects/re-exports and instantiate-before-evaluate cycles. Full descriptor APIs, async/TLA, dynamic imports, synthetic/CJS hosts, full standard libraries and source correspondence remain open.',extraImports:[`import ${JSON.stringify(library)} as p;`,...(libraries.enabled?[`import ${JSON.stringify(runtimeFile('library-modules.ink'))} as project_library;`]:[])],wrapperSource}),linkage:{modules:ids.map((id,index)=>({id,...modules[index]})),imports,exports,namespaces,evaluation_order:evaluationOrder}};
}
