import {parseScript} from '@ink/web-syntax';
export {emitSemanticInk} from './semantic.mjs';
export {emitProjectInk} from './modules.mjs';
export const raise = (source, options = {}) => parseScript(source, {...options, dialect: 'javascript'});
