import test from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import * as api from '../index.mjs';
test('public package source and dependency boundary',()=>{const unit=api.raise("export function f(){return 1+2;}",{filename:'public-example.javascript'});assert.equal(unit.dialect,"javascript");assert.equal(unit.source,"export function f(){return 1+2;}");});
