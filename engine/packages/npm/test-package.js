import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { basename } from 'node:path';
import { pathToFileURL } from 'node:url';

// Resolve the built package by its public exports, including self-references.
const resolve = createRequire(new URL('./dist/package.json', import.meta.url)).resolve;
const name = '@lemmabase/lemma-engine';
const manifest = JSON.parse(readFileSync(new URL('./dist/package.json', import.meta.url), 'utf8'));
assert.equal(manifest.name, name);
for (const suffix of ['', '/iife', '/lsp', '/lsp-client']) {
  const declaration = resolve(name + suffix).replace(/\.js$/, '.d.ts');
  const filename = basename(declaration);
  assert.equal(manifest.files.find(file => file === filename), filename);
  assert.equal(readFileSync(declaration, 'utf8'), readFileSync(new URL(filename, import.meta.url), 'utf8'));
}
const entry = suffix => import(pathToFileURL(resolve(name + suffix)));
const { lemmaEngineEsbuildPlugin } = await entry('/esbuild');
let destination;
lemmaEngineEsbuildPlugin().setup({
  onResolve({ filter }, callback) {
    assert.equal(filter.test(name), true);
    assert.equal(filter.test(name + '/lsp'), false);
    destination = callback({ path: name }).path;
  },
});
assert.equal(destination, resolve(name + '/iife'));
const embedded = await entry('/iife');
const engine = await embedded.Lemma();
assert.equal(engine.constructor, (await entry('')).Engine);
engine.load('spec payroll\ndata hours: number\nrule pay: hours * 20');
assert.equal(engine.evaluate({ spec: 'payroll', effective: '2026', data: { now: '2026-03-15', hours: '7.5' } }).results.pay.number, '150');
engine.free();
assert.equal(typeof (await entry('/lsp')).serve, 'function');
assert.equal(typeof (await entry('/lsp-client')).LspClient, 'function');
assert.equal(typeof (await entry('/monaco')).registerLemmaLanguage, 'function');
console.log('  ok  npm exports, esbuild resolution and embedded Wasm evaluation');
