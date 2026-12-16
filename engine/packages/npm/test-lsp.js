import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { initSync } from './dist/lemma.js';
import { LspClient } from './dist/lsp-client.js';

initSync({ module: readFileSync(new URL('./dist/lemma_bg.wasm', import.meta.url)) });

const uri = 'file:///payroll.lemma';
const client = new LspClient();

function diagnostics() {
  return new Promise(resolve => {
    client.onDiagnostics((document, items) => {
      if (document === uri) resolve(items);
    });
  });
}

async function roundtrip() {
  await client.start();
  await client.initialize();

  const opened = diagnostics();
  client.didOpen(uri, 'lemma', 1, 'spec payroll\ndata hours:');
  const errors = await opened;
  assert.equal(errors.length, 1);
  assert.equal(errors[0].source, 'lemma');
  assert.equal(errors[0].severity, 1);
  assert.equal(errors[0].range.start.line, 1);

  const changed = diagnostics();
  client.didChange(uri, 2, 'spec payroll\ndata hours: number\nrule pay: hours * 20');
  assert.deepEqual(await changed, []);

  const completion = await client.completion(uri, 1, 'data hours: nu'.length);
  assert.equal(completion.isIncomplete, false);
  assert.deepEqual(completion.items.map(item => item.label), ['number']);

  const tokens = await client.semanticTokensFull(uri);
  assert.ok(tokens.data.length > 0);
  assert.equal(tokens.data.length % 5, 0);
}

let timer;
try {
  const timeout = new Promise((resolve, reject) => {
    timer = setTimeout(() => reject(new Error('LSP stream timed out')), 10_000);
  });
  await Promise.race([roundtrip(), timeout]);
  console.log('  ok  browser LSP diagnostics, edits, completion and semantic tokens');
} finally {
  clearTimeout(timer);
  client.stop();
}
