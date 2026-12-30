import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { initSync } from './dist/lemma.js';
import { registerLspProviders } from './dist/monaco.js';
import { LspClient } from './dist/lsp-client.js';

initSync({ module: readFileSync(new URL('./dist/lemma_bg.wasm', import.meta.url)) });

const uri = 'file:///payroll.lemma';
let provider;
let markers;
const monaco = {
  Uri: { parse: value => new URL(value) },
  Range: class {
    constructor(startLineNumber, startColumn, endLineNumber, endColumn) {
      Object.assign(this, { startLineNumber, startColumn, endLineNumber, endColumn });
    }
  },
  MarkerSeverity: { Error: 8 },
  editor: { setModelMarkers(model, owner, items) {
    assert.equal(owner, 'lemma-lsp');
    assert.equal(model.uri.toString(), uri);
    markers = items;
  } },
  languages: {
    registerCodeActionProvider(language, actions) {
      assert.equal(language, 'lemma');
      provider = actions;
    },
    registerDocumentSemanticTokensProvider() {},
    registerCompletionItemProvider() {},
    registerDocumentFormattingEditProvider() {},
  },
};
const client = new LspClient(monaco);
registerLspProviders(monaco, client);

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

  const typo = diagnostics();
  const source = 'spec payroll\ndata hours: number\nrule pay: hourz * 20';
  client.didChange(uri, 3, source);
  const [issue] = await typo;
  assert.equal(issue.code, 'unknown_property');
  assert.equal(issue.data.version, 3);
  const [fix] = await client.codeActions(uri, issue.range, [issue]);
  assert.equal(fix.kind, 'quickfix');
  const [change] = fix.edit.documentChanges;
  assert.deepEqual(change.textDocument, { uri, version: 3 });
  assert.deepEqual(change.edits, [{ range: issue.range, newText: 'hours' }]);
  const model = { uri: new URL(uri), getVersionId: () => 3, isDisposed: () => false };
  client.setMonacoMarkers(model, [issue]);
  assert.equal(markers[0].code, issue.code);
  assert.equal(markers[0].startColumn, 11);
  const available = await provider.provideCodeActions(model, markers[0], {}, { isCancellationRequested: false });
  const [edit] = available.actions[0].edit.edits;
  assert.equal(edit.resource.toString(), uri);
  assert.equal(edit.versionId, 3);
  assert.equal(edit.textEdit.text, 'hours');
  assert.deepEqual(edit.textEdit.range, new monaco.Range(3, 11, 3, 16));

  const corrected = diagnostics();
  client.didChange(uri, 4, source.replace('hourz', change.edits[0].newText));
  assert.deepEqual(await corrected, []);
  const duplicate = diagnostics();
  client.didOpen('file:///accounts.lemma', 'lemma', 1, 'spec payroll\ndata salary: number');
  const [conflict] = await duplicate;
  client.setMonacoMarkers(model, [conflict]);
  assert.equal(markers[0].code, 'duplicate_spec');
  const [related] = markers[0].relatedInformation;
  assert.equal(related.resource.toString(), 'file:///accounts.lemma');
  assert.equal(related.startLineNumber, 1);
  assert.equal(related.message, 'First declaration');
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
