import {
  Engine, Lemma, init, initSync,
  type Diagnostic, type EvaluationOptions, type LemmaType, type Recommendation,
  type Book, type BookInstallResult, type Response, type Show, type SpecVersion,
} from '../dist/lemma.js';

import { LspClient } from '../dist/lsp-client.js';
import { serve, ServerConfig } from '../dist/lsp.js';

export async function completions(uri: string, text: string): Promise<string[]> {
  const client = new LspClient();
  await client.start(serve, ServerConfig);
  try {
    await client.initialize();
    client.didOpen(uri, 'lemma', 1, text);
    const result = await client.completion(uri, 0, 0);
    return result?.items.map(item => item.label) ?? [];
  } finally {
    client.stop();
  }
}

export async function browser(): Promise<Engine> {
  await init();
  return Lemma();
}

export async function local(module: WebAssembly.Module, code: string, data: EvaluationOptions['data']) {
  initSync({ module });
  const engine = new Engine();
  try {
    engine.load({ 'orders.lemma': code });
    engine.update(null, engine.format(code), 'orders.lemma');
    const catalog: Book[] = engine.specs();
    const version: SpecVersion = catalog[0].specs[0];
    const show: Show = engine.show(null, version.name, version.effective_from);
    const menu: LemmaType = show.properties.menu['x-lemma-type'];
    const consumers: string[] | undefined =
      show.$defs.LemmaRow_menu_item.properties.drink['x-lemma-needed-by-rules'];
    const response: Response = engine.evaluate({ spec: show.title, data, explain: true });
    const row = response.results.selected.row;
    const drink = row && response.rows?.[row.index].data.drink.result.text;
    const recommendations: Recommendation[] = engine.quality();
    const dependency: BookInstallResult = await engine.install('@iso/countries');
    engine.load([[dependency.id, dependency.source]]);
    const label: string = version.source.label;
    const end: number = version.source.end.column;
    return { menu, consumers, drink, recommendations, label, end };
  } finally {
    engine.free();
  }
}

export function location(error: Diagnostic) {
  if (error.source && 'attribute' in error.source) return error.source.attribute;
  return error.source?.file;
}
