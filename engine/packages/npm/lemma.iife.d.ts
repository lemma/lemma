import type { InitOutput, SyncInitInput } from './lemma.bindings.js';
export * from './lemma.js';
export function initSync(module?: { module: SyncInitInput } | SyncInitInput): InitOutput;
