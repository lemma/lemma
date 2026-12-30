/**
 * JSON-RPC client for the in-process Lemma language server.
 */

import type { serve, ServerConfig } from './lsp.js';

export interface LspDiagnostic {
  range: { start: { line: number; character: number }; end: { line: number; character: number } };
  message: string;
  severity?: number;
  source?: string;
  code?: string;
  data?: { details?: Record<string, unknown>; label?: string; help?: string; version: number | null };
  relatedInformation?: Array<{ location: { uri: string; range: LspDiagnostic['range'] }; message: string }>;
}

export interface LspCodeAction {
  title: string;
  kind: 'quickfix';
  diagnostics: LspDiagnostic[];
  edit: { documentChanges: Array<{
    textDocument: { uri: string; version: number | null };
    edits: Array<{ range: LspDiagnostic['range']; newText: string }>;
  }> };
}

export interface LspCompletion {
  label: string;
  detail?: string;
  kind?: number;
  insertText?: string;
  documentation?: string | { kind: string; value: string };
  textEdit?: { range: LspDiagnostic['range']; newText: string };
}

export class LspClient {
  constructor(monacoInstance?: unknown);

  /** Launch the LSP server. Optional serve/ServerConfig override for testing. */
  start(serveFn?: typeof serve, ServerConfigCls?: typeof ServerConfig): Promise<void>;
  start<T>(
    serveFn: (config: T) => Promise<void>,
    ServerConfigCls: new (input: AsyncIterableIterator<Uint8Array>, output: WritableStream<Uint8Array>) => T,
  ): Promise<void>;

  initialize(): Promise<void>;
  didOpen(uri: string, languageId: string, version: number, text: string): void;
  didChange(uri: string, version: number, text: string): void;
  didClose(uri: string): void;
  formatting(uri: string, tabSize: number, insertSpaces: boolean): Promise<unknown>;
  semanticTokensFull(uri: string): Promise<{ data: number[] } | null>;
  completion(uri: string, line: number, character: number): Promise<{ isIncomplete: boolean; items: LspCompletion[] } | null>;
  codeActions(uri: string, range: LspDiagnostic['range'], diagnostics?: LspDiagnostic[]): Promise<LspCodeAction[]>;
  onDiagnostics(callback: (uri: string, diagnostics: LspDiagnostic[], version?: number) => void): void;
  sendRequest(method: string, params: unknown): Promise<unknown>;
  sendNotification(method: string, params: unknown): void;
  stop(): void;
  setMonacoMarkers(model: unknown, diagnostics: LspDiagnostic[]): void;
}
