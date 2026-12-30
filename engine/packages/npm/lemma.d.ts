/// <reference lib="esnext.disposable" />
import type { InitOutput } from './lemma.bindings.js';
export { initSync } from './lemma.bindings.js';

export function init(): Promise<InitOutput>;
export function Lemma(): Promise<Engine>;

export class Engine {
  readonly version: string;
  load(sources: string | Record<string, string> | [string, string][]): void;
  update(book: string | null | undefined, code: string, attribute: string): void;
  format(code: string, attribute?: string | null): string;
  evaluate(options: EvaluationOptions): Response;
  run(options: EvaluationOptions): Response;
  specs(): Book[];
  source(book?: string | null, spec?: string | null, effective?: string | null): string;
  show(book: string | null | undefined, spec: string, effective?: string | null): Show;
  quality(): Recommendation[];
  /** Fetch and validate a book without loading it. */
  install(name: string): Promise<BookInstallResult>;
  free(): void;
  [Symbol.dispose](): void;
}

export type Input = string | bigint | boolean | Input[] | { [field: string]: Input };

export interface EvaluationOptions {
  spec: string;
  book?: string | null;
  effective?: string | null;
  rules?: string | string[] | null;
  /** `now` is the moment of the calculation. */
  data: { now: string; [field: string]: Input | undefined | null };
  explain?: boolean | null;
  /** Explain this many levels of rules. A step with `more` has steps that are left out: request its `path` in `rules`. */
  explain_levels?: number | null;
}

export interface BookInstallResult {
  source: string;
  id: string;
}

export interface Book {
  book?: string;
  specs: SpecVersion[];
}

/** One-based Unicode scalar coordinates. The end is exclusive. */
export interface SpecSource {
  label: string;
  start: { line: number; column: number };
  end: { line: number; column: number };
}

/** Declaration spellings that differ from lookup keys. Units are grouped by measure. */
export interface DeclaredNames {
  name?: string;
  data?: Record<string, string>;
  rules?: Record<string, string>;
  units?: Record<string, Record<string, string>>;
}

export interface SpecVersion {
  declared?: DeclaredNames;
  source: SpecSource;
  name: string;
  effective_from?: string;
  effective_to?: string;
  dependencies?: { name: string; book?: string; effective?: string }[];
}

export interface Span {
  file: string;
  start: number;
  end: number;
}

export interface SourceLocation {
  attribute: string;
  line: number;
  column: number;
  length: number;
}

export interface Recommendation {
  message: string;
  spec: string;
  book: string | null;
  effective_from: string | null;
  source: SourceLocation;
}

export interface Diagnostic {
  kind: 'parsing' | 'resource_limit' | 'registry' | 'missing_book' | 'request'
    | 'duplicate_spec' | 'validation' | 'cycle' | 'admission';
  message: string;
  source: (SourceLocation & { start: number }) | Span | null;
  suggestion: string | null;
  book: string | null;
  related_data: string | null;
  spec: string | null;
  related_spec: string | null;
  request_kind: 'invalid_request' | 'spec_not_found' | 'invalid_path' | 'invalid_value' | 'missing_row'
    | 'selection' | 'index_overflow' | 'layout_overflow' | 'allocation_refused' | 'duplicate_key' | 'intake' | null;
  registry_kind: 'not_found' | 'unauthorized' | 'network_error' | 'server_error' | 'other' | null;
  limit_name: string | null;
  limit_value: string | null;
  actual_value: string | null;
  index?: number;
  path?: string;
  first?: Span;
  sources?: Span[];
  rules?: string[];
  data?: string[];
}

export type LemmaType =
  | { kind: 'list'; element: LemmaType; key?: { fields: string[] } }
  | { kind: 'measure' | 'measure range'; decomposition: Record<string, number>;
      units: { name: string; decomposition: Record<string, number> }[] }
  | { kind: 'instance' | 'violation' | 'boolean' | 'number' | 'number range'
      | 'ratio' | 'ratio range' | 'text' | 'date' | 'date range' | 'time' | 'time range' };

export interface InputSchema {
  type: 'object';
  title: string;
  description?: string;
  required: string[];
  additionalProperties: boolean;
  propertyNames?: { enum: string[] };
  properties: Record<string, {
    'x-lemma-type': LemmaType;
    'x-lemma-path': { uses: string; spec: string }[];
    'x-lemma-needed-by-rules'?: string[];
    'x-lemma-bounds'?: { command: string; value: string; exclusive: boolean }[];
    description?: string;
    [keyword: string]: unknown;
  }>;
}

export interface Show extends InputSchema {
  $schema: 'https://json-schema.org/draft/2020-12/schema';
  $defs: Record<string, InputSchema>;
  'x-lemma-effective-from': string | null;
  'x-lemma-effective-to': string | null;
  /** The rules that need each row field, by the name of its definition in `$defs`. */
  'x-lemma-row-field-needed-by-rules'?: Record<string, Record<string, string[]>>;
  'x-lemma-rules': Record<string, {
    path: string[];
    type: LemmaType;
    depends_on_rules: string[];
    branches: { condition?: Expression; result: Expression }[];
  }>;
}

export interface Expression {
  type: string;
  [field: string]: unknown;
}

export interface Rational {
  negative: boolean;
  numerator: string;
  denominator: string;
}

export type Value =
  | { type: 'boolean'; value: boolean }
  | { type: 'text'; value: string }
  | { type: 'number' | 'ratio'; value: Rational }
  | { type: 'amount'; value: [Rational, [Span, number][]] }
  | { type: 'range'; value: [Value, Value] }
  | { type: 'list' | 'keyed'; value: { len: number } }
  | { type: 'instance' };

export interface Violation {
  path: string;
  positions: number[];
  requirement: 'Present' | 'Shape' | 'DivisorNotZero' | 'StepPositive' | 'InsideDomain'
    | 'WithinExactLimit' | 'PrecisionEnough' | 'ScalePositive' | 'ListNotEmpty'
    | 'EmptyAverage' | 'CountWhole' | 'Match' | 'KeyContainsValue' | 'KeysDistinct'
    | 'Lower' | 'Upper' | 'Minimum' | 'Maximum' | 'Length' | 'Options' | 'Stated';
  message: string | null;
}

export interface ExplanationStep {
  pipeline: { input: string; commands: { op: string; stage: string }[] } | null;
  body: string | null;
  path: string;
  synthetic: boolean;
  member: string | null;
  op: string;
  expression: string;
  value: Value | null;
  formatted: string | null;
  violations: Violation[];
  book: string | null;
  spec: string;
  effective_from: string | null;
  instance: string;
  positions: number[];
  origins: [string, Span][];
  reads: number[];
  /** The explanation stops at this rule. */
  more?: true;
}

export interface Explanation {
  type: 'rule';
  name: string;
  result: string | null;
  graph: { row_keys: Record<string, number[]>; body: string; steps: ExplanationStep[] };
  causes: { condition: string; value: string }[];
}

export interface ResultValue {
  result: string | null;
  value?: Value;
  violations?: Violation[];
  boolean?: boolean;
  text?: string;
  number?: string | null;
  date?: string | null;
  time?: string | null;
  /** The unit that the spec asks for. `result` has another unit when this one has no size. */
  preferred_unit?: string;
  measure?: Record<string, Rational>;
  ratio?: Record<string, Rational>;
  row?: { instance: string; spec: string; index: number };
  spec?: { instance: string; spec: string };
  list?: ResultValue[];
}

export interface RuleResult extends ResultValue {
  vetoed: boolean;
  rule_type?: string;
  violations: Violation[];
  /** Data without which the rule never has a value. Null: no data gives it a value. */
  required: string[] | null;
  /** Data without a value that can still give the rule a value. */
  open: string[];
  open_options?: Record<string, (string | boolean)[]>;
  explanation?: Explanation;
}

export interface Response {
  spec: string;
  effective: string;
  spec_effective_from?: string;
  spec_effective_to?: string;
  results: Record<string, RuleResult>;
  rows?: {
    spec: string;
    book?: string;
    effective: string;
    data: Record<string, { result: ResultValue }>;
    rules: Record<string, { result: ResultValue }>;
  }[];
}
