---
nav_title: Lemma CLI
nav_order: 20
---

# Lemma CLI

See [Installation](../installation.md) for install options.

## Reading errors

The CLI prints engine errors on stderr. The code in brackets identifies the problem. For instance, `[unknown_property]` means a reference names a property the spec does not declare. Open the file at the line and column shown, both counted from 1. The underline marks the reference. If there is a close match, the CLI suggests the declared name.

A duplicate declaration has one report showing both locations. For Lemma inside Markdown, `lemma format` uses the line numbers of the Markdown file. Redirected diagnostics keep the underlines without terminal colors. Set `NO_COLOR=1` to turn colors off in a terminal.

With `--json`, read the `diagnostics` array on standard output when a command fails. Each entry has a `code` and a `message`. Use `help` for advice when present.

| Code | What to check |
| --- | --- |
| `invalid_argument` | Check the argument or input named in `details.path`. A misspelt flag can have a correction in `help`. |
| `unknown_input`, `unknown_rule` | Check the name in `details.path`. If Lemma finds one close match, `details.suggestion` gives its name. |
| `command_error` | Read `message` for the operation that failed, such as reading a file. |

For source errors, `source` identifies the location in the document. Use `related` to find other relevant declarations and `suggestions` for edits. An argument or document label can be wrong without a location in the source.

## Commands

### `lemma test`

Run [test specs](readme.md#test-spec-and-test) from a local workspace or a single file.

```bash
lemma test
lemma test shipping_tests
lemma test --path rates/shipping.lemma --json
```

The optional name selects every matching suite across books. Each declared version runs once with empty input. Its effective start determines both version selection and `now`. An undated suite starts at 0001-01-01 UTC. Date the suite to test a particular instant. Installed books provide dependencies, and their tests are excluded.

The command reports each assertion with its source location and explains failures. It continues after a failed assertion. The exit code is zero only when at least one assertion ran and all passed. An invalid workspace or an empty selection fails the command.

`--json` writes `passed` and `failed` counts, a `tests` array and a `diagnostics` array for command errors. When assertions fail, their failures appear in `tests` and `diagnostics` stays empty. Each passing test has `failure: null`. A failure contains an explanation and the ordered violations. A false result has an empty list of violations.

### `lemma evaluate`: evaluate a spec

```bash
lemma evaluate [[book] spec] [-] [name=value ...] [--path PATH] [--rules=RULES] [options]
```

**Syntax:**
- Positionals: optional book qualifier (e.g. `@iso/countries`), then spec name (see `lemma evaluate --help`)
- `now=<datetime>` sets the moment of the calculation. You can also supply `now` in JSON. If you omit it, the CLI uses the current UTC time. Interactive mode prints that time as `now=...` on stderr so you can repeat the calculation.
- `-`: read a JSON data object from stdin (`cat order.json | lemma evaluate pricing - now=2026-03-15`). Strings, booleans, single-unit maps (`{"weight": {"kilogram": "12"}}`), arrays. A list is one key holding an array that replaces every source row: strings for a value list (`{"fares": ["89 eur", "120 eur"]}`), objects keyed by row data names for an instance list (`{"staff": [{"name": "Ada", "salary": "9000 eur"}]}`). `null` omits a key; a `null` list item is an error (`fares.2: Expected a list item.`). JSON numbers are rejected (use `"84"` for the number 84). Combines with `name=value`; a key given in both (case-insensitive) is an error. With `-i`, bound keys are skipped in prompts. Without `-`, stdin is not read.
- `spec --rules=rule`: evaluate one rule. Omit `--rules` to evaluate all rules. Each name in the selection must be non-empty.
- `spec --rules=rule1,rule2`: evaluate specific rules (comma-separated)
- No arguments with `-i`: interactive mode

**Options:**
- `--path <path>`: workspace directory or `.lemma` file (default: current directory)
- `--rules <rules>`: comma-separated `x-lemma-rules` keys of `lemma show --json` (omit to evaluate this spec's outputs). A rule of a used spec or a list row has a path, such as `staff.2.salary`
- `--json`: output results as JSON (default: human-readable table). Each rule reports its current `violations`, and which data matters to it. `required` lists the data without which the rule never has a value, whatever else is supplied; it is the same for every request, and `null` when no data gives the rule a value. `open` lists the data without a value that can still matter to the rule, including data that only a later branch reads. No other data without a value can give the rule a value. It can hold data that turns out not to help, such as `x` in `x / i` when `i` is 0. If `open` is empty and there is no value, there never is one with this data. `open_options` lists the available choices for the open data. Interactive prompts start with the open data that blocks the current result. An amount or a ratio also has its value in each of its units (`measure`, `ratio`) and the unit the spec asks for (`preferred_unit`). Use `lemma show` for types, filled values and suggestions.
- `-x, --explain`: include explanation trees (human: reasoning tables per rule; JSON: per-rule `explanation` objects matching [`api.v1.json`](../../../engine/schemas/api.v1.json)). Unbound inputs appear in those tables when a rule still awaits input (`MissingData` veto). JSON carries the `required` and `open` data of each rule.
- `--explain-levels <levels>`: with `--explain`, stop after this number of levels of rules. A rule marked `(more)` (JSON: `"more": true`) has steps that are left out. Explain it with its path in `--rules`
- `-i, --interactive`: guided spec/rule/data selection. Instance lists used by the selected rules are prompted: keep declared rows or enter new ones, then add rows and fill only the fields evaluation still needs. Nested lists on a new row are prompted the same way. Stdin/`name=value` keys stay bound.
- `--effective <datetime>`: evaluate at effective datetime (e.g. `2025`, `2025-03`, `2025-03-04`, or ISO 8601). Date-only forms are the UTC midnight start of that period (`2025` → `2025-01-01T00:00:00Z`)

**Examples:**

```bash
lemma evaluate pricing now=2026-03-15
lemma evaluate pricing now=2026-03-15 --rules=total,tax
lemma evaluate --path ./policies nl/tax/net_salary now=2026-03-15 --rules=net_salary -x
lemma evaluate pricing now=2026-03-15 quantity=10 is_vip=true
cat order.json | lemma evaluate pricing - now=2026-03-15
lemma evaluate pricing now=2026-03-15 --json
lemma evaluate pricing now=2026-03-15 -x
lemma evaluate payroll now=2026-03-15 -x --explain-levels 1
lemma evaluate payroll now=2026-03-15 -x --rules=staff.2.salary
lemma evaluate pricing now=2026-03-15 --effective 2025-01-01
lemma evaluate -i
lemma evaluate '@iso/countries' alpha2 now=2026-03-15
```

### `lemma show`: declared data catalog and rules

Shows declared data slots with types and constraints (minimum, maximum, units, precision, options), filled values, suggestions, import path, and this spec's rule graph (`ShowRule`: type, path, branches, depends_on_rules as `input_key`). Lemma source text is available via `Engine::source` (API) only.

With `--json`, the output is a [JSON Schema](https://json-schema.org/draft/2020-12) (Draft 2020-12) for the inputs needed to evaluate the full spec. For partial HTTP evaluations, validate the request against the POST schema in `/openapi.json`. Only `now` is mandatory at the top level. Each result lists unresolved inputs in `open`. `title` is the spec name, `description` its commentary, `properties` one entry per input (an empty `x-lemma-needed-by-rules` means that no rule needs it), `required` the inputs a rule needs that have no value, and `$defs` the row schemas of instance lists (`LemmaRow_*`). Each property states its JSON shape with standard keywords: `type`, `enum` for an inline options set, `minLength` / `maxLength`, `format` (`time` on time inputs; date inputs are `oneOf` `date` | `date-time`), `description` for help, `default` for a value the spec sets, `examples` for a `-> suggest` hint, and `items` / `maxItems` for lists. Number, ratio and range literals are plain strings without a pattern; an amount has a `pattern` with its units. The engine still validates them on `evaluate`. Lemma metadata sits under `x-lemma-*`: per property `x-lemma-type` (the type without what standard keywords state), `x-lemma-path`, `x-lemma-needed-by-rules`, `x-lemma-bounds` (its `minimum`, `maximum`, `precision` and other limits as `command`, `value` and `exclusive`; left out when versions have different limits), and `x-lemma-row-field-needed-by-rules` for the fields of list rows; per document `x-lemma-effective-from` / `-to` (the shown version only; `lemma specs` lists all versions) and `x-lemma-rules`.

`lemma show` lists the data declared in a spec and identifies the inputs its rules need. A property bound by `uses -> with` is sealed. Lemma rejects attempts to supply it again during evaluation.

For a list declared in the spec, each item in `list` contains the `fields` set by that row, in source order. If a row field refers to data, as in `income: income`, the list has no fixed value. You can supply an unbound field by its path, such as `staff.2.salary`, or supply the whole list.

In the JSON schema, `x-lemma-needed-by-rules` names the rules that need each property. For list rows, look up the row schema name (`LemmaRow_*`) and then the field in `x-lemma-row-field-needed-by-rules`. This keeps the row schemas in `$defs` reusable across specs.

To see which inputs could still affect a particular calculation, run `lemma evaluate --json` and read `results.*.open`.

```bash
lemma show [[book] spec] [--path PATH] [--effective <datetime>] [--json]
```

**Options:**
- `[book]`: optional book qualifier (e.g. `@iso/countries`)
- `[spec]`: spec name (omit when workspace has a single spec)
- `--path <path>`: workspace directory or `.lemma` file (default: current directory)
- `--effective <datetime>`: effective datetime for temporal specs
- `--json`: output as JSON (default: human-readable table)

**Examples:**

```bash
lemma show pricing
lemma show --path ./policies net_salary
lemma show --path tax.lemma calculator
lemma show '@iso/countries' alpha2
lemma show pricing --json
```

### `lemma specs`: loaded specs by book

Prints local specs (the unnamed workspace and any local `book` sections), one temporal version per line. Each version is followed by its `uses` targets, indented. Named local books are headers with indented rows. Dependency books (`lemma`, `lemma_deps`) are omitted.

`lemma specs --all` prints every loaded book as a catalog: no nested uses. Same windows as `lemma show` (`2025-01-01...2026-01-01` when both bounds exist, `2026-01-01` when only the start is set, `...2027` when an undated spec has a successor, or the name alone when undated with no end). Several versions of one spec are several lines.

```bash
lemma specs [--path PATH] [--json] [--all]
```

**Options:**
- `--path <path>`: workspace directory or `.lemma` file (default: current directory)
- `--json`: output `Engine::specs()` JSON filtered the same way as the text view: array of `Book` (`book`, `specs`) where each spec is a `SpecVersion` (`name`, optional `effective_from` / `effective_to`, optional `dependencies`). The optional `declared` object records spellings that differ from the lowercase lookup keys. It can contain `name`, `data`, `rules` and `units` grouped by measure. For example, `declared.units.energy.kwh` gives `kWh` when the author declared that spelling. `--all` includes lemma and lemma_deps.
- `-a, --all`: every loaded book; text omits nested uses

**Examples:**

```bash
lemma specs
lemma specs --path ./project
lemma specs --json
lemma specs --all
```

### `lemma install`: install books from LemmaBase

Resolves `@...` references and downloads books from LemmaBase into `lemma_deps/`.

```bash
lemma install [--path PATH] --all
lemma install [--path PATH] <book> -f
```

**Options:**
- `--path <path>`: workspace directory or `.lemma` file (default: current directory)
- `-a, --all`: install all `@...` references in the workspace
- `-f, --force`: overwrite existing books when content has changed on LemmaBase

### `lemma format`: format .lemma files and ```lemma fences

```bash
lemma format [paths...] [--check] [--stdout]
```

Formats `.lemma` sources and rewrites `` ```lemma `` fence bodies inside `.md` / `.txt` (`` ```lemma-skip `` is left alone). Walks directories recursively and respects `.gitignore`. Expressions are kept within 56 columns, indent included: a longer line wraps at an operator (`->`, arithmetic, comparison, `in`, `and`, `or`), with the operator at the start of the next line.

**Options:**
- `--check`: check formatting without modifying (exit 1 if any file would change)
- `--stdout`: write formatted output to stdout

### `lemma server`: start HTTP server

```bash
lemma server [--path PATH] [--host <host>] [-p <port>] [--watch] [--explain] [--eval-timeout SECONDS] [--max-request-bytes BYTES] [--cors]
```

**Options:**
- `--path <path>`: workspace directory or `.lemma` file (default: current directory)
- `--host <host>`: bind address (default: `127.0.0.1`)
- `-p, --port <port>`: port (default: `8012`)
- `--watch`: live-reload on `.lemma` file changes
- `--explain`: enable explanation generation (clients send `x-explain` header, and `x-explain-levels: 1` to stop after one level of rules; JSON shape [`api.v1.json`](../../../engine/schemas/api.v1.json))
- `--eval-timeout <second>`: wall-clock timeout for a single evaluation request (default: `10`)
- `--max-request-bytes <bytes>`: largest request body (default: `10485760`, 10 MB)
- `--cors`: allow cross-origin browser requests from any origin (off by default)

SIGINT/SIGTERM stop accepting new connections, drain in-flight requests up to `--eval-timeout`, then exit 0.

**Routes:**

| Method | Route | Description |
|--------|-------|-------------|
| GET | `/` | Loaded specs (`lemma specs --all --json`) |
| GET | `/{spec}` | Show spec interface: the evaluation-data JSON Schema of `lemma show --json` |
| POST | `/{spec}` | Evaluate (data as JSON or form body; lists only in a JSON body). `?rules=a,b` limits which rules to evaluate |
| GET | `/openapi.json` | OpenAPI 3.1 specification |
| GET | `/docs` | Interactive API documentation (Scalar) |
| GET | `/health` | Health check |

Read the HTTP status from the response and each problem from its `diagnostics` array. The schemas are in `/openapi.json`.

| Problem | Status | Code | `details.path` |
| --- | --- | --- | --- |
| Missing calculation date | 400 | `invalid_argument` | `now` |
| Invalid explanation depth | 400 | `invalid_argument` | `x-explain-levels` |
| Unknown rule | 400 | `unknown_rule` | Requested rule name |
| Request body too large | 413 | `http_error` | `body` |
| Unsupported content type | 415 | `http_error` | `Content-Type` |
| Evaluation timed out | 503 | `http_error` | `null` |

An unknown spec returns 404 with `unknown_spec`. Read the requested name from `details.spec`.

**Example:**

```bash
lemma server --path ./policies --watch

curl http://localhost:8012/pricing

curl -X POST http://localhost:8012/pricing \
  -H "Content-Type: application/json" \
  -d '{"now": "2026-03-15T12:00:00Z", "quantity": "10", "is_member": true}'

curl -X POST http://localhost:8012/payroll \
  -H "Content-Type: application/json" \
  -d '{"now": "2026-03-15T12:00:00Z", "staff": [{"name": "Ada", "salary": "9000 eur"}, {"name": "Grace", "salary": "9500 eur"}]}'
```

### `lemma lsp`: start language server

Starts the Language Server Protocol server over stdio for editor integration (diagnostics, completion, go to definition, formatting, semantic tokens). The VS Code/Cursor and Zed extensions invoke this automatically; a globally installed `lemma` CLI is the only requirement.

For navigation into `uses lemma units`, the language server writes a copy of the embedded source to `lemma/<version>/units.lemma` under your operating system’s user cache directory. All projects using that version share the copy. Editing or deleting it has no effect on evaluation. If the cache is unavailable, the editor cannot jump to the built-in units.

The editor shows one error for a duplicate declaration. Follow the related location to the first declaration. When Lemma suggests a replacement, use the editor's quick fix to apply it. The language server checks the current document and includes its version in the edit.

Workspace file discovery uses the same policy as `lemma specs` / `lemma evaluate`: project `.gitignore` rules, plus always loading `<workdir>/lemma_deps/**/*.lemma`. The CLI injects that discovery and a filesystem watch into the LSP. The watch covers discovered workspace `.lemma` files and `lemma_deps/` only (not a recursive whole-tree watch), so disk changes such as `lemma install` update diagnostics without hanging on large build directories. Editor open/change/save/close remain the primary sync path for buffers.

```bash
lemma lsp
```

### `lemma mcp`: start MCP server

Start the MCP server so AI assistants can work with workspace specs. Default transport is stdio. Pass `--http` for Streamable HTTP (`POST /mcp`). Full setup guide: [MCP](../tools/mcp.md).

```bash
lemma mcp [--path PATH] [--write] [--request-timeout SECONDS] [--max-request-bytes BYTES]
lemma mcp --http [--path PATH] [--write] [--request-timeout SECONDS] [--max-request-bytes BYTES] [--host HOST] [--port PORT] [--cors]
```

**Options:**
- `--path <path>`: workspace directory or `.lemma` file (default: current directory)
- `--write`: enable write tools (read-only by default)
- `--request-timeout <seconds>`: wall-clock timeout for a single request (default: `10`)
- `--max-request-bytes <bytes>`: largest request, a line on stdin or a body with `--http` (default: `10485760`, 10 MB)
- `--http`: Streamable HTTP instead of stdio
- `--host <host>`: bind address when using `--http` (default: `127.0.0.1`)
- `--port <port>`: listen port when using `--http` (default: `8013`; `lemma server` uses `8012`)
- `--cors`: permissive CORS when using `--http` (off by default)

HTTP MCP has no built-in authentication or TLS. It binds to localhost by default; for non-localhost bind, put it behind a reverse proxy that terminates TLS and enforces access control.
## Workspace

A workspace is a directory containing `.lemma` files. Commands that load specs use `--path` to select the workspace (default: current directory). Every `.lemma` file is loaded recursively from that directory, plus any books in `lemma_deps/`.

```
policies/
  pricing.lemma
  shipping.lemma
  tax.lemma
```

## Limits

These are all the limits that Lemma has. There is no limit on the number of rows in a list, on nesting in a spec, or on the length of text.

**In a spec**

| What | Limit |
|------|-------|
| Name of a book, spec, data, rule, unit or import | 256 characters |
| Number literal | 32,768 bits for the numerator and for the denominator, the same as a calculated number: up to 9,864 digits ([numeric precision](../learn/precision.md#limits)) |
| Unit exponent | 1,024, in a unit expression and in a measure derived from others |
| Date | `0001-01-01T00:00:00Z` through `9999-12-30T22:00:00.999999Z`, timezone offset up to 23:59 |
| One source file | 4 GB |
| Source files, specs, and expressions in the calculation | each below 2³² (4,294,967,296), on every machine |

**During evaluation**

| What | Limit |
|------|-------|
| Number in evaluation data | the same as a number literal |
| Nesting of evaluation data | 127 lists and objects inside each other, because it is read as JSON |
| Calculated number | 32,768 bits for the numerator and for the denominator. A larger result is a violation |
| Memory | a request that needs more than the machine has stops without an answer |

**Servers**

| What | Limit |
|------|-------|
| `lemma server`: one evaluation | 10 seconds (`--eval-timeout`) |
| `lemma server`: request body | 10 MB (`--max-request-bytes`) |
| `lemma mcp`: one request | 10 seconds (`--request-timeout`) |
| `lemma mcp`: request line on stdin, or body with `--http` | 10 MB (`--max-request-bytes`) |
| `lemma install`: one download from LemmaBase | 30 seconds |

## API Defaults

**Effective datetime**: when no `--effective` flag or `Accept-Datetime` header is provided, the engine uses the current instant to select the temporal version of the root spec.

**Moment of the calculation**. HTTP requests and SDK calls require `now`. The CLI, the forms in `/docs` and MCP `evaluate` use the current UTC time if you omit it.

**Accept-Datetime (HTTP)**: clients send `Accept-Datetime` with the same formats as `--effective`: `YYYY`, `YYYY-MM`, `YYYY-MM-DD`, or an ISO 8601 datetime. Date-only forms resolve to the UTC midnight start of that period (a precise evaluation instant). Empty or omitted → now. Invalid values are a bad request. Responses include `Vary: Accept-Datetime`. When the resolved spec row has an `effective_from`, the server also sets `Memento-Datetime` to that instant.

**Explanations**: disabled by default in CLI (`lemma evaluate`), HTTP, and SDKs. Use `--explain` (CLI and server) + `x-explain` (HTTP client), or `explain: true` (SDK) to opt in. To shorten a long explanation, limit its levels of rules with `--explain-levels`, `x-explain-levels` or `explain_levels`, and request the `path` of a step with `more` in `rules` to continue from there, with the same data and the same `now`. MCP `evaluate`/`evaluate` always return formatted ASCII explanation trees (no `explain` arg, no opt-out) plus a `Missing data` block when inputs are unbound. Evaluate JSON (CLI `--json`, HTTP, SDKs) has no top-level `data` array: each rule has its own `required` and `open` data; types and suggestions come from `lemma show` / MCP `show`. When explanations are enabled on JSON surfaces, each `results.<rule>.explanation` is a root rule node (`"type":"rule"`, `"name"`, `"result"`, `"body"`, optional `"causes"` / `"children"`, plus a `"rules"` table of reachable narrated rules) per [`api.v1.json`](../../../engine/schemas/api.v1.json). Nested rule uses are `"type":"rule_ref"` (`id` into `rules`); bound data `"type":"data"`; unused cause paths `"type":"data_unused"`; list reads may include `"type":"row"` and `"type":"filter"`.

## See Also

- [Learn guide](../learn/readme.md)
- [Installation](../installation.md)
- [Language reference](readme.md)
- [API schema](../../../engine/schemas/api.v1.json) (Show, Response, specs, errors, `RuleResult.explanation` / `ExplanationNode`)
- [LemmaBase](registry.md)
- [Engine test coverage](coverage/engine.md)
- [CLI test coverage](coverage/cli.md)
- [CLI benchmarks](benchmarks/cli.md)
- [Logistics benchmarks](benchmarks/logistics.md)
- [Core benchmarks](benchmarks/core.md)
