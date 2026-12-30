# Lemma CLI

Install the evaluator, language server, HTTP and MCP servers and OpenAPI tools together.

```bash
cargo install lemma
```

## Evaluate a specification

Save this as `tax.lemma` in an empty directory.

```lemma
spec tax

data income: number

rule net:
  income * 80%
```

Run these commands from that directory. With an income of 100, `net` is 80.

```bash
lemma evaluate tax now=2026-03-15 income=100
lemma evaluate tax now=2026-03-15 income=100 --rules=net --explain
lemma evaluate tax now=2026-03-15 income=100 --json
lemma show tax --json
lemma specs
```

Use `lemma show tax --json` for the input schema. Use `lemma evaluate tax now=2026-03-15 income=100 --json` for the result.

## Test a specification

Save this as `tax_tests.lemma` next to `tax.lemma`.

```text
test spec tax_tests

uses salary: tax
  -> with income: 100

test net_income:
  salary.net is 80
```

Run `lemma test` from that directory. Use `lemma test tax_tests --json` to run just this suite and read its results in CI. The command fails if no tests run or any assertion fails.

## Serve a directory

Run one server per process. The language server communicates over standard input and output.

```bash
lemma server --path . --port 8012
lemma mcp --path .
lemma lsp
```

Use `lemma --help` to list commands and `lemma evaluate --help` for evaluation options.

## Documentation

- CLI reference: <https://github.com/lemma/lemma/blob/main/cli/documentation/reference/cli.md>
- Learn guide: <https://github.com/lemma/lemma/blob/main/cli/documentation/learn/readme.md>
- API docs (engine): <https://docs.rs/lemma-engine>
- Examples: <https://github.com/lemma/lemma/tree/main/cli/documentation/mcp/examples>

## License

Apache 2.0
