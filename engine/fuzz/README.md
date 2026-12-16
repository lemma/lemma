# Fuzzing Lemma

Run `nix develop` at the repository root, then `cargo fuzzing --seconds 300`. The parser receives half the time and the other four targets share the rest. The CI command `cargo precommit --coverage --fuzz` gives each target one minute.

| Target | Inputs |
|---|---|
| `fuzz_parser` | UTF-8 documents, fixture mutations, and dictionary tokens |
| `fuzz_expressions` | Nested numeric, measure, boolean and text expressions |
| `fuzz_literals` | Literal declarations |
| `fuzz_data_bindings` | Typed inputs, row data and rule selections |
| `fuzz_lists_uses` | List operations and composed specs |

Every source goes through the formatter and loader. The harness checks formatting idempotence. For every loaded spec, it tests a fixed instant and the start of the declaration when different. Successful plans produce a show document. Two independent evaluations must agree on errors or on the complete serialized response and formatted explanations.

The parser starts from curated inputs in `seeds/fuzz_parser` and workspace fixtures up to 32 KiB. New inputs go to `corpus/`. Inspect any crash, timeout or leak under `artifacts/` and reproduce it with the command printed by libFuzzer in the Nix shell.
