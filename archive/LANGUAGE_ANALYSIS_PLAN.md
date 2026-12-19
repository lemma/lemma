# Read-only analysis of a validated Lemma plan

Expose a borrowed view of the program that Lemma 0.12 prepares for evaluation. A Rust caller should be able to trace a rule to its writable inputs, inspect its branches and constraints, and evaluate exact inputs on the same plan.

The implementation stays in the compiler and runtime. Preserve existing syntax, evaluation behaviour and the verification boundary.

## Acceptance fixture for the engine

Use this source in a compiler-feature integration test in `engine/tests/analysis.rs`. Select pricing at 2026-01-01. Quantity admits fractions.

```lemma
spec pricing 2026-01-01

data quantity: number
  -> minimum 1
  -> maximum 100

rule discount:
  0%
  unless quantity >= 10 then 10%
  unless quantity >= 50 then 20%

rule price:
  quantity * 20

rule total:
  price - price * discount
```

| Quantity | Discount | Total |
| --- | --- | --- |
| 1 | 0% | 20 |
| 9.99 | 0% | 199.8 |
| 10 | 10% | 180 |
| 49.99 | 10% | 899.82 |
| 50 | 20% | 800 |
| 56.25 | 20% | 900 |
| 100 | 20% | 1600 |

- [x] From a public `Plan`, find total, follow both references to price and the reference to discount, and identify quantity as the only writable dependency. Resolve the same input consistently across occurrences.
- [x] Recover the declared bounds and the two ordered comparisons, including their operators, thresholds, results and default. Follow the prepared semantics even if lowering has rewritten a branch.
- [x] Replay the table through `Plan::evaluate`. Compare exact typed results. Include the fraction 225/4 for 56.25. Verify the omitted quantity produces a violation with the expected subject and present requirement.
- [x] Change the catalog after planning. Verify the borrowed view and evaluation still agree on the original selection. A freshly selected plan must see the replacement.
- [x] Use only public APIs. No source parsing by the consumer, second compilation, JSON scraping, private imports or branch inference from sampled outputs.

## Engine implementation sequence

### E1. Establish the baseline through public APIs

Start with the replay and catalog tests above. Use [Plan](engine/src/compiler/api.rs), [typed results](engine/src/compiler/api/answer.rs), [metadata](engine/src/compiler/api/metadata.rs), [options](engine/src/compiler/api/answer/options.rs) and [dependency queries](engine/src/compiler/api/dependencies.rs). Compare the [authored rule description](engine/src/compiler/api/rules.rs) with the [prepared program](engine/src/core/ir/program.rs). Record which assertions need additional access. Keep the tests passing in each change by adding graph assertions with the API that enables them.

Exit when the table and snapshot tests pass and each proposed new accessor has a named consumer.

### E2. Open the smallest path from Plan to a local expression

- [x] In [runtime](engine/src/runtime/mod.rs), borrow the existing [Prepared](engine/src/core/eval/context.rs) program. Keep the runtime accessor crate-private unless a runtime-only consumer test requires it. Reuse [ExecutionPlan::sources and label](engine/src/runtime/source.rs). Expose annotations only if a tested operation requires them.
- [x] Add a compiler-only analysis module beside [api.rs](engine/src/compiler/api.rs). Re-export its public type through [compiler/mod.rs](engine/src/compiler/mod.rs). Proposed entry point is `Plan::analysis(&self) -> Analysis<'_>`. The view borrows the plan and has no independent cache or ownership of request data.
- [x] Start with borrowed access to `Program`, `Sources` and lookup of a public root member by name. Reuse existing Core types exposed by [lib.rs](engine/src/lib.rs). Resolve names using the existing case and visibility rules. Use the existing prepared member lookup semantics, including the distinction between labels and vector positions.
- [x] Follow local references, literals, primitives, choices, Boolean expressions, inputs and fallbacks. Include untaken branches. A single answer's needed inputs cannot establish the full set of possible dependencies. Add a dedicated traversal API only if direct access and existing resolution cannot express the fixture.
- [x] Document that raw node indices belong to the borrowed prepared program. Preparation can add expressions. Never reuse indices across compilations, catalog selections or row specialisations. Provide source provenance at the available granularity. Shared or generated nodes need not have a unique source span.

Exit when the entire pricing fixture works from an integration test. Verify that constructing the view borrows the same program and adds no graph copy, extra compilation or analysis allocations to ordinary evaluation. Ship this slice before expanding the API.

### E3. Preserve instance identity and input semantics

| Case | Required behaviour |
| --- | --- |
| Two aliases of the same imported spec | Distinct caller paths and binding environments even when definition and expression IDs match |
| Static imports and version changes | Follow the selected definition and effective date, including pinned imports |
| Bound or sealed member | Follow the binding to its source. Never offer a sealed path as writable |
| Writable input with fallback | Preserve both the caller path and fallback expression. Omission uses normal evaluation semantics |
| Suggested value | Guidance only. Never convert it to supplied data or a fallback |
| Inherited bounds, options, units and decimals | Preserve effective constraints and declared units without lossy conversion |
| Request-dependent constraints or selected instances | Identify the dependency or report the analysis limitation. No guessed domain or arbitrarily selected alias |
| Lists and row specialisation | Limit the first release to scalar analysis. Keep the base program distinct from request-sized plans |

Reuse runtime path translation, `Plan::input_kind`, `identity_at`, `bounds`, `options`, `units` and `constraint_magnitude`. Test known unrestricted, statically constrained and request-dependent inputs separately. Extend metadata only where the existing API conflates cases the consumer must distinguish. Keep unsupported analysis separate from a valid evaluation violation.

Exit when the downstream consumer can trace two differently bound aliases and identify exactly which caller inputs may be supplied. Include unknown paths, case variants and different selections in regression tests.

### E4. Check exact replay and release the interface

- [x] Audit [Data and InputValue](engine/src/compiler/api/data.rs), [runtime values](engine/src/runtime/value.rs) and [Core arithmetic](engine/src/core/math/rationals.rs). Round-trip an integer, 1/3, a percentage and an amount with a compatible unit conversion. Test a declared decimal restriction and an out-of-range value against ordinary evaluation.
- [x] Preserve the actual public intake contract. If a valid input cannot be expressed through existing constructors, add a checked path only after a failing regression demonstrates the gap. Reject unrepresentable inputs through the existing intake checks. Never convert a rounded display string back into an exact candidate.
- [x] Keep source errors, request failures, ordered violation sources and invariant failures distinct. Document supported shapes, selection and ID lifetimes, plus a working public usage test.
- [x] Review the [verification boundary](engine/verification/VERIFIED.md). Keep this change outside `engine/src/core/` and `engine/verification/lean/`.

Run these gates from the repository root as the corresponding implementation lands.

```sh
nix develop -c cargo nextest run -p lemma-engine --test analysis
nix develop -c cargo nextest run -p lemma-engine
nix develop -c cargo check -p lemma-engine --no-default-features --features core
nix develop -c cargo check -p lemma-engine --no-default-features --features runtime
nix develop -c cargo check -p lemma-engine --no-default-features --features compiler
nix develop -c cargo precommit
```

Release when the public integration tests and feature checks pass, the workspace gate passes, and the API documentation covers supported inputs, instance identity and plan lifetimes.
