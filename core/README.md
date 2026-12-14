# Lemma Core

Use `lemma-core` to load a compiled calculation and evaluate independent requests on a 64-bit host. A saved calculation runs without the parser or compiler.

1. Load a saved artifact with `ExecutionPlan::from_bytes`, specifying the artifact byte limit and host limits. To build a plan from source, use [lemma-engine](../engine/README.md) and its `compile_plan` function.
2. Resolve input keys with `plan.key`. Build a fresh `Input` for each request and call `plan.evaluate`.
3. Read a result by path with `answer.outcome_at`. Use `explain`, `query` or `must` for a rule’s explanation or input dependencies.

The [runtime guide](runtime/README.md) covers admission, row inputs, result access and dependency queries.

## Implementation and verification

- [runtime](runtime/) provides the public `lemma-core` crate. It also exports the low-level `ir`, `plan`, `eval`, `math` and `primitives` modules.
- [ir](ir/) contains the dependency-free `lemma-ir` implementation translated into Lean.
- [lean](lean/) contains the IR specification and proofs. See the [verified contract](VERIFIED.md) for guarantees and assumptions.

The runtime has conformance tests. [Runtime verification](ROADMAP.md#runtime-verification) is planned separately from the IR proofs.
