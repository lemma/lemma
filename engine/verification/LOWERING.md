# Verifying Lemma lowering in Lean

See the [pre-verification audit](LOWERING-AUDIT.md) for reductions, proof reuse and the production paths that must remain covered.

## Goal and boundary

Prove that the production compiler preserves the meaning of a parsed Lemma document for every selected root and every corresponding request. Start at the parsed document, including the standard library, source identities and spans. Include resolution and version selection in the final theorem. A theorem starting at resolved scopes is an intermediate result. Parsing text, serializing artifacts and rendering answers remain separate obligations.

The [compiler](../src/compiler/mod.rs) resolves a family, checks versions, builds an [occurrence graph](../src/compiler/lower.rs) and [emits an admitted artifact](../src/compiler/lower/evidence.rs). The existing [Core proofs](VERIFIED.md) cover structural admission and answers under their stated hypotheses. A valid artifact can still read the wrong member. The new proof must relate each observable to the source that justified it.

## Contracts to state first

Define source judgments in a new Lean namespace under `Specification/Source`. Give names, binding, typing, input admissibility and evaluation rules directly on source constructs. Reuse shared mathematical domains such as exact numbers. Keep source evaluation independent of graph construction, IR evaluation and compiler success. Prove determinism and existence for well-formed inputs so agreement cannot hold vacuously.

State these obligations separately, with explicit machine, precision, host and compiler resource assumptions.

1. **Successful compilation.** Success implies a well-formed source and a correspondence from source instances, members, list positions and occurrences to IR places, keys and evidence. Establish [artifact validity](lean/Specification/Ir/Artifact.lean), planner acceptance and the representation hypotheses needed by Core. Prove these for the returned artifact, including any re-admission.
2. **Requests and answers.** Prove request admissibility in both directions for the public inputs. Every admissible source request has an encoding. For each observable member, decoding the Core answer gives exactly the source outcome, including violation subjects, requirements, order and multiplicity. Account for synthetic nodes and hidden inputs explicitly. Extend agreement to reads, explanations, query and required keys using the individual [Core contracts](lean/Specification/Ir/Answering.lean).
3. **Rejection and progress.** Every language rejection identifies a source defect at a justified span. With sufficient resources, every well-formed source in scope compiles. Specify configured limits, machine exhaustion and allocation failures separately. Prove termination and absence of panics under the stated assumptions. Record any stronger host assumptions the compiler needs than Core does.

## Implementation order

### 1. Prove one path through production Rust

Start with one root, two distinct numeric givens of the same type and a rule subtracting one from the other. Quantify over names, inputs and missing values. Follow the actual compiler through lookup, operand order, interning, evidence, admission and evaluation. Prove the result for all inputs in the fragment. As a sensitivity check, swapping the operands must break the proof even though the altered IR can pass admission.

First probe Charon and Aeneas on the reachable production functions. Inventory unsupported dependencies, including owned parser data, maps and shared references. Where needed, isolate production operations over indexed data and prove the conversion from their callers. Use the same functions in the compiler and extraction harness. Do not leave an assumed converter or a Lean reimplementation as the link to Rust. Finish this milestone only when the extracted path composes with Core, with any remaining input assumptions listed.

### 2. Establish resolution and graph invariants

Prove that catalog lookup, family selection, version comparison, imports, globals, bindings and inherited fallbacks implement the source judgments. Track identity by instance and member, including repeated uses of one definition. Prove graph coverage from the selected roots, operand order, binder scope and dependency order. For recursive row projections, establish the allowed component invariant and a decreasing measure for traversal. Cover ambiguous names, cycles and incompatible versions on the rejection side.

### 3. Prove emission and evidence preservation

Factor the proof through a relation between source occurrences and graph results, then a relation between those results and stored expressions. Prove that interning preserves denotation and earlier-child references. Allow shared expression IDs while retaining occurrence-specific spans and ordered evidence. Cover declarations, row ceilings, bounds, dimensions and generated guards. Prove that constant checks with temporary unit-size nodes preserve the original table after truncation, index rebuilding and re-admission. Discharge the existing admission and planning premises at this boundary.

### 4. Extend by language feature

Maintain a coverage table keyed by parsed constructors, graph forms and compiler entry points. For each row require a source rule, successful translation proof, rejection cases where applicable, Rust correspondence and observable agreement.

- Cover scalar operations, branching, short-circuit demand, fallback and violation inspection. Check cases where an unused operand would violate a requirement.
- Add measures, conversions, rounding, ranges, dates and calendars. Prove exact scaling, endpoint checks and precision behavior.
- Add lists, row applications, projections, lookups and aggregates. Prove row identity, iteration order and demand under replacement and early exit.
- Cover text, formatting and remaining derived forms. Treat history compilation as a separate entry point. Prove period selection, shared inputs, contributions, totals and consumer bindings before claiming history coverage.

Close each group by composing its proofs with the previous groups. Require an exhaustive constructor audit for the full theorem. Tests can expose missing cases but cannot discharge a proof obligation.

### 5. Integrate and enforce the claim

Compose the extracted compiler theorem with Core's `answering` theorem for 32-bit and 64-bit targets. Publish separate theorem statements for ordinary compilation and histories. List all trusted boundaries and remaining assumptions in [VERIFIED.md](VERIFIED.md) as results land.

Extend the [verification tooling](../../xtask/README.md) to include every extracted compiler dependency in both local and CI fingerprints. Compiler-only changes currently leave the Core cache key unchanged. Check invalidation by changing a covered compiler file. Register the new public theorems in the axiom audit and include all new modules in fresh kernel replay. Run `nix develop -c cargo run -p xtask -- verified --fresh` at integration milestones and `nix develop -c cargo precommit` before handoff. Preserve all existing Core proofs and checks.
