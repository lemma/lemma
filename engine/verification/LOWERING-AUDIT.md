# What to simplify before verifying lowering

The largest avoidable proof cost is carrying editor data, diagnostic rendering and Rust allocation identity through the semantic passes. I found small redundant paths, but no evidence that a whole lowering feature is obsolete. Keep the public language and observable results unchanged.

This is a static audit of the working tree. The 23,173 lines in `lower.rs`, its submodules, `resolve.rs` and `instances.rs` measure file size only. They include presentation code and omit dependencies elsewhere. The [extraction harness](extraction/Cargo.toml) currently points at Core. No compiler extraction result or proof-size estimate is assumed here.

## Which production paths matter

- [Ordinary compilation](../src/compiler/mod.rs#L245) builds a catalog, resolves the family, checks version compatibility, lowers declarations and emits with no API formats. Both artifact and execution-plan callers share this path.
- [Engine planning](../src/compiler/api.rs#L563) starts from a loaded catalog. It runs the same family checks, also collects labels, bounds, formats and lookup dependencies, and has a declaration-only mode for [diagnostic recovery](../src/compiler/api/validation.rs). Prove the common lowering once. Account separately for the extra errors possible during metadata construction and for catalog invalidation if claiming correctness across edits.
- [History compilation](../src/compiler/lower/history.rs#L813) constructs a different root and period applications. Give this entry point a later theorem. Ordinary compilation still uses helpers in the same file, including generated member allocation and the dependency walk used by [clock offsets](../src/compiler/lower/dates.rs#L132).
- [Runtime admission](../src/runtime/mod.rs#L127) checks the source map, runs the planner, maps rejection reports and checks list fallbacks. [Source validation](../src/runtime/source.rs#L519) checks selection windows, names, message references and occurrence data. Include this boundary when claiming the compiler returns an admitted artifact.

## Remove or reduce first

| Finding | Evidence and proposed change | What must stay true |
| --- | --- | --- |
| Unused receiver parameter | All eight [import_receiver](../src/compiler/lower/units.rs#L2200) calls pass `None`. Remove that argument and supply `None` inside the wrapper. | Keep the parameter on [unit_receiver](../src/compiler/lower/units.rs#L2249). Literal units can supply a real receiver. |
| Constant violation payload | The only constructor of [DateViolation](../src/compiler/lower/vetoes.rs#L197) supplies `goal::VETO`. Make it a unit variant and use the constant in [emission](../src/compiler/lower/evidence.rs#L1725). | Retain the temporal type and the original read carrying the violation. Boolean and witnessed violations can carry authored goals. |
| Two encodings of a list binder | [Construction](../src/compiler/lower.rs#L3526) repeats the zero-depth split three times. [Emission](../src/compiler/lower/evidence.rs#L1947) immediately recovers one depth. Use one graph form with operand and depth, as in the IR. | Keep depth-zero restrictions in [scalar specialization](../src/compiler/lower/demand.rs#L379) and [unit display](../src/compiler/lower/display.rs#L711). Compare both operands and depths in [row identity](../src/compiler/lower/row_units.rs#L436). |
| Duplicate dependency construction | [Sealed and dictated row checks](../src/compiler/lower.rs#L4557) run consecutively on an immutable graph. Each builds the same adjacency lists when active. Build once if either check needs them and borrow from both. | Preserve sealed-first errors and each check's distinct traversal. Later graph rewrites invalidate the snapshot. |
| Redundant metadata work | [Shared inputs](../src/compiler/lower/evidence.rs#L2524) are collected even when formats are absent. [Boolean constants](../src/compiler/lower/evidence.rs#L3351) are recorded solely for reference pruning. Gate both collections on the metadata consumer. | Always run constant, fallback and range validation. Keep evaluation order and the first diagnostic span. |
| Repeated reconstruction of versions | [family](../src/compiler/resolve.rs#L3513) calls [without_given_rows](../src/compiler/resolve.rs#L3260) as a predicate, potentially twice per version. A match clones and edits the declaration. [compared_versions](../src/compiler/resolve.rs#L3444) can repeat it and clone the catalog. Compute the affected positions once per version and materialize an edited declaration only for comparison. | Preserve lookup dependencies including misses, identity of unchanged declarations, order of errors and the second compatibility check. Restrict reuse to one catalog snapshot. |

The first five changes are local. Treat the version change as a separate refactor. It reduces copying but adds bookkeeping, so first measure it on versioned imports with named rows. Avoid introducing a persistent cache.

### One branch to remove after establishing its invariant

[Projection widening](../src/compiler/lower/evidence.rs#L943) has a special case for empty `AddedItems`. The [parser](../src/compiler/parsing/parser.rs#L4186) pushes a value before it can return a value list. [Value lowering](../src/compiler/lower.rs#L3790) either emits an append directly or pushes one item per value. [Field-pair lowering](../src/compiler/lower.rs#L4031) emits one application even when version comparison has removed field pairs. I found no producer of empty `AddedItems` on these paths.

Establish nonemptiness at construction and preservation through graph rewrites before deleting the fallback. Require it in the parsed-input contract or validate it at intake if arbitrary ASTs are supported. Keep empty `Items` and empty request lists valid. They are separate cases.

## Larger reductions in the Lean work

1. **Reuse the existing interning proof immediately.** [exprs_intern_spec](lean/Proofs/Encode/Exprs.lean#L830) already proves reuse or append and index agreement for the Rust interner. Establish node validity, prior index agreement, uniqueness and machine room at the call sites. Prove the source occurrence relation separately because equal nodes can have different spans. Avoid a second hash-table proof.
2. **Separate source identity from allocation.** There are 23 textual uses of pointer equality or pointer keys across the audited files. [Resolution](../src/compiler/resolve.rs#L665), [instance matching](../src/compiler/instances.rs#L77) and [projection widening](../src/compiler/lower/evidence.rs#L905) depend on declaration identity. Use stable declaration indices within the compilation, distinct from scope indices. Prove that copies of one declaration retain its identity and separately allocated synthetic declarations stay distinct. Structural equality or a name alone would merge distinct cases.
3. **Keep the parsed input small.** Reuse the [expression arena](../src/compiler/parsing/arena.rs#L36). Carry spans, declaration identities, source ordering, test flags, assertions and semantic syntax. Keep commentary, arbitrary metadata, deprecated spelling flags, source buffers and filesystem objects with their API consumers. [Catalog construction](../src/compiler/resolve.rs#L1435) currently computes header spans from text. Supply those spans at the boundary and verify the projection. Keep dependency book selection and standard declarations explicit.
4. **Return structured defects before printing them.** [Cast and rounding errors](../src/compiler/lower.rs#L3303) lazily clone an expression tree into the graph. Use a declaration, rule, clause or body, and expression ID to locate the original operand. Preserve the defect, context and span in the theorem. Let the existing caller render the expression, units and [spelling suggestions](../src/compiler/lower/string_distance.rs). Retain diagnostic text tests.
5. **Separate optional outputs from decisions.** [Authored formula indexing](../src/compiler/lower/formulas.rs#L41), step styles and public label sorting can stay in the API layer. Preserve the data they consume. [Reference construction](../src/compiler/lower/evidence.rs#L196) can fail, [dimension selection](../src/compiler/lower/evidence.rs#L2660) can reject a rule, and [branch selection](../src/compiler/lower/branch_units.rs#L204) creates IR members. Isolate those effects before moving pure presentation work. Prove agreement on the shared artifact when both entry points succeed under equivalent inputs.

## Changes to avoid

- Do not collapse all dependency walks. Ranking uses argument, key, unit and wiring edges. Reference reporting redirects application edges. History tracks demand. Share edge enumeration only where the relations coincide.
- Do not drop ordering passes solely because they repeat. [Emission](../src/compiler/lower/evidence.rs#L980) widens receivers and adds offset and unit selectors between passes. [Ordering](../src/compiler/lower/evidence.rs#L331) can itself rewrite the graph.
- Do not remove constant evaluation or re-admission as duplicate validation. [Range checks](../src/compiler/lower/evidence.rs#L3052) can require temporary size nodes. The returned table has those nodes removed and its index rebuilt. Any replacement must establish the same verdict, source map and resource behavior.
- Do not remove deprecated unit syntax to simplify lowering. The [parser already tests equivalent payloads](../src/compiler/parsing/mod.rs#L1010). Removing that syntax would change compatibility for little benefit here.

## Verification sequence

Start with the existing interning theorem and the local reductions. Probe extraction on the smallest real path before redesigning identity or storage. For each change compare expression and annotation order, public labels, ordered violation sources, acceptance and rejection spans. Compare like entry points with the same resources. Include the following existing regression suites.

- [Nested row references](../tests/lists/nested_row_references.rs), [list additions](../tests/lists/list_rows_add.rs), [written keys](../src/compiler/tests.rs#L4458) and [sealed bindings](../tests/data_nested_bindings_coverage.rs).
- [Version drift](../tests/interface_nested_member_drift.rs), [period boundaries](../tests/temporal_slicing.rs), [shared plans](../tests/shared_plans.rs) and [catalog replacement](../tests/transactional_load_remove.rs).
- [Rounding diagnostics](../tests/measure_math_ops.rs), [constant errors](../tests/arithmetic_exactness.rs), [selected units](../tests/result_format.rs) and [explanation provenance](../tests/explanation_provenance_oracles.rs).

Run `nix develop -c cargo nextest run -p lemma-engine` after the refactors. Keep the extracted Rust correspondence, axiom audit and kernel replay as the proof gates described in the [lowering plan](LOWERING.md).
