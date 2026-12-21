# Restore five list features from Lemma 0.11.5

Restore the behavior of [0.11.5](https://github.com/lemma/lemma/tree/cca55a762b8ac306bb52c7517d8a32ef8237c2f7/engine/tests/lists) on the current engine. This extends the [semantics restoration plan](SEMANTICS_RESTORATION_PLAN.md). Keep the existing Core and verification work independent until phase 5. This document does not change the other agent's schedule.

## Order and decision rule

| Phase | Deliverable | First implementation site |
|---|---|---|
| 1 | Override one value-list cell in a request | Input paths and request preparation |
| 2 | Bind one field of a numbered source row | Parser, resolver and binding lowering |
| 3 | Omit unused fields from rule-built rows | Planning and application lowering |
| 4 | Pass parent bindings to recursive rows | Resolution and recursive list lowering |
| 5 | Restore composite keys with multiple ranges | Verified Core keyed tables, followed by compiler integration |
| 6 | Close proven representation gaps | Lean specification, proofs, Rust Core and integration |

Start each phase by recovering the relevant 0.11.5 tests from commit `cca55a762b8ac306bb52c7517d8a32ef8237c2f7`. Adapt the API and assert the original behavior. Review tests now expecting rejection individually. Retain the invalid cases and replace contradictory expectations with positive regressions and adjacent negative cases.

Finish all feasible non-Core changes before phase 5. When blocked, record the smallest failing program, expected result, failed invariant and why existing expressions cannot implement it. Continue with the next independent feature. Keep unsupported cases explicitly rejected until the implementation is complete. Do not weaken admission, invent values for omitted fields or implement a second evaluator.

## 1. Override individual value-list cells

Recover `value_list_cells.rs`. Follow [data conversion](engine/src/compiler/api/data.rs), [path resolution](engine/src/runtime/source.rs) and [input delivery](engine/src/runtime/rows.rs). Reuse the existing member and position path representation. Distinguish scalar cells from instance fields by the selected declaration's type.

- Group changes by owning list and one-based position before applying them. Check aliases, duplicate positions and whole-list conflicts independently of input order, including nested objects.
- Preserve the declared length and every untouched cell. Keep defaults and dynamic units in their owning instance. If a default depends on evaluation, express the override through existing inputs and choices in the program. Never evaluate defaults in the request decoder.
- Reject out-of-range positions, sealed lists and whole-list plus cell writes. Preserve the existing split between malformed requests and constraint violations on accepted values.

**Acceptance.** For fares 10, 20, 30, supplying `fares.2 = 5` gives 45 and count 3. A null override leaves 60. Supplying both `fares.1` and `fares.01` fails. Cover nested lists, case folding, unit rates and a second request without overrides.

## 2. Bind fields of numbered rows in source

Recover `row_path_bindings.rs` and `show_list_writes_through_path.rs`. Use the same position semantics as phase 1 but resolve positions at planning against rows actually written by the spec.

- Restore numeric segments in [binding paths](engine/src/compiler/parsing/parser.rs) and preserve them through formatting. Keep ordinary member names and expression syntax unchanged.
- Resolve through imports and nested lists, using each selected version's written rows. Lower literals and references through the existing binding machinery. Retain caller scope, row identity, constraints and unit ownership.
- Seal the assigned field and prevent replacement of any containing list that would erase the binding. Keep siblings writable. Reject missing rows, conflicting writes, sealed targets and duplicate keys created by the binding. Expose only writable inputs in Show.

**Acceptance.** Binding `stappen.2.bedrag: 7` leaves only `t.stappen.1.bedrag` missing. Supplying 5 there gives 12. Verify nested rows, a reference as the right-hand side, binding a key, and rejection of attempts to overwrite the binding.

## 3. Allow unused fields in rule-built rows

Recover the relevant cases in `uses_data_rule_lists.rs`, `qualified_dependencies.rs` and `list_keys.rs`. Compare [check_sealed](engine/src/compiler/lower.rs) with [Core application closure](engine/verification/lean/Specification/Ir/Static.lean) and [the definition of Closed](engine/verification/lean/Specification/Ir/Roots.lean). Removing the compiler check alone cannot establish validity.

- Follow actual reads through the existing resolved dependency graph, including consumers of list-valued rules, nested imports, keys, unit scales, conditions and list commands. Include observable row fields when a whole row escapes.
- Apply explicit bindings, template bindings and declared defaults first. Preserve named-instance inputs. For anonymous rows, test whether an application containing only required members can preserve type identity and every observable result while satisfying Core closure.
- Reject an actually read field with no valid source at planning. Identify the row, field and reader. Never create an evaluation input for an anonymous rule row.

**Acceptance.** `item list -> with score: 5 -> avg score` gives 5 even when the item also declares a name. A later rule averaging scaled scores with score 5 and bonus 2 gives 10. A reader requiring an unprovided bonus fails planning. A named row copied from Ada still asks for `ada.bonus`.

## 4. Restore bindings from a parent to its own rows

Recover the recursive cases in `parent_bindings.rs` and retain [recursive list tests](engine/tests/lists/list_recursion.rs). Reuse the existing recursive row definition in [resolution](engine/src/compiler/resolve.rs).

- Recognize a self-use that binds the spec's own list rows as a row configuration. Keep ordinary self-imports, reads of the configuration as an instance and genuine dependency cycles illegal.
- Resolve the right-hand side in the immediate parent at each level. Test existing row applications and argument forwarding for request rows, written rows and rows constructed by rules. Do not unroll a fixed number of levels or copy calculated values into request data.
- Enforce key restrictions, single assignment and constraints at each level. Distinguish a valid calculation over descendants from a cycle in which those descendants determine their own supplied input.

**Acceptance.** A parent passes its rate through a parts tree. A folder starting at depth 1 passes `next_depth: depth + 1` so its grandchild receives 3. Test siblings, imported trees, deep trees, overrides, missing parent inputs and a true cycle. The owner supplies arguments when constructing its rows. Each row reads only its own inputs.

### Passing arguments while constructing recursive rows

The compiler now distinguishes this configuration from an ordinary self-import and rejects it explicitly pending Core support. The 0.11.5 case is `own_rows_get_a_rule_of_the_row_above`.

```text
spec folder
uses folder -> with depth: next_depth
data depth: number
data folders: folder list
rule next_depth: depth + 1
rule deepest: depth unless folders -> count > 0 then folders -> max folders.deepest
```

With `depth = 1` and `folders = [{folders: [{}]}]`, the child receives 2 and the grandchild receives 3. The only depth supplied by the caller is the root's.

The binding belongs to the folder that declares the list. That folder supplies its own `next_depth` expression as the argument for each child's `depth`. A child can force the argument lazily through its ordinary local input. No child needs a reference to its parent.

[Configured lists](engine/src/compiler/lower.rs#L1917) already pass arguments using a map and an application. Repeating that construction for the same definition would create a cycle in the [application graph](engine/verification/lean/Specification/Ir/Static.lean#L74). The existing [recursive request row constructor](engine/src/core/eval/given.rs#L406) handles arbitrary depth, but passes an empty argument vector to every row.

Phase 6 should investigate passing lazy arguments from the list owner at that existing construction point. Preserve ordinary local input semantics and the acyclic application graph. Prove that descending through supplied rows terminates and reject cycles where a child's bound field depends on itself through the parent. Keep the parent as the source for missing inputs and explanations. Replace the temporary diagnostic regression with the positive depth test when this is admitted.

## 5. Core work to restore multiple range components in a key

Recover `composite_uniqueness_allows_disjoint_ranges` and the freight example in `list_worked_examples.rs`. The [resolver](engine/src/compiler/resolve.rs) rejects a second range. [Core typing](engine/verification/lean/Specification/Ir/Typing.lean#L149) and [definition validity](engine/verification/lean/Specification/Ir/Static.lean#L208) allow a range only in the final Core key position.

- Write the compatibility tests first. Exact components must match and every range must contain the corresponding lookup value. Two rows conflict only when their exact components agree and their ranges overlap in every range dimension.
- Specify multidimensional uniqueness, containment and lookup in Lean. Replace the single trailing range restriction in definition validity, typing and diagnostics. Choose an indexed representation that supports intersecting range dimensions and retain the existing fast paths for zero or one range.
- Prove the index agrees with the specification for declared and computed keys, static and request rows, unit conversions, empty intervals, missing inputs and violation sources. Prove ordering, query, must, work, storage, allocation and 32-bit guarantees. Implement the corresponding Rust Core changes and verify correspondence.
- After Core admission supports the new keys, update resolution, lowering, artifact validation, explanations and diagnostics. Verify native and WebAssembly behavior and benchmark multidimensional tables. Coordinate this phase with the Core owner after phases 1 through 4.

**Acceptance.** The original 4 kg, 1 litre shipment costs 6.95 EUR. Two rows with equal weight bands and adjacent volume bands are valid. At the shared boundary only the upper band matches. Overlap in both dimensions conflicts. Cover gaps, reversed component order, mixed exact and range keys, and three range dimensions.

## 6. Core work only for demonstrated gaps

Coordinate with the current Core owner once the non-Core work is complete. Review each recorded blocker independently. For recursive bindings and partial rows, preserve termination, type identity and closed evaluation.

For each required change, define Lean semantics and admission rules, prove the affected guarantees, implement Rust and prove correspondence. Cover determinism, source ordering, explanation, query and must, work and storage bounds, allocation refusal, 32-bit execution and serialized artifact compatibility. Keep existing guarantees and axiom checks intact. Integrate the compiler only after the new behavior is admitted and verified.

## Completion gates

- Run focused tests after each phase. Exercise direct compilation and a saved artifact loaded without the compiler. Alternate dates and repeat requests on one plan to catch leaked overrides and incorrect version selection.
- Check applicable CLI, HTTP, MCP and SDK paths, including Show, missing inputs, violations and explanations. Verify native and WebAssembly behavior. Compare deep-tree and freight-table scaling with the existing paths.
- Update the language reference, examples and changelog. Run `cargo nextest run --workspace` and `cargo precommit` inside `nix develop`. Run the repository's Lean verification and axiom checks for Core changes. Report existing unrelated failures separately.
- Close each feature only when its positive and negative 0.11.5 cases pass. A documented blocker remains open.
