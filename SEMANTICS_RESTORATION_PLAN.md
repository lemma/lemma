# Restoration of Lemma semantics

## Objective

Restore the four confirmed semantic regressions and investigate and correct missing-data reporting. Preserve the improved global semantics, the existing Core guarantees and the ongoing verification work.

Use the [0.11.5 release commit](https://github.com/lemma/lemma/tree/cca55a762b8ac306bb52c7517d8a32ef8237c2f7) and its integration tests as the reference for expected behavior.

## Scope and order

| Phase | Subject | Layer |
|---|---|---|
| 1 | Temporal selection in one reusable program | Compiler, artifacts and runtime |
| 2 | Missing-data reporting | Public interfaces |
| 3 | List composition and bindings | Resolver and lowering |
| 4 | Dynamic quantity rebinding | Lowering |
| 5 | Timezone preservation | Compiler and runtime |
| 6 | Remaining representation requirements | Core, only where necessary |
| 7 | Regression verification | All affected layers |

Complete all non-Core work before modifying Core. If a case requires a Core change, record the specific gap and its failing regression case, then continue with the other non-Core work. Keep the case open until the original guarantee is restored.

## Phase 1. Compile temporal versions as expressions in one reusable program

Compile each requested spec family and its reachable dependencies into one program. Supply the effective instant at evaluation. Changing that instant must allow the same prepared program to select another root version, dependency version or both. Checking compatibility between separately compiled dates alone would leave this requirement unmet.

### 1.1. Use one selection expression

Represent each candidate declaration as an application. Select the application whose effective start is the latest at or before the key, with the undated declaration covering the initial interval when present. Pass the actual key down the selected subtree. A descendant can change while its parent stays in force.

| Selection site | Expression supplying the private key |
|---|---|
| Root | Request effective instant |
| Unpinned import | Caller’s key |
| Literal pin | Constant pin date |
| Data-driven pin | Referenced date expression |
| History | Current period’s selection instant |

Keep this key separate from calculation data such as `std.now`. A pin changes the key only for its subtree. Specialize a constant key or a proven single candidate where safe. Preserve evaluation of required selectors, missing inputs and coverage checks even when only one candidate exists.

Extend the existing [selection lowering](engine/src/compiler/lower.rs) and [Core emission](engine/src/compiler/lower/evidence.rs) using ordinary arguments, applications, comparisons, choices and projections. Reconcile the separate paths in the [resolver](engine/src/compiler/resolve.rs). Keep temporal policy in the compiler. Use the [earlier elaborator](https://github.com/lemma/lemma/blob/1919f57631b753ecb4a017957dee4768f407ddd5/core/src/elaborate.rs#L755-L858), [selection domains RFC](https://github.com/lemma/lemma/blob/65f0202f5bd5a8fe815c14115904fe8bcdc548f9/engine/documentation/RFC-002-selection-domains.md) and [historical language design](https://github.com/lemma/lemma/blob/65f0202f5bd5a8fe815c14115904fe8bcdc548f9/engine/documentation/SUGAR.md#L345-L379) as references.

### 1.2. Type every reachable composition

- Recover the 0.11.5 compatibility guarantees and [original rejection cases](https://github.com/lemma/lemma/blob/cca55a762b8ac306bb52c7517d8a32ef8237c2f7/engine/tests/temporal_slicing.rs#L2328-L2353). Use the consumer declaration’s entire effective interval, even when the first request supplies one date.
- Intersect inherited intervals transitively. Preserve correlations between uses that share a selector. A literal pin restricts its subtree to one instant. An unrestricted data-driven pin must support every version it can select.
- Check every binding and consumed member against all reachable candidates. Require a common type for each projection. Enforce the original guarantees for primitive types, measures, units, constraints, options, list structures and rule results, including checks that Core types alone cannot express.
- Allow unused members to change and separately versioned consumers to evolve together with their dependencies. Report incompatible reads during planning with the consumer, dependency path, member, conflicting declarations and dates.
- Preserve distinct coverage outcomes. An unavailable root is a request error. An uncovered literal pin or gap in required inherited coverage is a planning error. A valid data-driven selector before the first declaration produces a violation.

### 1.3. Reuse prepared plans and serialized artifacts

- Update the [compiler API](engine/src/compiler/api.rs), [artifact codec](engine/src/runtime/codec.rs), [source mapping](engine/src/runtime/source.rs) and [runtime](engine/src/runtime/mod.rs) so one admitted artifact supports the family’s covered dates. Replace the exact-instant equality check with selection inside the prepared program.
- Retain the identity and source locations of each declaration. Present the selected root’s inputs, labels, schema and outputs for each request, including when a new root declaration deliberately changes the public interface. Reject inputs invalid for that selection. Keep the private key out of user input lists.
- Define how older fixed-date artifacts are identified and handled. Never interpret a fixed artifact as containing omitted versions.
- Trace repeated work in validation and [history compilation](engine/src/compiler/lower/history.rs). Reuse definitions and selection expressions wherever their context permits. Preserve demand-driven history boundaries, period-specific inputs and pinned subtrees. Retain interval analysis needed for coverage and typing.
- Measure resolution, lowering, admission and preparation counts before and after the change. Include unrelated version boundaries, a changing grandchild and repeated requests. Coordinate with the existing planning performance work.

### Acceptance criteria

- Compile and prepare once, then evaluate an invoice of 100 against a 10% tariff before a reform and 20% from the reform onward. Obtain 10, 20 and 10 when alternating dates across the boundary. Repeat after serializing and loading once without the compiler. No evaluation triggers resolution, lowering, admission or preparation.
- Repeat with a root version change, a grandchild change within one parent version, and two dates within one unchanged interval. Test the exact boundary and the instant immediately before it.
- Inherited, literal and data-driven keys selecting the same instant agree on the calculation. A pinned sibling stays fixed as the request date changes. A shared selector never combines mutually exclusive versions.
- A consumed number changing to a boolean fails planning directly and transitively, even for a forwarding rule. A pin that excludes the incompatible version remains valid. Coordinated consumer changes and changes to unused members pass.
- Verify selected inputs, result types, explanations, `query`, `must` and history against their respective contracts. Cover partial data, missing selectors and dates outside coverage. Preserve deterministic results across request order.

Use the current [temporal slicing tests](engine/tests/temporal_slicing.rs), [transitive tests](engine/tests/temporal_interface_deep_slice.rs) and [saved-plan and dynamic selection tests](engine/src/compiler/tests.rs) to identify assertions that encode the superseded behavior.

## Phase 2. Restore missing-data reporting

Public interfaces must distinguish current violations, potentially needed inputs and universally mandatory inputs.

- Recover all 48 original `missing_data_exact` test cases.
- Evaluate each case against Core `query`, the public `needed()` interface and the externally reported `missing_data`.
- Establish precisely where information is lost.
- Restore the previous `missing_data` contract through the existing query implementation wherever it already provides the necessary information.
- Preserve current violation sources separately.
- Verify that missing-data options correspond to the reported inputs.
- Check consistency across CLI, HTTP, MCP and SDKs.
- Preserve the ability of interactive consumers to ask only immediately relevant questions.

Any actual deficiency in Core's dependency analysis belongs to the already approved `query` and `must` work. Do not introduce a second dependency analysis in the compiler or CLI.

### Acceptance criteria

```lemma
spec pricing

data x: number
data c: boolean
data b: boolean

rule r:
  x
  unless c then 5
  unless b then 7
```

| Supplied | Expected missing data |
|---|---|
| Nothing | `b`, `c`, `x` |
| `c=false` | `b`, `x` |
| `c=true` | `b` |
| `b=false` | `c`, `x` |
| `b=true` | None |
| `b=false, c=false` | `x` |

Verify deterministic ordering against the original contract.

See [CLI evaluation](cli/src/evaluation.rs), [answer API](engine/src/compiler/api/answer.rs) and [original missing-data tests](https://github.com/lemma/lemma/blob/cca55a762b8ac306bb52c7517d8a32ef8237c2f7/engine/tests/missing_data_exact.rs).

## Phase 3. Restore list composition and binding semantics

A row must receive everything legitimately supplied by its source instance and its list template while preserving the original single-write guarantees.

### 3.1. Named instances as rows

- An unbound row field inherits the corresponding value supplied to its source instance.
- A row-specific evaluation input may override an inherited, unsealed value.
- Explicit bindings remain sealed.
- Independent rows remain independently addressable.
- Missing-data paths identify the appropriate source.

### 3.2. Configured list templates

Restore composition between a configured template and another named instance of the same specification.

- Combine non-conflicting bindings.
- Reject duplicate writes during planning.
- Preserve template bindings for evaluation-supplied rows.
- Preserve the distinction between evaluation data supplied to the template instance and bindings declared on the template.

### 3.3. Nested and transferred rows

Recover the original behavior for nested instance lists, lists supplied through references, appended instances, rows containing imported instances and bindings inherited through multiple levels of composition.

Use existing Core applications, arguments, projections and fallback expressions wherever they express the required semantics.

### Acceptance criteria

| Configuration | Named instance | Row |
|---|---:|---:|
| `a.bedrag=5` | 5 | 5 |
| `a.bedrag=5`, row override `9` | 5 | 9 |
| Template binds `7`, `a.bedrag=5` | 5 | 7 |
| Template binds `7`, source explicitly binds `5` to the same field | Planning error | Planning error |
| Evaluation attempts to replace a sealed field | Request error | Request error |

See [resolution](engine/src/compiler/resolve.rs), [row arguments](engine/src/compiler/lower.rs) and [original filling-data tests](https://github.com/lemma/lemma/blob/cca55a762b8ac306bb52c7517d8a32ef8237c2f7/engine/tests/filling_data.rs).

## Phase 4. Restore dynamic quantity rebinding

A quantity bound by reference retains its magnitude and unit as written. The receiving instance determines the size of that unit according to its own definitions.

### 4.1. Recover the exact contract

Establish the previous behavior for literal quantities, evaluation-supplied quantities, data references, rule references, conditional results, quantities originating from list rows, compound units with dynamic factors, and bounds and constraints expressed in dynamic units.

Distinguish binding a quantity from explicitly converting it.

### 4.2. Restore ownership during lowering

Inspect the existing handling of local amounts, unit expressions and arguments. Determine whether the compiler can preserve the original magnitude and unit identity through existing Core expressions, including when a quantity is selected conditionally or supplied at runtime.

- The receiving instance resolves its own dynamic factors.
- Missing receiving factors produce the correct violations.
- Source factors are required only where the original semantics require them.
- Explicit conversions retain their intended meaning.
- Constraints are evaluated in the appropriate instance.

Do not guess the original unit from an already normalized magnitude.

### Acceptance criteria

| Quantity | Source factor | Receiving factor | Source result | Receiving result |
|---|---:|---:|---:|---:|
| `2 doos` | 10 | 100 | 20 | 200 |
| `2 doos` | 100 | 10 | 200 | 20 |
| `2 doos` | 10 | Missing | 20 | Missing receiving factor |

The original integration tests for dynamically sized bound quantities must pass.

See [binding lowering](engine/src/compiler/lower.rs), [unit lowering](engine/src/compiler/lower/units.rs) and [original quantity rebinding test](https://github.com/lemma/lemma/blob/cca55a762b8ac306bb52c7517d8a32ef8237c2f7/engine/tests/filling_data.rs#L179-L218).

## Phase 5. Restore timezone preservation

Projecting a date to a time must preserve its clock time and UTC offset according to the original language semantics.

- Recover the original date, time and timezone integration tests.
- Trace offset information from parsing and request intake through lowering, arithmetic, bindings and output.
- Establish exactly where the offset is discarded.
- Preserve instant-based comparisons.
- Preserve local clock projections and calendar operations.
- Preserve offsets through imported rules, conditional selections, lists and ranges.
- Verify serialization and explanation consistency.

Keep specification selection and calculation time independent.

### Acceptance criteria

| Expression | Expected result |
|---|---|
| `2024-06-01T09:15:00+02:00 as time` | `09:15:00+02:00` |
| `2024-06-01T09:15:00-05:00 as time` | `09:15:00-05:00` |
| `2024-06-01T09:15:00Z as time` | `09:15:00Z` |

Include cases in which UTC conversion crosses midnight, month boundaries and year boundaries.

See [type evidence](engine/src/compiler/lower/evidence.rs), [dates](engine/src/compiler/lower/dates.rs), [calendar operations](engine/src/compiler/lower/calendar.rs) and [original timezone test](https://github.com/lemma/lemma/blob/cca55a762b8ac306bb52c7517d8a32ef8237c2f7/engine/tests/date_as_time.rs#L111-L117).

## Phase 6. Core changes, only if necessary

Start this phase after the non-Core investigation and implementation are complete.

1. Did any temporal selection case demonstrate a gap in existing Core applications, choices, arguments or projections? Record the smallest failing case if so.
2. Can the existing IR preserve the magnitude and unit identity required for dynamic rebinding?
3. Can the existing IR preserve the offset information required for temporal operations?

For each outstanding requirement, demonstrate precisely why the existing representation cannot express it before extending Core.

If an extension is necessary, proceed in this order.

1. Define the semantics in Lean.
2. Establish the required invariants and effects on existing theorems.
3. Implement the corresponding Rust representation and evaluation rules.
4. Prove correspondence with the specification.
5. Preserve planning, evaluation, explanation, dependency analysis, determinism and resource guarantees.
6. Verify artifact encoding, decoding and admission.

Coordinate this phase with the ongoing Core verification and approved `query` and `must` work. No existing theorem may be weakened to accommodate the restoration.

## Phase 7. Regression verification

Recover the relevant original integration tests and adapt their API calls to the new engine while retaining their semantic assertions.

Where the new suite deliberately asserts the opposite behavior, reconcile it with the restored language contract. Keep coverage for the underlying scenario.

Verify each applicable behavior through the following paths.

- Direct source compilation and evaluation.
- Reusable prepared plans across root and dependency version boundaries, including repeated and out-of-order dates.
- Serialized and readmitted artifacts.
- Explanations and dependency queries.
- CLI, HTTP, MCP and SDK interfaces.
- Native and WebAssembly execution.

Run the repository's verification gates through `nix develop`, including Lean verification and axiom checks for affected proofs.

Update the language documentation and changelog to reflect the restored guarantees.

## Definition of done

- All four confirmed semantic regressions are resolved.
- One prepared program and one serialized artifact per requested family support temporal selection across covered dates. Inherited dates and pins share the same selection semantics. All reachable consumer interfaces are checked before evaluation.
- Missing-data reporting has a verified, explicit contract.
- The relevant 0.11.5 semantic regression tests pass.
- Improved global semantics remain intact.
- Existing Core guarantees remain intact.
- No parallel evaluator or dependency analysis has been introduced.
- No silent semantic incompatibilities remain within the scope of these findings.

## Outside scope

Leave `is veto`, bare `not`, formatter shorthand, implicit `now`, standard-library naming, cross-family relabelling and other unrelated findings from the review unchanged.
