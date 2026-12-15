# Lemma Core roadmap

## General principles of Lemma

Use these principles to review every language feature, lowering rule and optimisation.

### Language and data

- **Describe knowledge declaratively.** Authors state facts, relationships and requirements. Lemma determines what to evaluate and in which order.
- **Keep the language small and general.** Express domain policy in specs. Before introducing a new mechanism, show a concrete case that existing composition and rules cannot express.
- **Make external inputs explicit.** Declare calculation inputs where they are needed. An omitted offset means UTC by definition. Explicit fixed offsets take precedence. Core never consults the machine clock or local timezone. The caller handles geographical timezone rules and daylight-saving transitions.

### Identity and composition

- **A spec has an immutable identity** consisting of its repository, name and effective-from date. A pin selects the declaration in force at the pin date, which can fall anywhere within its period.
- **One explicit root selection date.** The caller must supply `effective` whenever it selects a spec, even if only one version exists. Never infer it from the clock or the latest declaration. Unpinned dependencies inherit the selection date. A pin changes selection for its subtree. Rules cannot read the selection date. A prepared plan retains its selection and accepts data alone.
- **Share inputs explicitly within a repository.** A [global spec](SUGAR.md#repository-inputs) shares its external inputs across uses in the consuming repository. Each instance still computes independently. Use `uses lemma std` for standard units and `std.now`. A locally declared `now` remains ordinary instance data. No clock is implicit. Binding a date leaves selection alone unless an author uses it in a dynamic pin.
- **Each spec owns its data requirements.** A parent can use a child without knowing, declaring or forwarding the child's inputs. Lemma discovers them on demand at the child's path, however deeply nested.
- **Composition has value semantics.** Every use and every row placement creates an isolated local instance, including its descendants. Repeated reads of one instance agree. Copying a configured instance preserves its explicit `-> with` bindings. All ordinary open inputs remain independent.
- **Qualify units by default.** The full name identifies the instance, measure and unit. Allow a shorter spelling only when it resolves unambiguously. Require qualification when two instances can supply different rates, even if their rates happen to agree today.
- **Connect data intentionally.** Two rows can use the same employer through a binding and still request separate salaries. Matching names never connect inputs. Internal references and shared storage must be invisible to users.

### Evaluation and guarantees

- **Evaluate on demand.** Ask only for data needed by the requested results. Keep the complete input interface, possible dependencies and currently missing inputs distinguishable.
- **Validate before execution.** Reject invalid programs during planning and invalid requests at intake. For admitted inputs, evaluation must terminate successfully with a value or a violation. Missing data can be a valid violation.
- **Preserve determinism and explainability.** The same specs and data must give the same evaluation order, results and ordered violation sources. Trace results and requirements back to the author's rules and the caller's instance paths.
- **Preserve mathematical exactness wherever possible.** State precision and resource limits explicitly. Keep presentation rounding at the presentation boundary.

### Engineering

- **Keep Core small and universal.** Put surface syntax, convenience inputs, presentation and integration in the surrounding layers. Optimisations must preserve all observable semantics.
- **Prove the guarantees.** Design for correctness by construction, verify the implementation against the specification and test the boundaries. Document assumptions and distinguish proved guarantees from planned work.

## Work plan

The [frontend implementation plan](FRONTEND.md) gives the build order and acceptance cases for the initial release.

Work from the top down. Reorder rows when priorities change. RFC numbers are permanent identifiers.

| Priority | Work | Status | Completion criterion |
|---|---|---|---|
| 1 | Core IR correctness | In progress | Finish the current fixes and pass the [verified gate](../verification/VERIFIED.md). |
| 2 | [RFC-003. Compiled artifacts and execution plans](RFC-003-compiled-artifacts.md) | [Runtime implemented](runtime.md) | Agree on the artifact contract and demonstrate loading, planning once and evaluating independent requests. |
| 3 | Rust compiler and surface language lowering | [Initial lowering implemented](../README.md#supported-scope) | Compile ordinary data, rules and composed instances into checked programs. Pass the composition tests below. Reconcile [RFC-001. Violations](RFC-001-violations.md) with the final Core contract and test caller-visible outcomes. |
| 4 | [Temporal selection and history](RFC-002-selection-domains.md) | [Initial histories implemented](../README.md#histories) | Validate interfaces across reachable versions. Implement [demand-driven history lists](SUGAR.md#demand-driven-temporal-history) and pass both the selection and history tests below. |
| 5 | Language conformance and integration | [In progress](../src/compiler/tests.rs) | Extend tests alongside each compiler feature. Exercise compiled artifacts in the products that consume them. |
| 6 | [Runtime verification](#runtime-verification) | Planned | Prove that the public runtime preserves the IR contract from artifact admission through result retrieval. |
| 7 | Compiler verification | Deferred | Revisit proofs of individual translations once the language and lowering stabilise. |

The first production milestone relies on Core checking every compiled program and accepting each request. Conformance tests cover the translation from authored source to observable results. Formal verification of the compiler is deferred.

[VERIFIED.md](../verification/VERIFIED.md) describes the proved contract. [SUGAR.md](SUGAR.md) describes surface language lowering, including deferred proposals. A proposed RFC changes neither document.

## Runtime verification

Extend the [verified IR contract](../verification/VERIFIED.md) to the [public runtime](runtime.md). Prove the following for the Rust implementation behind `lemma_engine::runtime`.

1. Loading a decoded artifact checks the host limits and preserves the admitted program, annotations and source mappings. Reject invalid references before evaluation.
2. Resolving inputs and targets preserves instance paths, row positions, overrides and selection. Reusing an execution plan keeps requests independent.
3. Each accepted call to the IR satisfies the hypotheses of its existing correctness theorem. Retrieving an outcome or replaying a calculation for an explanation preserves values, violations and source order.
4. Public dependency graphs, mandatory keys and explanation paths correspond to the IR results for the same request and target.

State the assumptions for JSON decoding, calendar conversion and host resources explicitly. Source translation belongs to the separate compiler verification milestone.

## Frontend composition milestone

Next implement [repository inputs and lemma std](FRONTEND.md#repository-inputs-and-lemma-std). First demonstrate one physical Core input across two uses. Then cover explicit overrides, repository crossings, row copies, selection and history before extending range arithmetic. Keep the existing Core admission and proof contracts.

[Local instances](SUGAR.md#4-uses) and [row copies](SUGAR.md#3-lists-instance-lists-and-keyed-lists) have value semantics. Implement the caller key mapping in both directions alongside lowering. Exercise these cases through planning, intake, dependency discovery, evaluation and diagnostics.

1. Import the same income spec through two applicants. Read one salary with no parent declaration. Check that the missing source belongs only to that applicant. Add a required input in the income spec and recompile without editing its parents.
2. Configure one employee with a common employer through `-> with`. Place it twice in `staff`. Supply different salaries for the original and both rows. Check all three results, reject attempts to override the employer and check that repeated reads of a row agree.
3. Leave salary missing in the first row and a nested address postcode missing in the second. Demand both fields in both rows. Expect only `staff.1.salary` and `staff.2.address.postcode` as missing inputs. Supply either and check the other remains missing.
4. Replace the fallback with request rows. Check that row paths resolve to the replacement data and that the original instance is unaffected.

For dynamically sized lists with shared bindings and open descendants, the [compiler](../src/compiler/lower.rs) keeps the open fields on the request row and maps each row to a closed application with the shared bindings. The [runtime](../src/runtime/rows.rs) translates caller paths for written and supplied rows. The [composition tests](../src/compiler/tests/composition.rs) exercise this split under the IR’s `ClosedBelow` restriction. They check caller paths on configured rows, nested bindings and aggregates over multiple enclosing rows. The [history tests](../src/compiler/tests/history.rs) cover cases where filtering, replacement or early termination changes which version boundaries are relevant.

## Temporal conformance tests

1. Select for 15 July 2026 with versions starting on 1 January 2023 and 1 January 2025. An unpinned use selects 2025. A literal pin and a data-driven pin to 1 June 2023 both select 2023. If all three read a declared, unbound `now` without a fallback, expect three separate missing keys.
2. Give the pinned spec an unpinned child that changes in April 2023. It must select the child in force on 1 June 2023, even though its parent declaration began in January. Sibling uses outside the pin remain independent.
3. With the same root selection date, bind `now` to 1 June 2023 on an unpinned use. It still selects 2025. Pin another use to 2023 and supply its `now` as 15 July 2026. Verify both local dates and version choices.
4. Calculate across a version boundary. Check the version and clipped period of each contribution against the [history tests](#history-conformance-tests). No boundary supplies a value for `now`.
5. Place the same spec twice in a list. Supplying `staff.1.now` leaves `staff.2.now` open. Bind both to one caller datum and check that only the caller's key is requested. A child's own unbound `now` remains independent.

## History conformance tests

The initial frontend must expose the history of a requested calculation over a finite interval as an ordinary chronological list. Each period is an isolated instance. Discover boundaries through the same demand that determines which rules and data the calculation reads.

Use the 2026 tax year. The child allowance changes on 1 March and the mortgage deduction changes on 1 July. The tax rule consults each spec only when the taxpayer qualifies. Assume no other changes.

| Requested calculation | Expected period starts |
|---|---|
| Tax with a mortgage and no children | 1 January, 1 July |
| Tax with children and a mortgage | 1 January, 1 March, 1 July |
| Tax with neither | 1 January |
| A flat fee independent of both, for the same taxpayer | 1 January |

- Verify that the first case never consults the child allowance schedule, requests its inputs or creates a March row. Check the reads as well as the returned dates.
- Change a consulted rule in July so it starts reading another spec. Discover that spec's subsequent changes only while the dependency is active. Check nested uses, pinned subtrees and simultaneous boundaries.
- Clip the interval at both ends. Check ordered, adjacent, non-empty periods. Map a rule over the returned rows and sum its period contributions inside another Lemma rule. Check that the rows have independent inputs and that their start dates never fill `now`.

- Consume only the flat fee, only the tax, then both through ordinary list operations. With the same taxpayer and interval, check that each consumer discovers exactly the changes it reads.
- Omit the datum that determines child allowance eligibility. Check for its `present` requirement and no speculative March period. Supply each possible answer in separate requests and verify the corresponding histories above.
- Compare the first two mortgage cases with a payment assigned to July. July moves from position two to three. The payment must stay with July and leave March independent. Test period starts as candidate keys, including identical dates in different instances.

## Fixed offset conformance tests

- Check declarations, pins, rule literals and request data against the same UTC default. Changing the host timezone or the offset of `now` must leave the meaning of `2027-01-01` unchanged. No timezone input is requested.
- In date positions, check that `2027` denotes `2027-01-01T00:00:00Z` and `2027+02:00` denotes `2026-12-31T22:00:00Z`. Preserve ordinary numeric expressions. Reject duplicate spec identities even when equivalent starts have different spellings.
- Check that returned dates carry a fixed offset. The elapsed time from `2026-03-29T01:00+01:00` to `2026-03-29T05:00+02:00` is three hours.
