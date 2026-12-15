# Frontend implementation plan

The [roadmap](ROADMAP.md) defines the release criteria. The initial frontend includes demand-driven history. Build one source-to-result path first, then extend that path. Keep the compiler and artifact loader outside the translated IR crate.

## Design for formal verification

Apply these requirements from the first implementation. Defer Lean proofs until the lowering stabilises, as set out in the [roadmap](ROADMAP.md#work-plan).

- Split lowering into pure, deterministic transformations that can be tested and verified independently. Pass all dependencies explicitly and keep file access and other external effects outside the transformations.
- Define each transformation’s contract before implementing it. Specify the inputs and their required invariants, the outputs and their guaranteed invariants, the errors it can report and the observable behaviour it must preserve.
- Trace each generated IR occurrence back to its source construct and instance path, including when several occurrences share an interned expression.
- Add conformance tests for each transformation alongside its implementation. Check the contract on successful inputs, boundary cases and rejected inputs. For example, when two rows use the same definition, verify that each missing input maps back to its own row.

## Public engine API

This is the target Rust interface for [lemma-engine](../README.md). A caller provides source, selects a spec and supplies data. The engine resolves the spec's dependencies. Callers need no compiler tables, internal labels, heap IDs or separate runtime package.

### Evaluate a calculation

```rust
use lemma_engine::{Engine, data};

let mut engine = Engine::new();
engine.load(r#"
spec tax
data income: number
rule net: income * 80%

spec annual_return
uses local_tax: tax
uses federal_tax: tax -> with income: local_tax.net
rule result: federal_tax.net
"#)?;

let answer = engine.evaluate("annual_return", "2026-01-01", data! {
    "local_tax.income": 100
})?;
assert_eq!(answer["result"], 64);
```

The parent declares no income. The first tax instance asks for its own income. The second gets 80 through its binding. Supplying `federal_tax.income` is an intake error because that input is bound.

For repeated requests, select and validate once.

```rust
let plan = engine.plan("annual_return", "2026-01-01")?;
let first = plan.evaluate(data! { "local_tax.income": 100 })?;
let second = plan.evaluate(data! { "local_tax.income": 50 })?;
assert_eq!(first["result"], 64);
assert_eq!(second["result"], 32);

let incomplete = plan.evaluate(data! {})?;
let needed = incomplete["result"].needed();
assert!(needed.contains("local_tax.income"));
```

Every evaluation takes explicit data. An empty request is meaningful. A missing input produces an answer whose affected outcomes carry violations. Supply more data by evaluating a fresh request on the same plan.

### Engine, selection and inspection

| Call | Contract |
|---|---|
| `Engine::new()` | Create an empty, in-memory catalog. Core admission uses the program's execution bound and the size of the delivered request. |
| `engine.load(source)?` | Add declarations from source text. Accept plain text or a pair such as `("tax.lemma", source)` for labelled diagnostics. No filesystem access. |
| `engine.load_in(repository, document)?` | Load a dependency bundle under its repository name. Report missing repositories separately from a missing spec in a loaded repository. |
| `engine.specs()` | List all loaded declarations with repository, name, effective-from date or undated base, original source and location. No selection. |
| `engine.specs_in(repository)` | List all versions in one repository. `engine.specs_in("lemma")` exposes the embedded standard library. |
| `engine.plan(spec, effective)?` | Resolve reachable versions, lower, validate and admit an immutable plan. Expose the requested date and selected identity separately. |
| `engine.evaluate(spec, effective, data)?` | Exactly the same selection, checks, outcomes and diagnostics as planning and evaluating once. |
| `plan.evaluate(data)?` | Evaluate a fresh request with the plan’s fixed selection. |
| `plan.effective()` | Return the selected instant in UTC. |
| `plan.show()` | Inspect the selected program’s public interface without evaluating it. |
| `plan.input_schema()` | Produce a Draft 2020-12 form with input paths, row definitions, units, defaults, suggestions and structured rules. Actual missing inputs depend on the requested outcome. |
| `plan.input_schema_with_max_items(limit)` | Add a caller-selected array bound to the document. The engine’s admission checks are independent of this limit. |

Loading checks syntax and duplicate identities atomically. A failed load leaves the catalog unchanged. A source can refer to a declaration loaded later. Planning resolves those references across documents and validates the selected program before any request runs. Preserve document labels and spans across imports. Reject conflicting identities with both locations. A caller can build a new catalog for edited sources. Existing plans and answers remain valid independently of catalog lifetime.

Use a bare name for a spec in the unnamed repository and a pair such as `("regional", "tax")` for a named repository. Resolve against exactly that family. Never pick a repository by load order. List families in repository and name order, with the undated base first and dated declarations in chronological order.

**Require an explicit effective date whenever selecting a spec**, including a single version or undated base. Use the same date literals as Lemma, including fixed offsets and UTC when omitted. Accept a typed instant through the same selection interface. Select the declaration in force at that instant, including the start and excluding the next start. Use the undated base before the first start if present. Otherwise report missing coverage. Never infer a date from the clock or the latest declaration.

The plan retains the root selection. Unpinned uses inherit it. A pin selects for its subtree. Resolve data-dependent pins for each request and row within the admitted alternatives. Rules cannot observe the selection parameter. A local `now` is ordinary data and affects selection only through an explicit expression such as a dynamic pin.

`show()` describes authored data, rules, types, constraints, defaults, units, metadata and source locations in declaration order. Preserve the structure of nested instances and row templates, including alternatives for dynamic selection. Distinguish bound members from writable inputs. Represent recursive templates by links to their definitions. Inspection needs no invented request and makes no claim that every declared input is needed.

### Data and paths

- `data! { ... }` constructs `Data`. For dynamic requests use `Data::new()` and `data.insert(path, value)`. Both retain duplicate detection, including aliases resolving to the same input. A duplicate never overwrites an earlier value. Reject it by intake at the latest.
- Use one public path vocabulary for inputs, outcomes, diagnostics and dependency membership. Accept typed paths and their string spelling, such as `staff.2.address.postcode`. Resolve segments against the plan. Rows are one-based. A key field is ordinary row data. A result position follows the resulting list's order. Preserve the original input path when explaining a reordered row.
- Accept booleans, text, exact integers and typed values for decimals, fractions, ratios, amounts, dates, times, ranges and lists. Preserve decimal digits and rational components. Text stays text. Require explicit conversion for binary floating point. Resolve qualified units in their instance and accept a shorter spelling only when unambiguous.
- Supply instance lists as ordered rows, for example `data! { "staff": [{ "salary": 4000 }, { "salary": 3500 }] }`. An empty list replaces written rows. Omission leaves defaults in force. Row objects may omit open fields. Each row owns its descendants, including when a configured template or input value is reused. Check explicit row paths against the effective row count.
- Reject malformed paths and representations, unknown inputs, sealed bindings, private keys and requests outside the admitted limits. Preserve Core's distinction between invalid requests and valid input that violates a rule or a declared constraint when read.

### One answer per request

An answer retains its plan and request state. It remains usable after the engine or a caller's plan handle is dropped. Each evaluation gets independent input, heap and memo state. Iterating root outcomes follows declaration order. Internal labels and generated members stay private.

| Call | Result |
|---|---|
| `answer["result"]` | Borrow a known root outcome. Indexing an unknown root is a Rust caller error. Use `get` for external names. |
| `answer.iter()` | Iterate public root names and outcomes in declaration order. |
| `answer.get(path)` | Resolve a root or nested outcome, including row positions. Return `None` for an invalid lookup. A violation encountered along a valid traversal propagates unchanged. |
| `answer["result"].explain()` | Actual reads with selected identities, instance paths, binder positions and source locations. |
| `answer["result"].needed()` | Missing inputs reachable through outstanding `present` requirements. An empty set can accompany a final violation. |

A successful lookup returns an `Outcome`, either a typed value or a violation with nonempty ordered sources. Each source carries its subject path, enclosing positions, requirement and authored message when present. Integer comparisons in the examples compare exact numeric values. Never coerce a violation to a value. Preserve exact rational access and Core's precision for approximations. Formatting is a separate caller choice.

Compute root outcomes on evaluation. Compute nested lookups, explanations and dependency results on demand, reusing the answer's memo. Cache lazy results internally. Once a root outcome has been resolved, its dependency and explanation calls are infallible. Expose only `needed` for dependency queries. [Known and Must](../verification/VERIFIED.md#dependency-guarantees) remain available in Core. Keep the needed set compact and support caller-path membership across patterns and multiple physical representations. Do not enumerate a potentially unbounded row domain. A query on empty data describes that request. It cannot predict every dependency exposed by overriding a fallback.

### Errors and acceptance checks

Return structured errors for loading, selection, planning and intake. Preserve source spans, the use chain, selected versions, offending caller paths and resource-limit details where applicable. Keep domain violations in the answer. An internal invariant failure is a bug.

1. Compile the examples as public integration tests. Compare direct and prepared calls, including errors, explanations and dependency membership. Repeat 100, 50, 100 and retain all three answers.
2. Check missing selection in typed and untyped callers, duplicate identities after offset normalisation, version boundaries, missing coverage, repository isolation and local `now` independent of selection.
3. Exercise multiple documents, failed-load atomicity, plan lifetime, repeated uses, nested rows, shared bindings, explicit empty lists, duplicates, sealed data and exact fractions.
4. Distinguish unknown paths, absent inputs, final violations and unvisited branches. Check source ordering, fallback overrides, needed paths and demand-driven explanations.
5. Exercise the same public interface against the copied integration cases. Preserve the Lemma source and expected semantics. Keep unsupported cases visible. Use the compiler and runtime directly underneath this API, with no second evaluator or test-only compatibility layer.

## 1. Load a checked program and reuse the plan

Start with the in-memory contents of [RFC-003](RFC-003-compiled-artifacts.md). The public [lemma_engine::runtime](runtime.md) depends on the dependency-free [IR](../src/core/lib.rs). The [compiler](../README.md) uses the artifact types exported by the runtime and consumes the [parser output](../src/compiler/parsing/mod.rs). Loading a saved program must work without the parser.

- Carry the unprepared [Program](../src/core/ir/program.rs), [Annotations](../src/core/ir/annotations.rs), [Limits](../src/core/plan/reports.rs), resolved identities, caller names and source spans. Store stable labels for applications, members and binders. Keep the mapping for each occurrence even when expressions are interned together.
- Check [representation](../verification/lean/Specification/Ir/Representable.lean) and host limits before passing data to Core. Validate every table reference, including the requirement that operands precede their parent. Call [plan](../src/core/plan/mod.rs) once. Translate each rejection back to its source. Only success constructs an immutable plan holding [Prepared](../src/core/eval/context.rs) and the admitted limits.
- Give each request its own heap, request and memo. Translate keys in both directions. Reject duplicate or sealed keys before translation loses that distinction. Run [intake](../src/core/eval/mod.rs) with the admitted row limit. Preserve values, ordered violation sources and exact rational components.
- Exercise the boundary with a small checked IR fixture before connecting the parser. Test rejection of malformed references, invalid evidence, excessive limits and invalid requests. Reuse one plan for three requests and verify that no input or memo crosses requests.

## 2. Compile the first authored calculation

Use the consecutive tax case from RFC-003. The first instance reads an open income. The second explicitly binds its income to the first instance's net amount. Both retain 80 percent.

1. Parse declarations with source spans. Resolve repositories, names and effective-from dates. Assign deterministic labels and retain the original use chain for every generated member.
2. Resolve names and types, then elaborate numbers, ratios, arithmetic, data, rules, applications, projections and bindings using [SUGAR](SUGAR.md). Specialise definitions when required by ranking. Reject a genuine cycle with the relevant source locations.
3. Intern expression nodes through `Exprs::intern`. Emit annotation trees per occurrence in operand order. Use Core's [ranking](../src/core/plan/ranking.rs), [length](../src/core/plan/lengths.rs) and [step](../src/core/plan/mod.rs) checks as the acceptance criteria. The [test evidence builder](../src/core/eval/query/tests.rs) illustrates the constraints. Keep fixture generation out of the runtime.
4. Evaluate incomes 100, 50 and 100. Assert intermediate amounts 80, 40 and 80 and final amounts 64, 32 and 64. Omit income and check the exact missing source, dependency key and explanation path. Reject an attempt to supply the second instance's sealed income.

## 3. Round-trip a portable artifact

Encode the admitted input tables and mappings with explicit format and Core compatibility versions. Rebuild derived indices on load. Run the same authored fixture in a fresh process without source files. Check identical values, keys, diagnostics and source paths. Test malformed counts and truncated input before expanding the codec to each new construct.

## 4. Extend composition and temporal selection

- Run the [composition tests](ROADMAP.md#frontend-composition-milestone) for nested imports, repeated templates, shared explicit bindings and request rows. Check open descendants under `ClosedBelow` early, using a dynamically sized employee list with a common employer and individual address inputs.
- Extend expression coverage by family, including constraints, violations, lists, units and dates. Pair each translation with source-level success, error and missing-data cases where applicable. Keep partial compiler paths explicit.
- Implement [selection](RFC-002-selection-domains.md) and the [temporal tests](ROADMAP.md#temporal-conformance-tests). Keep the private selection key separate from local data. Test pins and independent row dates through the same artifact loader.

### Repository inputs and lemma std

Implement the [language contract](SUGAR.md#repository-inputs) in the frontend. Core already provides inputs, applications, projections and lazy arguments. Keep the IR, evaluator, planner limits and public proof statements unchanged. The frontend is responsible for preserving the source meaning when constructing those terms.

#### Build order

1. **Check the Core encoding with a small program.** Use two independent consumers of a handwritten global spec with a single required date. Emit one ordinary Core `given` for that input and forward its value through ordinary arguments. Inspect the emitted artifact and raw Core results before translating keys. Exercise missing, supplied, unused and locally overridden dates. Compare with an explicitly wired source program. Require ordinary admission, one writable key, one missing source and the expected membership in each dependency query. If the encoding fails, isolate the smallest failing case before extending it.
2. **Parse declarations and resolve ownership.** Record the modifier on the spec declaration in [the parser](../src/compiler/parsing/parser.rs) and expose it in inspection. Preserve normal spec identity and version selection. In [resolution](../src/compiler/resolve.rs), carry the consuming repository through local uses, aliases, lists and selection alternatives. Resolve each global field to its source before generating binding paths. Keep the unnamed root repository distinct from named repositories. Repeated entries into one repository use its same default inputs. An override follows only its own branch.
3. **Lower bindings.** Extend [path binding](../src/compiler/lower.rs) to forward only the required fields through ordinary intermediate specs. Resolve override expressions in the original caller frame. Keep the source of each field independent of the import alias, traversal order and row index. Reject conflicting bindings, type mismatches and cycles at the authored spans. Preserve local checks, fallback dependencies and violation subjects. Test a fallback that depends on another locally overridden field. Sharing a computed fallback across differently configured instances would give the wrong answer. Verify this case separately before claiming general support.
4. **Expose one public input.** Map each source to a stable caller key in both directions. Use the same mapping for inspection, intake, evaluation, explanations, missing sources and dependency membership. Reject conflicting spellings of a supplied key and attempts to write sealed destinations. Preserve distinct read paths in explanations. Never merge independent Core results or distribute request values to copies after planning. Verify artifact loading preserves the mapping.
5. **Ship the standard declaration.** Package `repo lemma` and `global spec std` as Lemma source with the complete unit tables and `data now: date`. Replace the embedded `lemma units` identity with `lemma std`. Reserve the repository and resolve imports, aliases and qualified unit names through the same mechanisms as authored specs. Use Core for conversions and date calculations. Check that importing the library alone demands nothing and that reading `std.now` never consults selection or a host clock.
6. **Exercise composition.** Reuse the [row and history cases](ROADMAP.md#frontend-composition-milestone). Cover both written and supplied rows, nested uses without a parent declaration, distinct bindings in sibling branches, early exit, unvisited versions and dynamic pins. Check the existing `ClosedBelow` and ranking requirements on emitted applications. Share selector dependencies only when they resolve to the same input. A changed global binding must affect history only through demanded expressions.

#### Acceptance cases

| Case | Expected observation |
|---|---|
| Ten consumers in one repository use the same required input | One physical key. Supplying it once satisfies every demanded read. An independent second evaluation receives no value from the first. |
| Two repositories import the same global spec | Two independent sources. Binding one to the other leaves one external requirement. |
| A caller binds the date across a boundary and a nested use overrides it | Unmodified descendants inherit the caller date. The overridden branch uses its own date. A sibling and a third repository remain independent. |
| Two staff rows use the same date and different salaries | One date key and two salary keys. A row-specific override leaves the other row unchanged. |
| A rule converts units without reading the date | No missing date. A rule reading the date without a value returns the ordinary `present` requirement. |
| A global spec other than `std` declares a rate | The same lowering works with no special treatment of dates or standard names. |
| A local member is also called `now` | The local name and `std.now` are distinct. An undeclared bare `now` remains a planning error. |

#### Decisions to confirm before stabilising the interface

- **Keys and versions.** Proposed identity is the consuming repository, resolved global spec identity including effective-from, and declared input path. Prefer `std.now` for the unambiguous root case. Specify a collision-free qualified spelling for foreign repositories, simultaneous versions and local names before publishing the key format. Never choose the first encountered alias.
- **Relative date syntax.** Keep the local `now` rule for implicit relative-date expressions until a rule for choosing a visible clock has been agreed. Explicit `std.now` is an ordinary projection.

#### Verification

Preserve the copied integration cases and their failures. Add current-language counterparts for shared inputs and date calculations. Report unsupported syntax separately from calculation failures. Run focused engine and runtime tests in Nix, including raw query and must checks. Compare with explicitly bound controls at the same limits. Inspect the emitted keys before public path translation. For each control check the value or ordered violation sources, Needed and Known membership, must results and explanation paths. Passing the Core proofs alone does not verify lowering.

## 5. Discover history inside a consuming calculation

Test the difficult case alongside the first compiler fixture. A tax rule reads a constant deduction schedule only when eligible. Another result reads it unconditionally. Both eligible and ineligible amounts can be zero.

The [Core regression](../src/core/eval/query/tests.rs) `history_follows_the_consumers_reads_even_when_the_values_agree` checks the explanation of each result separately against one memo. A schedule present elsewhere in the memo contributes no boundary to an expression that skipped it. The rule's value alone cannot identify its dependencies.

Use that test as an oracle for the lowering. Demonstrate a compiled rule that sums period contributions through ordinary list operations. Check actual demanded paths against [explain](../src/core/eval/mod.rs), including nested and pinned applications. Establish how the compiled consumer observes periods during evaluation. External explanation after evaluation alone cannot implement that consumer.

Run the [history cases](ROADMAP.md#history-conformance-tests), including missing eligibility and a July payment whose row moves when March becomes applicable. Validate the candidate period keys before committing to an external representation. Check that each step advances and that Core admits the resulting program within the declared limits.

## Release gate

Run source-to-result and artifact round-trip cases for every supported construct, then workspace Nextest, formatting, Clippy and the repository verification gate in the Nix shell. Keep compiler conformance results separate from the [proved Core contract](../verification/VERIFIED.md). Compiler verification remains a distinct milestone.
