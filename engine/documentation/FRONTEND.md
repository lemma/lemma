# Compiler contracts

The compiler resolves source declarations and emits a program, annotations and source mappings. Core admits the program. The [runtime](runtime.md) maps each request into the selected plan and decodes its results. See the [engine guide](../README.md) for executable examples and the [lowering rules](SUGAR.md) for the translation of each construct.

## Verification boundary

The Lean proof starts at Core. The [roadmap](ROADMAP.md#runtime-verification) sets out the separate obligations for loading and execution.

- Split lowering into pure, deterministic transformations that can be tested and verified independently. Pass all dependencies explicitly and keep file access and other external effects outside the transformations.
- Define each transformation’s contract before implementing it. Specify the inputs and their required invariants, the outputs and their guaranteed invariants, the errors it can report and the observable behaviour it must preserve.
- Trace each generated IR occurrence back to its source construct and instance path, including when several occurrences share an interned expression.
- Add conformance tests for each transformation alongside its implementation. Check the contract on successful inputs, boundary cases and rejected inputs. For example, when two rows use the same definition, verify that each missing input maps back to its own row.

## Selection and inspection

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

## Data and paths

- `data! { ... }` constructs `Data`. For dynamic requests use `Data::new()` and `data.insert(path, value)`. Both retain duplicate detection, including aliases resolving to the same input. A duplicate never overwrites an earlier value. Reject it by intake at the latest.
- Inputs, outcomes, diagnostics and dependency membership use dotted paths such as `staff.2.address.postcode`. Resolve segments against the plan. Rows are one-based. A key field is ordinary row data. A result position follows the resulting list's order. Preserve the original input path when explaining a reordered row.
- Accept booleans, text, exact integers and typed values for decimals, fractions, ratios, amounts, dates, times, ranges and lists. Preserve decimal digits and rational components. Text stays text. Require explicit conversion for binary floating point. Resolve qualified units in their instance and accept a shorter spelling only when unambiguous.
- Supply instance lists as ordered rows, for example `data! { "staff": [{ "salary": 4000 }, { "salary": 3500 }] }`. An empty list replaces written rows. Omission leaves defaults in force. Row objects may omit open fields. Each row owns its descendants, including when a configured template or input value is reused. Check explicit row paths against the effective row count.
- Reject malformed paths and representations, unknown inputs, sealed bindings, private keys and requests outside the admitted limits. Preserve Core's distinction between invalid requests and valid input that violates a rule or a declared constraint when read.

## One answer per request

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

## Errors

Loading, selection, planning and intake can reject a request. Preserve source locations and caller paths in diagnostics. An accepted evaluation returns values or violations. A missing input can give a `present` requirement without invalidating the request.

## Repository inputs and lemma std

The [repository input contract](SUGAR.md#repository-inputs) uses ordinary Core inputs, applications, projections and lazy arguments. The compiler shares the input within the consuming repository. A binding can supply a value across a repository boundary.

| Case | Expected observation |
|---|---|
| Ten consumers in one repository use the same required input | One physical key. Supplying it once satisfies every demanded read. An independent second evaluation receives no value from the first. |
| Two repositories import the same global spec | Two independent sources. Binding one to the other leaves one external requirement. |
| A caller binds the date across a boundary and a nested use overrides it | Unmodified descendants inherit the caller date. The overridden branch uses its own date. A sibling and a third repository remain independent. |
| Two staff rows use the same date and different salaries | One date key and two salary keys. A row-specific override leaves the other row unchanged. |
| A rule converts units without reading the date | No missing date. A rule reading the date without a value returns the ordinary `present` requirement. |
| A global spec other than `std` declares a rate | The same lowering works with no special treatment of dates or standard names. |
| A local member is also called `now` | The local name and `std.now` are distinct. An undeclared bare `now` remains a planning error. |

## Histories

Each requested rule discovers its own boundaries from the declarations it reads. A change to an unread declaration contributes no period. A change to a declaration that was read can introduce a period even when its value is unchanged.

The [selection contract](RFC-002-selection-domains.md#demand-driven-history) describes the translation. The [history tests](../src/compiler/tests/history.rs) cover clipping, eligibility, missing inputs and row identity. The [Core tests](../src/core/eval/query/tests.rs) check which reads an explanation records when alternatives agree.
