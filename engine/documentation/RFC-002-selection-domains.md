# RFC-002. Selection domains for spec families

**Selection contract.** [SUGAR §7](SUGAR.md#7-temporal-versions) defines the settled selection rules. The [roadmap](ROADMAP.md#temporal-conformance-tests) records the required behaviour.

## 1. Decision

Keep the [Core IR and its proved contract](../verification/VERIFIED.md) unchanged. Analyse which declarations a composition can reach. Repository and name identify a family. Each declaration has a distinct effective-from date, with at most one undated base. Business conditions belong in ordinary rules. The compiler can analyse them alongside version dates without introducing additional spec selectors or precedence rules.

The compiler must preserve which choices depend on the same input. Otherwise it can reject a valid composition by checking a combination that can never occur.

## 2. Families and domains

A selection domain is a set of possible values of the selection inputs. Each definition in a family occupies a region of that domain. For a covered input the family must select exactly one definition.

Consider payroll that uses two tax families. An ordinary country rule chooses which result to read. Temporal selection determines the version within each family.

| Definition | Country rule | Version period |
|---|---|---|
| Dutch tax before reform | NL | Before 2026-01-01 |
| Dutch tax after reform | NL | From 2026-01-01 |
| Belgian tax before reform | BE | Before 2025-07-01 |
| Belgian tax after reform | BE | From 2025-07-01 |

Payroll for 2025 in the Netherlands reaches only the first definition. Payroll for 2025 in both countries reaches the first, third and fourth. The Belgian reform introduces a boundary only in the Belgian part of the domain.

## 3. Composition and binding

Include each unbound selector in the input space under its own instance path, including the row position for a list. A parent need not declare these inputs. For example, two copies can select different tax definitions through independent country inputs. Binding both countries to one parent datum makes those selections correlated.

For a caller region C in this space, an argument binding b and a callee region D, the caller inputs reaching D are

    { x in C | b(x) in D } = C ∩ b⁻¹(D)

Here b⁻¹ means preimage. The binding need not be invertible. Apply this rule along each dependency path. A slice is a region in which all statically resolved choices in the composition stay fixed. A change in a grandchild can split a slice even when the parent and child keep their definitions.

| Operation | Compiler use |
|---|---|
| Substitute bindings by taking preimages | Express a callee condition in caller inputs |
| Intersect | Restrict a dependency to reachable caller inputs |
| Take a union | Collect the inputs covered by alternatives |
| Take a difference | Identify the uncovered part of a caller region |
| Test emptiness | Discard impossible combinations and detect gaps or overlaps |

Start with half-open intervals for dates and numbers, sets for finite choices and booleans, and finite unions of products of these regions. Preserve correlations between dimensions. Projecting each dimension independently can introduce impossible combinations.

The caller's `effective` parameter initialises the private `selectionKey` of [SUGAR §7](SUGAR.md#7-temporal-versions). Unpinned uses inherit it. Literal and dynamic pins replace it for their subtrees. Rules cannot access this parameter. A declared `now` is an ordinary input of its own instance. Track a correlation between calculation data and selection only when the program establishes one, for instance through a dynamic pin that reads a local date.

A literal pin fixes one dimension. A binding to another datum changes which input selects the dependency. For expressions outside the supported algebra, retain every candidate that cannot be ruled out and validate them all. This may conservatively reject a program. It must never omit a reachable definition.

## 4. Interfaces belong to uses

Definitions in a family may have incompatible interfaces. Check each use against every candidate reachable from that consumer. Check the arguments it binds, members it reads, operations on their types and units it names. Unused members may differ. Check supplied data against the selected definition's constraints.

Suppose Tax replaces `allowance` with `tax_credit` on 2026-01-01. Old Payroll reads `allowance` and new Payroll reads `tax_credit`.

- If Payroll changes on the same date, both compositions type. The two crossed combinations are unreachable.
- If Payroll changes on 2026-07-01, reject the old Payroll use during [2026-01-01, 2026-07-01). Report the use, both definitions, the missing member and the interval.
- If a consumer reads only `tax_due` and both definitions supply it at a common type, that read remains valid across the change.

A dynamic pin to an unrestricted date must support both definitions. A request that happens to select one cannot repair an invalid interface.

## 5. Temporal lowering

Order dated declarations by their effective-from instants. Normalise fixed offsets before comparison, using UTC for an omitted offset. Reject duplicates. Each version covers its start through, but excluding, the next start. An undated declaration covers the time before the first start, or all time when there are no dated declarations.

Resolve the root in the request layer. A missing root version is a request error. Reject an uncovered literal pin or a gap in required unpinned coverage during planning. A valid dynamic pin whose supplied date selects no version yields a `no_version_in_force` violation.

### Demand-driven history

[History lists](SUGAR.md#demand-driven-temporal-history) are required in the initial frontend. Static slices serve interface validation and planning. Runtime history follows the requested calculation. A compiler may validate a dependency without consulting its dates during history discovery.

Use the existing IR and Core operations. The proposed implementation has three parts.

1. Keep the mapping from an application to its spec identity, selection source and next effective-from boundary in the compiled artifact. Track the selection actually used, including the root and nested applications.
2. Start from the consuming expression. Follow actual reads from the requested result, including only the members that expression demands. Core's [explanation](../src/core/eval/machine.rs) exposes the places reached through those reads under [ExplainLaw](../verification/lean/Specification/Ir/Answers.lean). A constant rule can introduce a version boundary even when it asks for no data. The `query` and `must` key sets alone cannot identify that case. Use the actual reads as a reference for testing the lowering.
3. For each period, advance to the earliest change among the consulted selections that vary with the interval. Clip to the requested end and rediscover demand at the next start. Keep pin expressions and their dependencies distinct from the subtree selected by a fixed pin. Use the resulting rows in ordinary list expressions, including a consumer inside the compiled program.

Demonstrate the full path with the [history conformance tests](ROADMAP.md#history-conformance-tests). Verify that the consumer can use the list during evaluation, that discovery advances within admitted bounds and that partial requests preserve the correct missing keys. Exercise a branch that becomes active only after a parent change. Ensure a missing condition never makes a merely possible dependency contribute a confirmed boundary.

### History row keys

Prototype the period start as a stable key within the consuming calculation and instance path. Compare starts by instant, including equivalent fixed-offset spellings. Keep ordinary positional indexing inside the list. Validate the candidate against the [history tests](ROADMAP.md#history-conformance-tests) before fixing the external key format.

Exercise insertion of an earlier boundary, two histories with the same start, a clipped interval and a split or removed period. Verify that surviving periods keep their inputs. Never transfer an input by position or copy it to a newly discovered period. If a missing condition prevents establishing the period, preserve its `present` requirement and defer the unresolved mapping.

## 6. Translation to Core

Resolve static choices to applications. Lower remaining selections to `choose` over applications with ordinary argument bindings. Preserve correlations by specialising uses to their reachable candidates before forming instance types. Share definitions where possible. Avoid enumerating the full product of independent families.

The existing [application and projection rules](../verification/lean/Specification/Ir/Typing.lean) check arguments and member reads across the candidates represented in the IR. The compiler must justify each narrowing. Retain source locations and selection regions for diagnostics.

## 7. Conformance and future proofs

Test these properties during implementation. Formalising the source semantics and translation in Lean is deferred under the [roadmap](ROADMAP.md). The eventual proof obligations are

1. Domain operations preserve membership and narrowing retains every reachable definition.
2. Selection and transitive composition agree with the source semantics under each binding, including pins and shared inputs.
3. Slices are disjoint and cover exactly the intended region. Gaps produce the specified planning error, request error or violation.
4. Accepted programs lower to well-typed, well-ranked Core programs.
5. The lowered program preserves values and violations, including source identity and order. Unselected alternatives cannot affect the answer.

Use the country and reform cases above as regression tests, together with a grandchild change, a pinned subtree, an uncovered dynamic date and a calculation whose demanded periods differ from the static slices.

## 8. Compiler coverage

The [resolver](../src/compiler/resolve.rs) partitions a dynamic selection at the effective starts of the selected declaration and its unpinned descendants. An unpinned child changes within its parent’s interval. A literal pin starts a separate selection. The [concurrent reform test](../src/compiler/tests.rs) changes a parent and child on the same day. Moving just the parent change later produces a diagnostic for the intervening interval.

The [history tests](../src/compiler/tests/history.rs) check which of those candidate boundaries each calculation actually consults. The [supported scope](../README.md#supported-scope) describes restrictions on nested selection. Analysis of arbitrary correlations between separate data-driven selectors and formal proofs of translation remain separate work.
