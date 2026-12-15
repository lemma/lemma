# Running a compiled Lemma calculation

The [lemma_engine::runtime](../src/runtime/mod.rs) runtime loads an artifact, checks it with the IR planner and evaluates independent requests against one immutable plan. It has no dependency on the parser or compiler. See the [compiler guide](../README.md) for source syntax and history calculations.

## Loading

Use `ExecutionPlan::from_bytes(bytes, max_bytes, host)` to load a saved artifact. Set the byte ceiling and the host’s step and row ceilings at the receiving boundary. The artifact records its required limits. A host that cannot admit them rejects the program. For an in-memory artifact use `Artifact::load(host)`.

Loading requires a 64-bit target. The reader checks the format and Core versions, numeric representations, table references, expression and evidence order, occurrence counts and caller mappings. Core checks the resulting program and annotations. A rejection includes the Core report and the relevant source location. The reader builds derived indexes only for the local plan. A saved program includes no request, memo, heap or admission decision.

Admission establishes properties of the IR. It cannot certify who supplied the artifact, whether a source map is authentic or whether the compiler preserved the author's intent. Use a trusted distribution channel for programs.

## Calling a plan

- `plan.sources().selection` gives the exact UTC instant used at compilation. The identity of each selected definition has its own effective start. Use `evaluate_at` when a request includes the selection instant. Use `evaluate` when the caller has already selected the plan.
- Build a new `Input` for each request. Resolve names with `plan.key`. A path is a sequence of typed segments. For a salary in the second row, use `Member("staff")`, `Position(2)`, `Member("salary")`. Supply the number of replacement rows on the list member itself. To keep the written rows, omit that count.
- Supply each path once. The plan resolves row replacements and selectable versions before intake. The row limit applies to the delivered Core request. For example, two rows delivered to each of two selectable versions count as four rows. For changing defaults, the runtime supplies an internal presence flag at the exact instance and row of the override. Graph keys for that flag translate to the corresponding public input. Callers cannot supply internal history fields by name or by physical ID. An invalid request returns `RequestError`. A valid request with a missing datum can still evaluate. Only calculations that depend on the missing datum need its value.
- `evaluate` computes root outcomes. Explanations and traces replay the root memo directly when there is room for replay. A nested result lookup, dependency query or replay that needs the full memo computes it once and keeps it with the answer.
- Use `answer.outcome_at(&path)` to read a result by name. For `staff.2.address.postcode`, pass `[Segment::Member("staff".into()), Segment::Position(2), Segment::Application("address".into()), Segment::Member("postcode".into())]`. Positions start at one and follow the order of the resulting list. A violation stops the lookup and is returned unchanged. An empty path, unknown name or invalid position returns `None`.
- Use `answer.outcome` for a root value or violation by label, `answer.violations` for ordered subjects and requirements, and `answer.explain` for the actual reads. Use `answer.trace` to associate each explained read with its selected definition, instance path, binder positions and source locations. An interned expression can occur at several locations within the declaration. The trace retains all matching locations. Each violation source exposes its authored text, when present, in `message`. The loader checks message references against the saved text table. Heap IDs and requirement payloads belong to the answer that produced them.
- Use `answer.query` for Needed and Known and `answer.must` for mandatory keys. A caller path can have several internal representations. Test the keys returned by `answer.keys` against the graph on that same answer. Use `plan.caller_path` to translate a physical key back to its caller path.

## Named inputs and results

Use `input.set(&plan, "first.income", value)` with a `ReqVal`. Resolve output by name
with `answer.get("first.net")`. A known result has either a typed value or an ordered
list of violation sources. An unknown path returns `None`. Numbers expose the exact sign,
numerator and denominator. For explanation and dependency calls use `plan.label("net")`
to resolve a root rule. See the [standalone runtime application](../examples/run_tax.rs).

## Input values

Use `Input::supply_instant` for dates, measured in UTC microseconds since 0001-01-01. For a date inside a list or range, build each value with `input.instant` and append it to `input.values`. The calculation checks the calendar bounds of both range endpoints and every list item when read. Read a date with `answer.date`. Calendar arithmetic runs in the admitted program. The selection instant is separate from all request data.

Use `input.time` and `answer.time` for signed UTC microseconds from midnight. Values lie strictly between minus 24 hours and plus 48 hours. A negative value denotes a time on the preceding UTC day.

For a scalar list, append its items to `input.values` and supply `ReqVal::List` with their indices. For a range, append the endpoints first and supply `ReqVal::Range` with those two indices. Amount factors refer to paths in `input.paths`. Each index belongs to the current input. A malformed index fails request validation. A valid value that breaks a declared constraint produces a violation when read.

For the exact input representation and validation rules see [input.rs](../src/runtime/input.rs). The [runtime tests](../src/runtime/tests.rs) exercise malformed programs, fresh admission after transfer, row replacement, and plan reuse.
