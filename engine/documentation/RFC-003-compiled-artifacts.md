# RFC-003. Compiled artifacts and execution plans

**Implemented in the [runtime](runtime.md).** The compiler produces a portable artifact. A runtime can load it without the compiler or source files, check it once, then evaluate independent requests. The runtime keeps the Core IR unchanged. See the [roadmap](ROADMAP.md) for priorities.

## 1. Core contract

[plan](../src/core/plan/mod.rs) checks a program, annotations and limits. It returns success or reports. [Prepared](../src/core/eval/context.rs) adds internal expressions for unit sizes and builds reusable lookup tables. Its constructor accepts a program and annotations directly. It does not check admission or retain the limits.

The execution plan owns a prepared program and the exact limits under which it passed planning. Only successful loading can construct a plan. The runtime keeps its contents immutable.

## 2. What travels between processes

| Artifact field | Purpose |
|---|---|
| Format and Core compatibility versions | Let the loader reject unsupported encodings and semantics |
| Program before preparation | Carry the definitions, root, expressions and measures |
| Annotations | Supply evidence for the planner to check |
| Limits | Record the step and row limits required for admission |
| Interface and source mapping | Translate caller keys, units, results, violation subjects and explanation paths |

Preserve the [composition rules](SUGAR.md#4-uses) across export and load. The interface maps caller paths to internal keys and back, including row positions and nested uses. Shared definitions and internal specialisations must preserve separate input paths and the source of each binding.

Keep derived lookup tables, heap identifiers, request data and evaluation memos local to the runtime. Rebuild the tables on load. The runtime uses a single resolved root per artifact. Preserve the resolved repository, name and effective-from date for each declaration. Root selection follows [SUGAR §7](SUGAR.md#7-temporal-versions).

For [demand-driven history](RFC-002-selection-domains.md#demand-driven-history), retain enough information to identify consulted applications, follow their selection contexts and find their next version changes. Discover periods separately for each requested calculation and its data.

## 3. Loading and evaluation

1. Check the host byte limit before decoding. Check compatibility and the step and row limits before planning. Validate the structure, references and mapping tables. Establish the [representation requirements](../verification/lean/Specification/Ir/Representable.lean) for the program, annotations and limits before calling Core.
2. Run `plan` on those inputs. Reject a failed plan with its reports. An artifact cannot assert its own admission.
3. Build `Prepared` once and retain the accepted limits. A change to the program, annotations or limits requires a new plan.
4. For each request, check that the resolved root matches the caller's selection date. Keep the selection key private. Map any declared `now` by its ordinary instance path. Create fresh request storage and a heap, translate the caller's data and check request representability. Construct the context from the shared plan and run [intake](../src/core/eval/mod.rs) with the plan's row limit. Reject invalid requests before evaluation.
5. Evaluate accepted requests and map values or violations back to caller names. Keep violation sources in order. For explanations and dependency queries, use the places and answers required by the [Core contract](../verification/lean/Specification/Ir/Answering.lean).

A process restart repeats loading and planning. Repeated requests against the same loaded plan require no recompilation or replanning.

## 4. Verification boundary

The [proved contract](../verification/VERIFIED.md) applies to the admitted IR under its stated assumptions. The compiler, artifact codec and translation of requests and responses remain outside that proof. A compiler that replaces multiplication with addition can emit valid IR and return a wrong business result. Test observable outcomes from authored source through the runtime.

The current representation assumes a 64-bit platform. Assess other targets, including wasm32, separately before claiming the same guarantees. Admission also does not guarantee available host memory.

## 5. Acceptance tests

- Compile the consecutive tax calculation with a net rate of 80% twice in succession. For income 100, check the two results are 80 and 64. Verify the explanation distinguishes both instances and uses the caller's names.
- Load once and evaluate incomes 100, 50 and 100. Check final results 64, 32 and 64, with one planning call and independent request state. Repeat after loading the saved artifact in a fresh process without source files.
- Omit a required income and check the `present` source and requested key. Check that supplying it on the next request gives the expected value.
- Run the [history tests](ROADMAP.md#history-conformance-tests) after loading without source files. Reuse one plan for different requested rules and data. Verify independent periods and caller-visible row paths. Repeat the missing eligibility and July payment cases to check that loading preserves the missing key and the payment’s period across row renumbering.
- Replay the [temporal conformance tests](ROADMAP.md#temporal-conformance-tests) after loading. Check version choices, independent local `now` inputs across pins and rows, and equivalent fixed-offset spellings.
- Repeat the [row isolation tests](ROADMAP.md#frontend-composition-milestone) after loading without source files. Check that missing inputs and violation subjects identify the correct row and nested member.
- Reject unsupported versions, malformed references, invalid evidence and limits above host policy. Check that failed intake never reaches evaluation.

## 6. Artifact format

The [codec](../src/runtime/codec.rs) uses JSON format 1 and requires an exact match for the workspace Core version. A caller selecting among several roots stores one artifact per resolved root. A history artifact can expose several calculations under that root.

The [source map](../src/runtime/source.rs) retains identities, application names, member and unit names, temporal types, requirement messages and occurrence spans. An explanation can report every matching occurrence of an interned expression within its owner without reopening the document. The artifact does not contain the source text.
