# Frontend implementation plan

The [roadmap](ROADMAP.md) defines the release criteria. The initial frontend includes demand-driven history. Build one source-to-result path first, then extend that path. Keep the compiler and artifact loader outside the translated Core crate.

## Design for formal verification

Apply these requirements from the first implementation. Defer Lean proofs until the lowering stabilises, as set out in the [roadmap](ROADMAP.md#work-plan).

- Split lowering into pure, deterministic transformations that can be tested and verified independently. Pass all dependencies explicitly and keep file access and other external effects outside the transformations.
- Define each transformation’s contract before implementing it. Specify the inputs and their required invariants, the outputs and their guaranteed invariants, the errors it can report and the observable behaviour it must preserve.
- Trace each generated IR occurrence back to its source construct and instance path, including when several occurrences share an interned expression.
- Add conformance tests for each transformation alongside its implementation. Check the contract on successful inputs, boundary cases and rejected inputs. For example, when two rows use the same definition, verify that each missing input maps back to its own row.

## 1. Load a checked program and reuse the plan

Start with the in-memory contents of [RFC-003](RFC-003-compiled-artifacts.md). A runtime package depends on Core. A compiler package depends on the runtime's artifact types and consumes the [parser output](../engine/src/parsing/mod.rs). Loading a saved program must work without the parser.

- Carry the unprepared [Program](src/ir/program.rs), [Annotations](src/ir/annotations.rs), [Limits](src/plan/reports.rs), resolved identities, caller names and source spans. Store stable labels for applications, members and binders. Keep the mapping for each occurrence even when expressions are interned together.
- Check [representation](lean/Specification/Ir/Representable.lean) and host limits before passing data to Core. Validate every table reference, including the requirement that operands precede their parent. Call [plan](src/plan/mod.rs) once. Translate each rejection back to its source. Only success constructs an immutable plan holding [Prepared](src/eval/context.rs) and the admitted limits.
- Give each request its own heap, request and memo. Translate keys in both directions. Reject duplicate or sealed keys before translation loses that distinction. Run [intake](src/eval/mod.rs) with the admitted row limit. Preserve values, ordered violation sources and exact rational components.
- Exercise the boundary with a small checked IR fixture before connecting the parser. Test rejection of malformed references, invalid evidence, excessive limits and invalid requests. Reuse one plan for three requests and verify that no input or memo crosses requests.

## 2. Compile the first authored calculation

Use the consecutive tax case from RFC-003. The first instance reads an open income. The second explicitly binds its income to the first instance's net amount. Both retain 80 percent.

1. Parse declarations with source spans. Resolve repositories, names and effective-from dates. Assign deterministic labels and retain the original use chain for every generated member.
2. Resolve names and types, then elaborate numbers, ratios, arithmetic, data, rules, applications, projections and bindings using [SUGAR](SUGAR.md). Specialise definitions when required by ranking. Reject a genuine cycle with the relevant source locations.
3. Intern expression nodes through `Exprs::intern`. Emit annotation trees per occurrence in operand order. Use Core's [ranking](src/plan/ranking.rs), [length](src/plan/lengths.rs) and [step](src/plan/mod.rs) checks as the acceptance criteria. The [test evidence builder](src/eval/query/tests.rs) illustrates the constraints. Keep fixture generation out of the runtime.
4. Evaluate incomes 100, 50 and 100. Assert intermediate amounts 80, 40 and 80 and final amounts 64, 32 and 64. Omit income and check the exact missing source, dependency key and explanation path. Reject an attempt to supply the second instance's sealed income.

## 3. Round-trip a portable artifact

Encode the admitted input tables and mappings with explicit format and Core compatibility versions. Rebuild derived indices on load. Run the same authored fixture in a fresh process without source files. Check identical values, keys, diagnostics and source paths. Test malformed counts and truncated input before expanding the codec to each new construct.

## 4. Extend composition and temporal selection

- Run the [composition tests](ROADMAP.md#frontend-composition-milestone) for nested imports, repeated templates, shared explicit bindings and request rows. Check open descendants under `ClosedBelow` early, using a dynamically sized employee list with a common employer and individual address inputs.
- Extend expression coverage by family, including constraints, violations, lists, units and dates. Pair each translation with source-level success, error and missing-data cases where applicable. Keep partial compiler paths explicit.
- Implement [selection](RFC-002-selection-domains.md) and the [temporal tests](ROADMAP.md#temporal-conformance-tests). Keep the private selection key separate from local data. Test pins and independent row dates through the same artifact loader.

## 5. Discover history inside a consuming calculation

Test the difficult case alongside the first compiler fixture. A tax rule reads a constant deduction schedule only when eligible. Another result reads it unconditionally. Both eligible and ineligible amounts can be zero.

The [Core regression](src/eval/query/tests.rs) `history_follows_the_consumers_reads_even_when_the_values_agree` checks the explanation of each result separately against one memo. A schedule present elsewhere in the memo contributes no boundary to an expression that skipped it. The rule's value alone cannot identify its dependencies.

Use that test as an oracle for the lowering. Demonstrate a compiled rule that sums period contributions through ordinary list operations. Check actual demanded paths against [explain](src/eval/mod.rs), including nested and pinned applications. Establish how the compiled consumer observes periods during evaluation. External explanation after evaluation alone cannot implement that consumer.

Run the [history cases](ROADMAP.md#history-conformance-tests), including missing eligibility and a July payment whose row moves when March becomes applicable. Validate the candidate period keys before committing to an external representation. Check that each step advances and that Core admits the resulting program within the declared limits.

## Release gate

Run source-to-result and artifact round-trip cases for every supported construct, then workspace Nextest, formatting, Clippy and the repository verification gate in the Nix shell. Keep compiler conformance results separate from the [proved Core contract](VERIFIED.md). Compiler verification remains a distinct milestone.
