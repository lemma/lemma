# Plan: core IR proof of concept

Design Lemma's core intermediate representation first, from the semantics, and then define the current surface language as sugar over it. The surface syntax does not shape the core. Every surface construct must be expressible as a core pattern. A construct that cannot be expressed is a finding: either the core lacks a concept, or the construct does not belong in the language.

This is a design experiment, not a replacement engine. The outcome is a core definition, a sugar mapping, a findings report and a recommendation.

## Questions the PoC answers

1. Does Lemma's semantics fit a small, total, typed core whose definition is short and precise?
2. Does every construct of the current AST map to a core pattern, and which ones do not?
3. Do cycles, ordering, unit scales, time, globals and explanation each become a property of the core, rather than a separate mechanism?
4. Does the core, reached through the sugar, agree with the current engine on values, vetoes (including veto kind) and the considered set?
5. What does compiling the core into an efficient physical schedule cost in allocations?

## Direction

1. **Core.** Terms, types and evaluation, defined and implemented on their own. Tests build core terms directly. No parsing.
2. **Queries.** Operations over the core graph: interfaces, diffs, demanded sets, change points, as-of views.
3. **Sugar.** For every AST construct, the core pattern it denotes. The mapping is designed from the core towards the surface.
4. **Elaboration.** Implement the sugar as AST to core, only to run existing specs for the differential comparison.
5. **Resugaring.** Present core results and traces in surface terms, for explanation.

## Core model

These are the semantic commitments already agreed. Phase 0 makes them precise.

- **A spec is an expression:** a function from parameters to a record of results.
- **The core is first-order.** Every application names its spec statically. Results of applications (records, lists of records) are first-class values: rules return them, branches choose between them, slots receive them. An unapplied spec is never a value. A version choice is a `Choose` over a finite set of statically named bodies, which keeps it first-order.
- **Parameters are what can be provided.** A parameter may have a default. Its constraints are refinement types.
- **Results are `let` definitions** that may reference each other, with no cycles (well-founded `let`).
- **Application with arguments is the only way to combine specs.** Applying some arguments is partial application. A bound argument is removed from the function's type, which is what sealing means.
- **Only parameters can be provided.** A result can never be overridden. This holds by construction.
- **Implicit parameters, bound by the nearest provider in scope.** These replace globals.
- **Two independent time parameters, and no system clock.** `?now` is a global value: the request's effective date, overridable by a provider for a scope. `?effective` is the version instant that selects temporal versions. A pin selects a version and never changes `now`.
- **Values:** primitives, records, lists, and `Veto` with a reason and provenance (missing data, computation, user-defined).
- **Primitive operators:** arithmetic, comparison, `and` / `or` / `not`, conversion, `Choose` (ordered branches with a default), and list operators (map, fold, filter, sort, top, first, last, find by key).
- **Units are small functions.** A scale is a function applied per instance, conversion is application, and dimensions are checked statically by the type system.
- **Recursion is structural recursion over input data only.** This covers self-lists. The core is total.
- **No identity beyond value.** Two applications with equal arguments are equal and may share one evaluation (hash-consing). "Rows agree on factors" therefore means equal values.
- **The graph is the hash-consed term DAG of the expression.**
- **"Considered" means the demanded set of a call-by-need evaluation, under a fixed demand order.** Explanation shows exactly that set: the branches taken and rejected, and nothing else. The demand order (for `and`, `or`, `Choose`, list operators) is part of the semantics, so explanation is deterministic (rule 7).
- **The versions of a spec are a list.** `versions(n)` has one element per period between version boundaries, each holding its period and its version's instance. Selection (unpinned, pinned, dynamic pin) is a `find` on that list, and a calculation over time is a fold over `within(versions(n), period)`, which vetoes when the versions do not cover the period. There is no separate operator for time.

## Three layers

1. **Logical core graph.** The single source of truth, with spans carried from the surface through elaboration.
2. **Physical schedule.** Compiled from the core, free to optimize: inline unit functions, hash-cons applications, constant-fold time when it is known, skip anything not demanded.
3. **Explanation.** The demanded set replayed over the logical graph, with values from the evaluation memo, and resugared into surface terms.

## Setup

- Worktree `../lemma-unified-graph`, branch `poc/unified-graph`, based on `b43ed80` (`release/0.11.4` WIP commit). Later changes on `release/0.11.4` are not included.
- Code lives in `core/` at the repository root, beside `engine/`: the crate `lemma-core`, not published, with no dependencies. It does not depend on `lemma-engine`. What it reuses (exact rational arithmetic and the bigint it rests on) is copied from the engine and trimmed to what the core uses; dates are its own. When the core replaces the engine, `engine/` is deleted.
- `engine/` is not changed. `clippy --all-features` and `dead_code = "deny"` apply to `core/` as to every workspace crate.
- Every command runs through `nix develop`. Before any change, run a baseline `nix develop -c cargo nextest run --workspace`.
- An unfinished path is `todo!()` (rule 9). Invalid input returns `Err` with a span. Impossible states panic with `BUG:` (rules 2 and 3).

## Phases

### Phase 0: core definition

Write `core/CORE.md`. It defines:

- the term grammar: variables, functions, application (including partial application), records, projection, `let`, implicit parameters and providers, primitives, `Choose`, list operators, structural recursion, `Veto`;
- the types: primitives, records, lists, function types, refinements (constraints, options), and units with dimensions;
- the typing rules, including the well-founded `let` check, which is the one cycle check;
- evaluation: call-by-need, the fixed demand order, Veto propagation;
- the demanded set, which is the explanation;
- totality: why every well-typed term terminates;
- primitives (rational arithmetic, comparison, calendar and datetime operations) as a parameterized interface with stated properties, so the core is proven relative to them;
- the theorems the core must satisfy:
  1. type soundness: a well-typed term evaluates to a value of its type or to a Veto, never to a stuck state;
  2. termination, following from first-order application, acyclic spec dependencies, well-founded `let` and structural recursion over finite input;
  3. determinism of values and of the demanded set;
  4. Veto totality and preservation of provenance;
  5. explanation faithfulness: every value in the demanded set equals the value evaluation produced;
  6. dimension soundness: well-typed unit arithmetic never mixes dimensions.

Metric: the size of `CORE.md` and the number of typing and evaluation rules.

### Phase 1: core implementation

- Term store with hash-consing and spans.
- Type checker.
- Naive reference evaluator that follows `CORE.md` directly and records the demanded set.
- Tests written directly as core terms, using real domain values:
  - arithmetic and `Choose`;
  - partial application and sealing;
  - implicit parameters with nested providers;
  - lists and folds;
  - structural recursion;
  - unit functions with a dynamic scale;
  - a time-dependent rate.
- Property tests: determinism of values and of the demanded set; every well-typed term evaluates to a value or a Veto.

### Phase 1b: mechanization in Lean 4

Runs in parallel with phase 1.

- Add Lean 4 and Lake to `flake.nix`. No project tool comes from the host.
- Formalize `CORE.md`: terms, types, typing rules, evaluation, the demanded set, and the primitive interface.
- Prove theorems 1 to 6 from phase 0, relative to the primitive interface.
- Make the Lean evaluator executable, as the oracle for the differential comparisons in phases 4 and 5 and for fuzzing.
- Record every ambiguity or imprecision in `CORE.md` that formalization exposes, and fix `CORE.md` and the Rust core to match.

### Phase 2: queries

Written as operations over the core graph, each with tests:

- `interface(term)`: the function type, meaning the parameters and their types plus the results and their types;
- `interface_diff(a, b)`: added, removed and changed parameters and results;
- `demanded(term, arguments)`: the demanded set, which is the explanation;
- `segments(term, period)`: the periods over which a result does not change because of the version instant, for tooling;
- `as_of(term, instant)`: partial evaluation with the time parameter fixed, which gives the view of a spec as it reads on a date;
- reachability and dependencies.

The planning checks that live outside the type checker are written as queries.

### Phase 3: sugar mapping

Write `core/SUGAR.md`. For every construct in `engine/src/parsing/ast.rs`, it gives the core pattern the construct denotes, with an example in both forms. Constructs that need attention include:

- `spec`, `data` (literal, typed, with constraints, `suggest`, `help`), `rule`, `unless`, `veto`;
- `uses` with `-> with`, `uses global` and providers, sealed slots, references between data and rules;
- instance lists, value lists, keys, list commands, rows read through `Project`, self-lists;
- `measure` and `ratio` types, `-> unit` literal and dynamic, compound units, `as`;
- `now`, date and time sugar (`past`, `future`, calendar windows);
- temporal versions (`spec name date`), unpinned, pinned and dynamic `uses`. Assess whether they are sugar over `Choose` on the time parameter plus binding time at application. Record what the coverage and interface checks become.
- `repo` and `@owner/repo` qualifiers.
- Instances as values: `-> with x: i` is an error because `i` is "a Spec reference, not a value" (`cli/documentation/learn/composing_specs.md`), while the same alias is a value in `rule chosen: i unless ...` and in a list slot (`-> with children: left, right`). In the core the only difference is a scalar parameter type versus a record type. Assess whether a parameter of record type (a single-instance data slot) is a core concept the surface lacks.

Every construct is classified as:

- **sugar:** it maps cleanly;
- **core gap:** the core needs a new concept, recorded and justified;
- **surface only:** metadata such as `suggest` and `help`;
- **does not fit:** a candidate for removal, with the reasons.

Metric: the share of AST constructs classified as sugar, and the list of everything else.

### Phase 4: elaboration and differential comparison

- Implement the sugar mapping as AST to core, keeping spans on every term.
- Corpus:
  - `engine/tests/fixtures`, `engine/benches/specs` and documentation examples, limited to what the mapping covers, with data sets taken from the existing tests;
  - the scenarios from `cycles_through_*.rs`, `bound_reference_slot_reads.rs`, `scale_target_dependency_edges.rs`, `dynamic_measure_unit_scales.rs`, `dynamic_effective.rs` and `global_uses.rs`.
- For each rule, compare the value or Veto, and the veto kind, between the engine, the Rust core and the Lean evaluator. For planning failures, compare whether it fails, not the message text.
- If this holds, add a differential fuzz target in `engine/fuzz`.

### Phase 5: explanation through resugaring

- Resugar the demanded set into surface terms.
- Compare its structure with the current engine's explanation on the `explanation_*` scenarios. Compare structure, not text formatting.

### Phase 6: versions as a list

- Implement `versions(n)` with its static boundaries, `within` with its coverage veto, `family(n)` typing, and the date range primitives they need (`CORE.md` 5.7).
- Elaborate temporal versions and the three `uses` forms onto `find` over `versions(n)`, and compare with the engine's version selection and coverage errors.
- Build interest over a period with rates that change between versions as a fold over `within(versions(rates), period)`, plus a period the versions do not cover, which must veto.
- Propose a surface syntax for pulling the versions of a spec into a list, without implementing it.

### Phase 7: physical schedule and cost (after a separate decision)

- Compile the core into a flat program: inline unit functions, hash-cons applications, constant-fold time.
- Translation validation: for each compiled plan, check that it simulates its core term, rather than proving the compiler correct in general.
- Measure against `engine/tests/eval_allocations.rs` and the `evaluate` and `memory` benches.
- Report the numbers as measured. There are no targets.

## Divergences and bugs

- A divergence that turns out to be an engine bug follows AGENTS.md halt-and-raise: stop and report it before continuing. An engine panic is fixed with a regression test and reported.
- Core and elaboration bugs are fixed as they are found.
- Commits go on `poc/unified-graph` only, without attribution lines.

## Stop criteria

- If the core needs a concept that breaks totality, determinism or first-order application, stop and report.
- If more than a handful of AST constructs end up as "does not fit", stop after phase 3 and report. That result answers question 2.

## Deliverable

`report-core-ir-poc.md` in this worktree, covering:

- the size of `CORE.md` and its rule count;
- the status of each theorem (proven, stated or open), and every ambiguity that formalization exposed;
- the classification of every construct from `SUGAR.md`;
- PoC lines per concern, compared with the matching engine subsystems;
- every divergence from the engine, classified as a PoC bug or an engine bug;
- allocation and timing figures, if phase 7 ran;
- a recommendation: continue, change the design, or stop.
