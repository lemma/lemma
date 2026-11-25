# Plan: the new core, theorem first

## Goal

A small Rust implementation of the Lemma IR of `core/CORE.md`, proven. Aeneas generates Lean from that Rust, and every theorem is about the generated functions. It replaces the engine.

**The hard guarantee:** a spec that plans, always runs. Planning counts the most steps any request within the limits can take, and rejects a program above the step limit. The plan carries that bound. The evaluator runs on it as fuel, and a theorem says that the fuel never runs out.

## How it works

1. **Skeleton.** The IR's data types and function signatures in Rust, with `todo!()` bodies.
2. **Generate.** Charon and Aeneas translate it to Lean. A `todo!()` becomes a function that fails.
3. **Laws.** Every rule of `CORE.md` becomes one law about the generated function. For example: `eval` of `choose` is the last branch whose condition is true, else the default. Every law fails at first.
4. **Implement.** Replace one `todo!()` at a time, until its laws are proven.

The Rust is the only implementation. There is no evaluator, checker or other model in hand-written Lean: the hand-written Lean states laws and theorems, defines only what they need to be stated, and proves them.

## Rules

1. **Statements first.** The laws of a slice are written, as sentences and in Lean, before any body of that slice. The user delegated their approval on 2026-11-23, as long as `CORE.md` says how Lemma is supposed to work.
2. **One slice at a time.** The next slice starts when the laws of this one are proven. Work does not stop for the user between slices. Parts that no slice before them changes (exact arithmetic, the calendar, the mathematics of the approximate functions) may be built ahead.
3. **Nothing is copied.** The new Rust is written from `CORE.md`. `engine/` and the old `core/src` are never its source, and are never made to translate.
4. **Rule for rule.** Every Rust function names the rule of `CORE.md` it implements. Every rule has one law.
5. **`CORE.md` is settled first.** A slice starts from the final text of its rules. If the text turns out wrong, work stops and the user decides.
6. **Nothing on the side.** No oracle, no comparison with the engine, no new directory or crate without the user's word. Tests do not replace a law.
7. **Clean proofs.** No `sorry`, no axiom beyond `propext`, `Classical.choice` and `Quot.sound`, no warning. Nothing is excluded from the translation or marked opaque. No external dependencies.
8. **Aeneas runs on the new code only.** `xtask verified` is the command. `xtask translate` stays, and is not used until the plan is done.
9. **Every command runs through `nix develop`.** Commits stay on `poc/unified-graph`, without attribution lines. Nothing is pushed without being asked for. `engine/` is not changed.

## Functions

| Function | Answer |
|---|---|
| `plan` | For a program and limits: the execution plan with its step bound, or every rejection. A term is not reported when one of its parts is. |
| `intake` | For a plan and a request: accepted, or why the request is not well formed or not within the limits |
| `eval` | For a plan and an accepted request: the answer of every result |
| `sweep` | For a plan and an accepted request: the answer of every result and, recursively, of the elements and fields of the lists and instances they hold |

The answer has its final shape from the first slice: value or veto with its reason, open keys, asked keys, and the explanation. The explanation lists each place once, with links to what it read. Adding these later would change every law.

A step is the evaluation of one term in one place, once. `CORE.md` defines a place and the bound; each slice adds its part of the bound. The evaluator is a loop with its own stack.

## Slices

Each slice covers `plan`, `intake` and `eval` for its part of the grammar.

| # | Slice | `CORE.md` |
|---|---|---|
| 1 | Booleans, open parameters of a request, `not`, `choose`, `veto` | 5.2, 7.2 to 7.4, 7.6 to 7.8, 10 |
| 2 | Numbers and ratios: exact arithmetic, comparison; `and`, `or`, `is_veto` | 7.5, 7.7, 8.1, 8.2 |
| 3 | Definitions, results, applications, projections, defaults, refinements, implicit parameters and providers | 5.1, 5.3, 5.4, 6, 7.1, 7.8, 7.9 |
| 4 | Lists and their operators, request rows, recursion over rows | 5.5, 7.10 |
| 5 | Measures: families, units, unit sets, owners and origins | 3.3, 4, 6.3, 7.11 |
| 6 | Dates, times, the calendar, texts, ranges, `?now` and `?effective` | 3.4, 7.12, 8.4, 9 |
| 7 | Approximate functions | 8.3 |
| 8 | The sweep | 10.4 |

## Theorems over the whole

Stated with the slice that first makes sense of them, extended with every slice, proven when the last slice they need is done.

1. `plan` and `intake` always answer.
2. `plan` accepts exactly the programs that `CORE.md` 6 accepts and whose bound is within the step limit, and reports, for every site, the first kind of premise that fails (`CORE.md` 6.6). `intake` accepts exactly the well-formed requests within the limits.
3. `eval` always answers, for a plan and an accepted request: it fails nowhere, and its fuel never runs out.
4. The value of a term has the type the checker gave it.
5. Every veto has a source that `CORE.md` 3.2 names.
6. Without open keys, more data never changes the outcome. Without asked keys, more data never turns a veto into a value.
7. The explanation is exactly what evaluation demanded, with the same outcomes.
8. Units and owners never mix.
9. Exact arithmetic is exact. An approximate function gives the exact value when it is rational, otherwise the nearest multiple of `10^-28`, or vetoes when its fixed precision does not decide it.

Determinism: two answers for one request agree on every place they share, however they number their frames.

## Steps

| # | Step | State |
|---|---|---|
| 1 | Decide where the code lives, delete the old basis | Done |
| 2 | Settle the text of `CORE.md`: the list below, then the rules of slice 1 | Done |
| 3 | Skeleton of slice 1, and its first translation | Done |
| 4 | Laws of slice 1 (`core/lean/Specification/Core.lean`) | Done |
| 5 | Implement and prove slice 1 | Done |
| 6 | Slices 2 to 8, each as steps 2 to 5 | Done |
| 7 | The theorems over the whole | Done (`core/VERIFIED.md` names them) |
| 8 | Audit of the statements against `CORE.md`, and its fixes | Done |

The front end (parser, elaborator, reading of requests and presentation of responses) and the deletion of `engine/` come after this plan, in a plan of their own.

## Changes to `CORE.md`, agreed

- Evaluation is one function that runs on the plan's bound; the fuel of 7.1 and theorem 2 go. An impossible state is a failure of the function, not the result `stuck`.
- Places, steps, the bound and the limits. Limits are passed to planning: rows per list, total rows, list depth, value size, steps. A plan holds for its limits.
- The explanation lists each place once.
- `++` no longer vetoes on length: a list that can become too long is a planning error.
- The limit of 32,768 bits covers every number: a result vetoes, a literal is a planning error, a request number is a request error.
- Offsets are whole minutes, less than 24 hours either way.
- Approximate functions use at most 128 decimal places, and veto when that does not decide the result.
- Section 13 names what is in `core/src` and `core/lean`.
- Change points are removed, on the user's decision of 2026-11-25. The sweep stays.

## Decided

- The new code lives in `core/src`, which starts empty; the laws in `core/lean`. The old `core/src`, `compare/`, and the hand-written evaluator with its statements in `core/lean` are deleted. `core/lean` is removed: what was left of it is restated on the generated types. There are no size limits.
- `SUGAR.md`, its open findings and the row lowering wait for the front end. So does algebraic simplification: front end, proven separately, on data and across rules, with every domain check, veto and data dependency kept.
- Precision: exact rationals with the limit of 32,768 bits; 28 decimal places for approximate functions. `text_length` counts Unicode code points.
- Versions and types: `../lemma-wt/version-design.md`.
- Step limit: a limit of the host, passed to planning. Measured on a release build: about 2 million steps a second and about 600 bytes a step, linear in the steps (chains of primitives, and nested list operators to 12 million steps). 1,000,000 steps is then about half a second and 600 MB, and is the number recommended; the greatest is 1,073,741,823.

## Risks

Slice 1 is there to meet them while little depends on it:

- whether Aeneas translates `todo!()`, and recursive terms, in a form that laws can be stated over;
- whether laws about a loop with its own stack stay readable;
- how long proofs of laws get.

Slice 4 has one of its own: a bound that is safe without rejecting ordinary specs, since the worst case of nested lists grows fast. Slice 7 has one too: the proof must show which values are rational.

Trusted without proof: Charon, Aeneas, the Rust compiler and Lean's kernel. Running out of memory is outside every theorem. Precommit stays red while a `todo!()` is left.

## Design notes

How `core` represents the IR, beyond what `CORE.md` says. Kept current while the slices are built.

- **Checked format.** The front end writes every annotation; planning only checks. A term has one type: `veto`, `choose`, a projection and a list literal carry theirs. Where a rule needs a type `T`, a term of a type `T' ≼ T` serves, at the places the rules name; nothing is joined.
- **Types are flat.** A type is a greatest list length, or none, and a base (boolean, a scalar, a measure, a range, an instance of a sorted set of definitions, a row of the own definition), so nothing recurses over types. An element of a list is not a list.
- **Scopes.** Every term has a scope: the root binding terms, a definition, the provider terms of a definition, the predicates of a parameter, the body of a list operator. The parts of a term have its scope, except the body of a list operator.
- **The ranking is evidence.** It is not in the program: `plan` takes it. It has a rank and a layer for every term and every variable, and a rank for every implicit and every dynamic unit. A part is below its term by rank, then layer; what is read in another instance has a lower rank, but for recursion over rows (a row is a later instance) and the pass-through of an implicit (the instance is less deep among providers; a frame carries its depth). So the key (rank, depth, instance, layer) descends along the stack, and no place is begun twice.
- **Definitions are ordered.** An application is of a definition listed before the one it is in; that is the height.
- **One root.** A program names its root definition, so a plan is for one.
- **Fields.** The fields of a definition are its parameters, then its results. A parameter has a term of its own, `Parameter(x)`, in its definition's scope: its place is the parameter's place. `Read(l)` in any scope reads the place of field `l` in the instance's frame; a projection reads its operand and then that.
- **Frames.** The answer lists the frames. A frame has a scope, its instance's frame, its implicit bindings (one per implicit: root, or a place), how it was made, its element bindings, and its depth. The table has where the places of a frame start among the slots. Frame 0 is that of the root binding terms, frames 1 and 2 are those of the root instance (its providers', its own).
- **Request values are places.** A parameter has a place for its request value, which only the parameter reads. It reads its owner once, and each dynamic scale that the value names once.
- **Measures.** Values are base magnitudes with an owner, a frame. Paths in types are roots and labels; the terms that spell them are annotations.
- **Literal arguments** are terms of the applied definition.
- **Applications are named once.** A definition lists its application terms, and the name of an application is its index there. So a request is a tree: a node per instance, with the values of its parameters and a child per application.
- **Keys are places** of parameters.
- **Bound.** Frames of a scope are counted from the last definition to the first: the root has one instance, an application makes one per frame of its scope. Passes then lower the frames of list operators to the elements that their lists have over all frames together, so a list in a row is counted by the rows of the request. The bound is the sum over scopes of frames times terms.
- **Indices.** An index holds its entries in the order of the list, which is all the rules speak of, and their positions in the order of their keys, for the search by halves. The front end makes it a result, so that all lookups share it.
- **Rules are resumable steps.** A rule reads places one after another; at the first without an entry it returns the place and its state. `IsAnswer` (in `Specification/Core.lean`) is the certificate all theorems over the whole are proven from.
