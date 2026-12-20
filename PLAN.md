# Plan: `answering` on every machine, and when a call completes

This is the current plan. The user decided on 2026-12-20 that two theorems come first, in this order.
The finished plans are in `archive/`.

**Rules:**

- Specification first, then the Rust, then the proofs. A missing proof is `sorry`, and the axiom check
  stays red on it.
- No theorem, guarantee or test gets weaker, and the language does not change. If a theorem seems to
  need that, stop and ask.
- Proofs only. A test case does not stand in for a proof, in Lean or elsewhere.
- [`VERIFIED.md`](engine/verification/VERIFIED.md) says what is proven, at every commit.
- Every commit needs the permission of the user. No push.

Not part of this plan: the missing directions of `must` and `query`.

For the later dependency plan, include both regressions in `engine/tests/missing_data_exact.rs`
with no inputs. Every strict operand variant of `an_open_branch_that_is_a_veto_anyway_rules_out_its_data`
and the indirect reference in `a_branch_below_that_is_a_veto_anyway_rules_out_its_data` expect only
`["b"]`. Core replay also reports `x` or `y`, respectively. Treat unavoidable final violations separately
from repeated conditions. Check whether present sources can coexist with final causes under extensions,
reconcile the result with `Covering` and the other proofs, and report any semantic conflict. Preserve
the assertions and include both cases in verification.

## Theorem 1: `answering` on 32 bits

The goal is to prove `answering` without `Platform64`. On every machine each call returns the
specified answer or stops because the machine has no room. Every return guaranteed on 64 bits
remains guaranteed.

1. **Specification.**
   - `Works.plan`: the work of planning, linear in the sizes of the program and its evidence.
   - `plan` and the list check ask for the room of that work, where their contract was `free`.
   - The work of `intake` and of the answers is at least the work of planning.
   - A theorem that on 64 bits every program of the data format has this room, so that nothing that
     was promised there is lost (`plan_returns64`).
2. **Rust.** `plan`, the list check and `Prepared::new` first count the room of the program
   (`plan/room.rs`) and stop without it.
3. **Proofs.** What followed from "64 bits" follows from the room.

Done when: `Platform64` is in no premise of `answering` or of the theorems about the runtime, no
`sorry` is left and the axiom check passes.

## Theorem 2: completion

### Memory

Now: `rustMachine` grants every allocation. The runtime can report refusal for the counting
buffers of planning, list validation and preparation, the definition headers, roots, traversal stacks and occurrence outputs
in the report pass, application storage, argument labels, member flags, graph rows and edges,
the sealing workspace, report locations, the declaration index,
and the work stack of `try_eval_with_roots`.
Ordinary allocations elsewhere can still abort the process.

Becomes: `answering` for a machine that may refuse any allocation. A refusal is a clean stop. A run
stops for memory only when an allocation that it needed was refused, and returns when all are granted.

### Size

Now: up to what size `query` and `must` return is worked out from the formulas outside Lean.

Becomes: an explicit upper bound on the work of `eval`, `query` and `must` in the size of the program
and of the request, proven in Lean. First the formula of `query` for a lookup is made tight: it counts
every row of a table as an outcome of every place when a key is missing. A bound that is proven but
loose is not finished.

## Progress

Theorem 1 is proved. `answering` and the runtime theorems have no `Platform64` premise.
The planner counts program items and expanded annotation trees. Successful admission establishes
the room needed for preparation. `plan_returns64`, `preparation_room64` and `intake_empty64`
preserve the return guarantees on 64 bits.

Theorem 2 is open. The checked reserve, append, request supply and stack operations now have
proofs for arbitrary host decisions. `checkedRoots_growth` uses the answer work to bound both
the number of stack entries and their byte layout. These proofs cover the checked buffers only.
The planner's first count bounds the required byte layouts of the annotation sizes and every
prefix of the member index, including insertions that find a duplicate label (`IndexPrefix.layouts`).

The runtime uses checked reservations for the three counting buffers before each of the
planning, list validation and preparation calls. After its room check, planning reserves one
vector header per definition. `try_room_spec` and `shared_loop_for` bound the writes to these
buffers. `preparation_grants` relates the three calls to one allocation history.
The compiler also uses checked preparation when it validates range constants.

The checked planner reuses the counted member index for each definition. It reads the stored
occurrences to find applications. `indexed_walk` proves that the choice of index preserves the
walk. `counted_roots` proves the exact number of member and unit-row roots. `collect_checked`
follows the allocation history through the definitions in order, including empty definitions
and a refusal at any definition. `checked_calls` preserves the verdict and ordered diagnostics.

The planner appends directly to one output per definition. Each root uses its own stack.
`checked_children`, `checked_visits` and `checked_roots` follow its writes through a
suspension of the allocation sequence at any required growth. A pop leaves the slot available
to the next child. Positional operand access removes the need to allocate temporary vectors for
parts and children. `children_view` proves agreement with the language even before validation,
including unequal operand and annotation lengths.

`application_storage` proves that every intermediate application write fits the exact count.
A program with no applications requests no application storage.

`checked_facts` covers the label and member table headers, their individual rows, and the graph
used for sealing. `checked_successors` follows each edge insertion at its actual row capacity.

Sealing and cycle detection share a queue and marks array. `ac_reached_history` bounds
every queue prefix. `spot_capacity_spec` and `spot_prefix` cover report locations, including
the scan for repeated sizes. `declaration_storage` bounds member entries and hash slots,
including duplicate labels. The annotation and member tables use the same checked reservation.

Scope, typing, ranking and report checks read operands in place. `operand_view` and
`operand_at` give the operand count and indexed child. Type inference keeps only the
count in each frame. `Growth.append_checked` distinguishes a vector layout overflow from a
host refusal even when the new index itself fits.

Preparation interns each unit size as it visits the row, in definition and table order.
`intern_rows_spec`, `intern_tables_spec` and `intern_sizes_spec` preserve the expression
table prefix and uniqueness across repeated measure and unit pairs. No temporary list of
pairs is needed. The expression vector and its hash slots can still grow without consulting
the host.

The remaining allocation work includes report helpers and payloads, list validation,
preparation and execution. Every required growth must preserve the caller's history, and refusal must stop before any use of the new slot.
Keep the existing index proofs and the all-granted result. The separate size proof starts
with the missing-key lookup bound.
