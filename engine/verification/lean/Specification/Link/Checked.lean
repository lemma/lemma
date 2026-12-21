module
public import Specification.Link.Functions
public import Specification.Ir.Preparation

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link

/-- Interpret a checked Rust result. An allocation refusal identifies the
first denied request in the buffer history. A refusal with no such request,
a panic, or a layout failure without a matching layout event is a broken run.
The index check for the work follows the allocations made by the call. -/
def runChecked {α M : Type} (m : Machine) (history : List Event) (work : Nat)
    (call : Result (core.result.Result α eval.storage.Stop × M)) : Run α :=
  match okOpt call with
  | some (.Ok value, _) => .returned value
  | some (.Err .Index, _) => .stopped (.index (64 * work))
  | some (.Err .Layout, _) =>
    match checkFrom m [] history with
    | some (.layout bytes) => .stopped (.layout bytes)
    | _ => .broken
  | some (.Err .Refused, _) =>
    match checkFrom m [] history with
    | some (.refused bytes) => .stopped (.refused bytes)
    | _ => .broken
  | _ => .broken

end Lemma.Link
