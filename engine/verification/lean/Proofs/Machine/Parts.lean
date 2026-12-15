module
public import Proofs.Machine.Found
public import Proofs.Machine.Roots
public import Proofs.Steps.HeapReads

/-! Package M (the machine): what a value of the heap is made of, for the sweep
(`engine/src/core/eval/machine.rs`, `absorb`), and `element`, the kind of a thunk. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- The place of an element of a list that is an expression in a frame. -/
def pendingOf (heap : eval.heap.Heap) (t : Usize) : Option eval.outcome.Place :=
  match heap.cells.val[t.val]? with
  | some (.Pending e f) => some ⟨f, e⟩
  | _ => none

/-- The value of an element of a list that is ready. -/
def readyOf (heap : eval.heap.Heap) (t : Usize) : Option Usize :=
  match heap.cells.val[t.val]? with
  | some (.Ready v) => some v
  | _ => none

/-- The cell of an element of a list is a thunk. -/
def IsThunk (heap : eval.heap.Heap) (t : Usize) : Prop :=
  (∃ e f, heap.cells.val[t.val]? = some (.Pending e f)) ∨
    ∃ v, heap.cells.val[t.val]? = some (.Ready v)

/-- What a cell holds for the sweep: the places of its pending elements (for the value of a swept
place), its ready elements, and its instances. -/
def partsOf (heap : eval.heap.Heap) (of_place : Bool) : eval.heap.Cell →
    List eval.outcome.Place × List Usize × List Usize
  | .List s => ((if of_place then (spanOf heap.ids.val s).filterMap (pendingOf heap) else []),
      (spanOf heap.ids.val s).filterMap (readyOf heap), [])
  | .Inst j => ([], [], [j])
  | .Keyed r _ => ([], [], (spanOf heap.rows.val r).map (·.instance))
  | _ => ([], [], [])

theorem element_pending (heap : eval.heap.Heap) (t e f : Usize)
    (h : heap.cells.val[t.val]? = some (.Pending e f)) :
    eval.machine.element heap t = ok (.Pending e f) := by
  unfold eval.machine.element
  rw [given_index_cell heap t _ h]
  simp

theorem element_ready (heap : eval.heap.Heap) (t v : Usize)
    (h : heap.cells.val[t.val]? = some (.Ready v)) :
    eval.machine.element heap t = ok (.Ready v) := by
  unfold eval.machine.element
  rw [given_index_cell heap t _ h]
  simp

end Lemma.Machine
