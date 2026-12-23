module
public import Proofs.Query.RustRecord
public import Proofs.QueryRecord

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryTable

open Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.Record

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-- Both list operators and world rules borrow the same ordered list IDs. -/
theorem lists_of_spec {r : eval.query.table.Rep} {A : ARep} (h : RepRep nodes heap r A) :
    eval.query.table.Rep.lists r ⦃ v =>
      List.Forall₂ (fun (i : Usize) x => ValueRep nodes heap i.val x) v.val (listsOf A) ⦄ := by
  unfold eval.query.table.Rep.lists
  cases r with
  | Top p =>
    cases A with
    | top q => simp [listsOf,Std.Array.empty]
    | single _ => exact h.elim
    | plain _ _ => exact h.elim
  | Single v =>
    cases A with
    | top q => exact h.elim
    | single _ => simp [listsOf,Std.Array.empty]
    | plain _ _ => exact h.elim
  | Plain f p =>
    cases A with
    | top q => exact h.elim
    | single _ => exact h.elim
    | plain g q =>
      obtain ⟨-, ⟨ls, ⟨hls, -⟩, hl⟩, -⟩ := h
      subst hls
      rw [spec_ok,deref_val]
      exact List.forall₂_map_left_iff.mp hl

end Lemma.Link.QueryTable
