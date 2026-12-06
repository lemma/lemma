module
public import Proofs.Steps.GivenReadsLeaf
public import Proofs.Steps.GivenReadsSeq
public import Proofs.Steps.GivenReadsDim

/-! Package F2-C3: `reads_elem`, the reading of a supplied value of an element type, a range
included (a range reads both ends in turn). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

theorem gvr_range_end {r : ir.syntax.RangeOf} {rr : RangeOf} (h : RangeOfRep r rr) :
    ∃ en, eval.given.range_end_elem r = ok en ∧ ElemRep en rr.elem ∧ ∀ r', rr.elem ≠ .range r' := by
  cases r with
  | Number =>
    cases rr with
    | number => exact ⟨.Number, rfl, trivial, fun r' => by simp [RangeOf.elem]⟩
    | measure m => simp [RangeOfRep] at h
  | Measure m =>
    cases rr with
    | number => simp [RangeOfRep] at h
    | measure m' =>
      unfold eval.given.range_end_elem
      dsimp only
      rw [HeapSpec.copy_meas_ok]
      simp only [bind_ok]
      exact ⟨.Measure m, rfl, h, fun r' => by simp [RangeOf.elem]⟩

theorem gvr_elem_leaf {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {s : eval.given.Sup} {e : ir.syntax.Elem} {id : Usize} (h : ∀ r, e ≠ .Range r) :
    eval.given.reads_elem ctx heap memo s e id = eval.given.reads_leaf ctx heap memo s e id := by
  cases e with
  | Range r => exact absurd rfl (h r)
  | _ => rfl

end Lemma.Link
