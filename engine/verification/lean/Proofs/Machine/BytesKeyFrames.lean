module
public import Proofs.Machine.BytesStoreRun

/-! Key positions name members. Both the world and the abstract list scan
retain the actual frame calls even when the subsequent lookup suspends. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Machine.GlobalBytes

def KeyPlaceWrite (ctx : eval.context.Ctx) (h : eval.heap.Heap) (i k : Usize)
    (p : eval.outcome.Place) (hv : eval.heap.Heap) :=
  eval.keyed.key_place ctx h i k = ok (p,hv) ∧
  ∃ l e, eval.cells.member_place h i l e = ok (p,hv) ∧ MemberPlaceWrite h i l e p hv

theorem keyPlaceWrite {ctx h i k p hv} (call : eval.keyed.key_place ctx h i k = ok (p,hv))
    (cap : hv.cells.val.length ≤ 2^55) : KeyPlaceWrite ctx h i k p hv := by
  refine ⟨call,?_⟩
  unfold eval.keyed.key_place at call
  obtain ⟨d,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨(⟨⟩|⟨defn⟩),-,call⟩ := (bind_eq_ok ..).mp call
  · simp at call
  obtain ⟨l,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨(⟨⟩|⟨e⟩),-,call⟩ := (bind_eq_ok ..).mp call
  · simp at call
  exact ⟨l,e,call,memberPlaceWrite call cap⟩

inductive KeyFrames (ctx : eval.context.Ctx) (base : eval.heap.Heap) (i : Usize) :
    Nat → eval.heap.Heap → Prop where
  | start : KeyFrames ctx base i 0 base
  | next {h hv p} {k : Usize} : KeyFrames ctx base i k.val h → KeyPlaceWrite ctx h i k p hv →
      KeyFrames ctx base i (k.val + 1) hv

end Lemma.Machine.GlobalBytes
