module
public import Proofs.Steps.ListsCells
public import Proofs.CommonRust

/-! Reading the memo (`get`), and the places of a rule (`places_of`, `element_places`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir


theorem get_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (memo : eval.outcome.Memo) (es : List Entry) (hmemo : MemoReads nodes heap memo es)
    (hwf : WfHeap nodes heap) (hprog : WfExprs nodes) (p : eval.outcome.Place) (π : Place)
    (hp : PlaceRep nodes heap p π) :
    eval.reads.get memo p ⦃ r => match r, Memo.ofEntries es π with
      | none, none => True
      | some o, some o' => OutcomeRep nodes heap o o'
      | _, _ => False ⦄ := by
  refine spec_mono (memo_get_spec hwf hprog hmemo.1 hmemo.2 hp) ?_
  intro r hr
  cases r <;> cases h : Memo.ofEntries es π <;> simp_all [OptOutcomeRep]

theorem places_of_loop_spec (frame : Usize) (exprs : Slice Usize)
    (initial : List eval.outcome.Place) (fits : initial.length + exprs.val.length ≤ Usize.max)
    (places : alloc.vec.Vec eval.outcome.Place) (i : Usize) (hi : i.val ≤ exprs.val.length)
    (h : places.val = initial ++ (exprs.val.take i.val).map fun e => ⟨frame, e⟩) :
    eval.reads.fill_places_loop frame exprs places i ⦃ r =>
      r.val = initial ++ exprs.val.map fun e => ⟨frame, e⟩ ⦄ := by
  unfold eval.reads.fill_places_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.outcome.Place × Usize) => exprs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ exprs.val.length ∧
      q.1.val = initial ++ (exprs.val.take q.2.val).map fun e => ⟨frame, e⟩)
  · rintro ⟨c, j⟩ ⟨hj, hc⟩
    simp only at hj hc ⊢
    unfold eval.reads.fill_places_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : j.val < exprs.val.length := by
        have := Slice.len_val exprs
        scalar_tac
      step as ⟨x, hx⟩
      have hl : c.val.length < Usize.max := by
        have hp := exprs.property
        rw [hc]; simp only [List.length_append, List.length_map, List.length_take]; omega
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hc', hc, hj', List.take_add_one, List.getElem?_eq_getElem hlt']
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, hx,List.append_assoc]
    · simp only [spec_ok]
      have : j.val = exprs.val.length := by
        have := Slice.len_val exprs
        scalar_tac
      rw [hc, this]; simp
  · exact ⟨hi, h⟩

theorem places_of_spec (frame : Usize) (exprs : Slice Usize) :
    eval.reads.places_of frame exprs ⦃ r => r.val = exprs.val.map fun e => ⟨frame, e⟩ ⦄ := by
  unfold eval.reads.places_of
  simpa using places_of_loop_spec frame exprs [] (by simp)
    (alloc.vec.Vec.new _) 0#usize (by simp) (by simp)

theorem places_rep_aux {nodes : List ir.program.Node} {heap : eval.heap.Heap} (frame : Usize)
    (Φ : Frame) (hΦ : FrameRep nodes heap frame.val Φ) (L : List Usize) :
    ∀ (xs : List Expr), List.Forall₂ (ExprRep nodes) (L.map (·.val)) xs →
      List.Forall₂ (PlaceRep nodes heap) (L.map fun e => (⟨frame, e⟩ : eval.outcome.Place))
        (xs.map fun e => ⟨Φ, e⟩) := by
  induction L with
  | nil => intro xs hx; cases hx; exact .nil
  | cons a l ih =>
    intro xs hx
    cases hx with
    | cons ha hl => exact .cons ⟨hΦ, ha⟩ (ih _ hl)

theorem places_of_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap} (frame : Usize)
    (Φ : Frame) (exprs : Slice Usize) (xs : List Expr)
    (hΦ : FrameRep nodes heap frame.val Φ)
    (hx : List.Forall₂ (ExprRep nodes) (exprs.val.map (·.val)) xs) :
    eval.reads.places_of frame exprs ⦃ r =>
      List.Forall₂ (PlaceRep nodes heap) r.val (xs.map fun e => ⟨Φ, e⟩) ⦄ := by
  apply spec_mono (places_of_spec frame exprs)
  intro r hr
  rw [hr]
  exact places_rep_aux frame Φ hΦ exprs.val xs hx

end Lemma.Link.Lists
