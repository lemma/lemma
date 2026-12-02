module
public import Proofs.Steps.PureGets
public import Proofs.Steps.PureHas
public import Proofs.Steps.PureOutcomes
public import Proofs.Steps.PureReads

/-! Package F1: small facts about the functions that the rules call (`places_of`, the node of a
place, the values of a vector), as package S1 has them, kept here so that the rules of package F1 do
not depend on the files of the other rules. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem f1_node_index (ctx : eval.context.Ctx) (place : eval.outcome.Place) (n : ir.program.Node)
    (h : ctx.program.exprs.nodes.val[place.expr.val]? = some n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Node)
      ctx.program.exprs.nodes place.expr = ok n := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h]

theorem f1_vals_of {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {vs : alloc.vec.Vec Usize} {ys : List Value}
    (h : List.Forall₂ (ValueRep nodes cells) (ids vs) ys) :
    ValuesRep nodes cells (alloc.vec.Vec.deref vs) ys := by
  simpa [ValuesRep, s1_deref_val, ids] using h

theorem f1_places_of_loop (frame : Usize) (exprs : Slice Usize)
    (acc : alloc.vec.Vec eval.outcome.Place) (i : Usize) (hi : i.val ≤ exprs.val.length)
    (hk : acc.val.length ≤ i.val) :
    eval.reads.places_of_loop frame exprs acc i
      ⦃ r => r.val = acc.val ++ (exprs.val.drop i.val).map
        (fun e => ({ frame := frame, expr := e } : eval.outcome.Place)) ⦄ := by
  unfold eval.reads.places_of_loop
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec eval.outcome.Place × Usize) =>
      exprs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ exprs.val.length ∧ q.1.val.length ≤ q.2.val ∧
      q.1.val ++ (exprs.val.drop q.2.val).map
        (fun e => ({ frame := frame, expr := e } : eval.outcome.Place)) =
        acc.val ++ (exprs.val.drop i.val).map
        (fun e => ({ frame := frame, expr := e } : eval.outcome.Place)))
  · rintro ⟨kp, j⟩ ⟨hj, hl, hq⟩
    simp only at hj hl hq ⊢
    unfold eval.reads.places_of_loop.body
    by_cases hlt : j < Slice.len exprs
    · have hlt' : j.val < exprs.val.length := by have := Slice.len_val exprs; scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨x, hx⟩
      have hlen : kp.val.length < Usize.max := by
        have : exprs.val.length ≤ Usize.max := exprs.property
        omega
      step as ⟨kp', hkp'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, by rw [hkp']; simp; omega, ?_, by scalar_tac⟩
      rw [hj', hkp', ← hq, List.drop_eq_getElem_cons hlt', hx]
      simp only [List.map_cons, List.append_assoc, List.singleton_append]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = exprs.val.length := by have := Slice.len_val exprs; scalar_tac
      rw [← hq, this]; simp
  · exact ⟨hi, hk, rfl⟩

theorem f1_places_of (frame : Usize) (exprs : Slice Usize) :
    eval.reads.places_of frame exprs ⦃ r => r.val = exprs.val.map
      (fun e => ({ frame := frame, expr := e } : eval.outcome.Place)) ⦄ := by
  unfold eval.reads.places_of
  have := f1_places_of_loop frame exprs (alloc.vec.Vec.new eval.outcome.Place) 0#usize (by simp)
    (by simp [alloc.vec.Vec.new])
  refine spec_mono this (fun r hr => ?_)
  simpa [alloc.vec.Vec.new] using hr

theorem f1_places_rep {nodes : List ir.program.Node} {cells : List eval.heap.Cell} {frame : Usize}
    {Φ : Frame} (hfr : FrameRep nodes cells frame.val Φ) {l : List Usize} {es : List Expr}
    (h : List.Forall₂ (fun (x : Usize) (e : Expr) => ExprRep nodes x.val e) l es) :
    List.Forall₂ (PlaceRep nodes cells)
      (l.map fun e => ({ frame := frame, expr := e } : eval.outcome.Place))
      (es.map fun e => (⟨Φ, e⟩ : Place)) := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons ⟨hfr, hx⟩ ih

end Lemma.Link
