module
public import Proofs.Steps.PureGets
public import Proofs.Steps.PureHas
public import Proofs.Steps.PureOutcomes
public import Proofs.Steps.PureReads
public import Proofs.ReadsSupExists

/-! Small facts about the functions that the rules call (`places_of`, the node of a
place, the values of a vector). These facts let the rules share helpers without depending on
one another. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem f1_node_index (ctx : eval.context.Ctx) (place : eval.outcome.Place) (n : ir.program.Node)
    (h : ctx.program.exprs.nodes.val[place.expr.val]? = some n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Node)
      ctx.program.exprs.nodes place.expr = ok n := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h]

theorem f1_vals_of {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {vs : alloc.vec.Vec Usize} {ys : List Value}
    (h : List.Forall₂ (ValueRep nodes heap) (ids vs) ys) :
    ValuesRep nodes heap (alloc.vec.Vec.deref vs) ys := by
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

theorem f1_places_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap} {frame : Usize}
    {Φ : Frame} (hfr : FrameRep nodes heap frame.val Φ) {l : List Usize} {es : List Expr}
    (h : List.Forall₂ (fun (x : Usize) (e : Expr) => ExprRep nodes x.val e) l es) :
    List.Forall₂ (PlaceRep nodes heap)
      (l.map fun e => ({ frame := frame, expr := e } : eval.outcome.Place))
      (es.map fun e => (⟨Φ, e⟩ : Place)) := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons ⟨hfr, hx⟩ ih

end Lemma.Link

namespace Lemma.Link.F1

open Lemma.Ir

/-- For either kind of amount, discard the path operands and use the exact
values returned by the size lookups in their original order. -/
theorem ScaleInputs.of_reads {M : Memo} {names : List (Nat × Nat)}
    {os sizes : List Outcome} {xs : List Value} {count : Nat}
    (small : count ≤ Usize.max / 8) (len : os.length = count)
    (reads : Gets M (sizePlaces names os) sizes)
    (values : (os ++ sizes).mapM Outcome.value? = some xs)
    (valid : ∀ Φ m u v, M ⟨Φ, .sizeOf m u⟩ = some (.val v) → ∃ x, scaleFactor v = some x) :
    ScaleInputs (xs.drop count) count := by
  intro length active
  refine ⟨length.trans_le small,?_⟩
  rw [List.mapM_append] at values
  cases a : os.mapM Outcome.value? with
  | none => simp [a] at values
  | some left =>
    cases b : sizes.mapM Outcome.value? with
    | none => simp [a,b] at values
    | some right =>
      simp [a,b] at values
      subst xs
      rw [List.drop_left' ((mapM_value a).1.trans len)]
      have good : ∀ v ∈ right, ∃ x, scaleFactor v = some x := by
        intro v hv
        obtain ⟨p,hp,get⟩ := reads.mem_out _ ((mapM_value b).2 v hv)
        obtain ⟨⟨⟨m,u⟩,o⟩,_,eq⟩ := List.mem_filterMap.mp hp
        cases o with
        | violation => contradiction
        | val x =>
          cases x <;> try contradiction
          cases eq
          exact valid _ _ _ _ get
      clear length active b
      induction right with
      | nil => exact ⟨[],.nil⟩
      | cons v vs ih =>
        obtain ⟨x,hx⟩ := good v (by simp)
        obtain ⟨ys,hy⟩ := ih (fun w hw => good w (by simp [hw]))
        exact ⟨x :: ys,.cons hx hy⟩

end Lemma.Link.F1
