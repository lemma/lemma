module
public import Proofs.Plan.RankingDispatch

/-! `ranked` of `engine/src/core/plan/ranking.rs`: the queue of items. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem rk_copy_item (item : plan.ranking.Item) : plan.ranking.copy_item item = ok item := by
  unfold plan.ranking.copy_item
  rw [rkB_copy_scope TypesCloneTy_proof item.scope]
  simp only [bind_ok]
  have hc := rk_copy_ops (alloc.vec.Vec.deref item.ops)
  obtain ⟨v, hv0, hv⟩ := Lemma.Proofs.spec_imp_exists hc
  rw [hv0]
  simp only [bind_ok]
  have hv' : v = item.ops := alloc.vec.Vec.ext _ _ (by simpa [Lemma.Proofs.deref_val] using hv)
  subst hv'
  rfl

/-- The weight of the items of the queue that are left. -/
def rkMsr (st : List plan.ranking.Item) (next : Nat) : Nat :=
  ((st.drop next).map (fun r => wt r.expr.val)).sum

theorem rk_items_size_len {P : Program} {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {l : List plan.ranking.Item} {L : List RkI} (h : List.Forall₂ (RkItemRep P rp ra) l L) :
    L.length ≤ (L.map (·.t.size)).sum := by
  induction h with
  | nil => simp
  | @cons a b l' L' hc _ ih => have := Lemma.Ir.Typing.Ann.size_pos b.t; simp; omega

theorem rk_two_nameLimit_lt {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A) : 2 * nameLimit < Usize.max := by
  have hp : Lemma.Ir.Platform64 := hin.2.2.2.2.1.1
  rw [Lemma.Link.Meas.dim_usize_max hp]
  unfold nameLimit
  omega

theorem rk_ranked_loop (hL : Decide.leastType) (hTy : Decide.typedAs) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A) (Γ0 : Scope) (e0 : Expr) (x0 : Ann)
    (N : Nat) (hN : N < nameLimit) (stack0 : alloc.vec.Vec plan.ranking.Item) (next0 : Usize)
    (L0 : List RkI) (hnext0 : next0.val ≤ stack0.val.length)
    (hL0 : List.Forall₂ (RkItemRep P rp ra) (stack0.val.drop next0.val) L0)
    (hres0 : Ranked P A Γ0 [] e0 x0 ↔ ∀ p ∈ L0, Ranked P A p.Γ p.ops p.e p.a)
    (hcnt0 : next0.val + (L0.map (·.t.size)).sum ≤ N)
    (hb0 : ∀ p ∈ L0, p.Γ.binders.length + p.t.size ≤ N ∧ p.ops.length + p.t.size ≤ N) :
    plan.ranking.ranked_loop rp ra stack0 next0 ⦃ r => r = true ↔ Ranked P A Γ0 [] e0 x0 ⦄ := by
  have h2 := rk_two_nameLimit_lt hin
  unfold plan.ranking.ranked_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.ranking.Item × Usize) => rkMsr q.1.val q.2.val)
    (inv := fun q => ∃ L : List RkI, q.2.val ≤ q.1.val.length ∧
      List.Forall₂ (RkItemRep P rp ra) (q.1.val.drop q.2.val) L ∧
      (Ranked P A Γ0 [] e0 x0 ↔ ∀ p ∈ L, Ranked P A p.Γ p.ops p.e p.a) ∧
      q.2.val + (L.map (·.t.size)).sum ≤ N ∧
      ∀ p ∈ L, p.Γ.binders.length + p.t.size ≤ N ∧ p.ops.length + p.t.size ≤ N)
  · rintro ⟨stack, next⟩ ⟨L, hnext, hL, hres, hcnt, hb⟩
    simp only at hnext hL hres hcnt hb ⊢
    unfold plan.ranking.ranked_loop.body
    by_cases hlt : next.val < stack.val.length
    · have hlt' : next < alloc.vec.Vec.len stack := (vec_len_lt stack next).mpr hlt
      simp only [hlt', ↓reduceIte]
      rw [List.drop_eq_getElem_cons hlt] at hL
      have hLlen := hL.length_eq
      cases hL with
      | cons hhead htail =>
        rename_i p L'
        have hx : stack.val[next.val]? = some stack.val[next.val] := List.getElem?_eq_getElem hlt
        rw [alloc.vec.Vec.index_slice_index, vec_idx next hx]
        simp only [bind_ok]
        rw [rk_copy_item]
        simp only [bind_ok]
        have hnx : next.val + 1 ≤ Usize.max := by have := stack.property; omega
        step as ⟨next1, hnext1⟩
        have hhb := hb p List.mem_cons_self
        have hsum : (((p :: L').map (·.t.size)).sum) = p.t.size + (L'.map (·.t.size)).sum := by simp
        have hLl : L'.length ≤ (L'.map (·.t.size)).sum := rk_items_size_len htail
        simp only [List.length_cons, List.length_drop] at hLlen
        have hS : stack.val.length + p.t.size ≤ Usize.max := by
          simp only [List.map_cons, List.sum_cons] at hcnt
          omega
        have hck := rk_check hL hTy hin hAll hhead stack hS (by omega) (by omega)
        step with hck as ⟨b, stack1, hstep⟩
        obtain ⟨hf, ht⟩ := hstep
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
          refine ⟨fun h => absurd h (by simp), fun hr => ?_⟩
          exact hf rfl ((hres.mp hr) p List.mem_cons_self)
        | true =>
          simp only [↓reduceIte, spec_ok]
          obtain ⟨pushed, newL, hs2, hrel, hsum2, hbnd, hw, hiff⟩ := ht rfl
          refine ⟨⟨L' ++ newL, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
          · rw [hs2]; simp only [List.length_append]; omega
          · rw [hs2, hnext1, List.drop_append_of_le_length (by omega)]
            exact List.rel_append htail hrel
          · rw [hres, List.forall_mem_cons, List.forall_mem_append]
            constructor
            · rintro ⟨h1, h2'⟩
              exact ⟨h2', hiff.mp h1⟩
            · rintro ⟨h2', h3⟩
              exact ⟨hiff.mpr h3, h2'⟩
          · rw [hnext1]
            simp only [List.map_cons, List.sum_cons] at hcnt
            simp only [List.map_append, List.sum_append]
            omega
          · intro q hq
            rcases List.mem_append.mp hq with hq | hq
            · exact hb q (List.mem_cons_of_mem _ hq)
            · have := hbnd q hq
              omega
          · unfold rkMsr
            rw [hs2, hnext1, List.drop_append_of_le_length (by omega), List.drop_eq_getElem_cons hlt]
            simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
            omega
    · have hlt' : ¬ next < alloc.vec.Vec.len stack := fun h => hlt ((vec_len_lt stack next).mp h)
      simp only [hlt', ↓reduceIte, spec_ok]
      have hd : stack.val.drop next.val = [] := List.drop_of_length_le (by omega)
      rw [hd] at hL
      cases hL
      simpa using hres.symm
  · exact ⟨L0, hnext0, hL0, hres0, hcnt0, hb0⟩

/-- `Decide.ranked`, given the decisions of the typer. -/
theorem Decide.ranked_proof_of (hL : Decide.leastType) (hTy : Decide.typedAs) : Decide.ranked := by
  intro rp ra P A d expr a dl e x hin hAll hd hE hX ⟨t, hf, hsz⟩
  have h : plan.ranking.ranked rp ra d expr a ⦃ r => r = true ↔ Ranked P A ⟨dl, []⟩ [] e x ⦄ := by
    unfold plan.ranking.ranked
    have hnew : (alloc.vec.Vec.new plan.ranking.Item).val.length < Usize.max := by
      simp [alloc.vec.Vec.new]; scalar_tac
    step as ⟨stack, hs⟩
    have hloop := rk_ranked_loop hL hTy hin hAll ⟨dl, []⟩ e x t.size hsz stack 0#usize
      [⟨e, ⟨dl, []⟩, [], x, t⟩] (by simp [hs]) ?_ ?_ ?_ ?_
    · exact hloop
    · rw [hs]
      refine .cons ⟨hE, ⟨hd, .nil⟩, ?_, hX, ?_, hf, hsz⟩ .nil
      · simp [alloc.vec.Vec.new]
      · intro T hT; simp at hT
    · simp
    · simp
    · simp
  obtain ⟨b, hb, hiff⟩ := Lemma.Proofs.spec_imp_exists h
  exact ⟨b, hb, hiff⟩

end Lemma.Link
