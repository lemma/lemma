module
public import Proofs.Plan.RankingFinal
public import Proofs.Reports.ScopeOf
public import Proofs.Plan.ScopeBase

/-! `ranked_from` of `engine/src/core/plan/ranking_reasons.rs`: `ranked` of `ranking.rs` from any item, with
any scope and any operands around it (`Ranked P A Γ ops e a`), and the flag of the loop. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The loop of `ranked_from`, from a queue of items that stand for the items of the Lean list `L0`. -/
theorem rr_ranked_from_loop (hL : Decide.leastType) (hTy : Decide.typedAs)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A) (Γ0 : Scope) (ops0 : List (Nat × Nat))
    (e0 : Expr) (x0 : Ann) (N : Nat) (hN : N < nameLimit) (stack0 : alloc.vec.Vec plan.ranking.Item)
    (next0 : Usize) (L0 : List RkI) (hnext0 : next0.val ≤ stack0.val.length)
    (hL0 : List.Forall₂ (RkItemRep P rp ra) (stack0.val.drop next0.val) L0)
    (hres0 : Ranked P A Γ0 ops0 e0 x0 ↔ ∀ p ∈ L0, Ranked P A p.Γ p.ops p.e p.a)
    (hcnt0 : next0.val + (L0.map (·.t.size)).sum ≤ N)
    (hb0 : ∀ p ∈ L0, p.Γ.binders.length + p.t.size ≤ N ∧ p.ops.length + p.t.size ≤ N) :
    plan.ranking_reasons.ranked_from_loop rp ra stack0 next0 true ⦃ r =>
      r = true ↔ Ranked P A Γ0 ops0 e0 x0 ⦄ := by
  have h2 := rk_two_nameLimit_lt hin
  unfold plan.ranking_reasons.ranked_from_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.ranking.Item × Usize × Bool) =>
      if q.2.2 = true then rkMsr q.1.val q.2.1.val + 1 else 0)
    (inv := fun q => (q.2.2 = false ∧ ¬ Ranked P A Γ0 ops0 e0 x0) ∨
      (q.2.2 = true ∧ ∃ L : List RkI, q.2.1.val ≤ q.1.val.length ∧
      List.Forall₂ (RkItemRep P rp ra) (q.1.val.drop q.2.1.val) L ∧
      (Ranked P A Γ0 ops0 e0 x0 ↔ ∀ p ∈ L, Ranked P A p.Γ p.ops p.e p.a) ∧
      q.2.1.val + (L.map (·.t.size)).sum ≤ N ∧
      ∀ p ∈ L, p.Γ.binders.length + p.t.size ≤ N ∧ p.ops.length + p.t.size ≤ N))
  · rintro ⟨stack, next, ok1⟩ hinv
    simp only at hinv ⊢
    unfold plan.ranking_reasons.ranked_from_loop.body
    rcases hinv with ⟨hok, hnr⟩ | ⟨hok, L, hnext, hL, hres, hcnt, hb⟩
    · subst hok
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨fun h => absurd h (by simp), fun h => absurd h hnr⟩
    · subst hok
      simp only [↓reduceIte]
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
            refine ⟨Or.inl ⟨rfl, fun hr => ?_⟩, by simp⟩
            exact hf rfl ((hres.mp hr) p List.mem_cons_self)
          | true =>
            obtain ⟨pushed, newL, hs2, hrel, hsum2, hbnd, hw, hiff⟩ := ht rfl
            refine ⟨Or.inr ⟨rfl, L' ++ newL, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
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
            · simp only [↓reduceIte]
              unfold rkMsr
              rw [hs2, hnext1, List.drop_append_of_le_length (by omega), List.drop_eq_getElem_cons hlt]
              simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
              omega
      · have hlt' : ¬ next < alloc.vec.Vec.len stack := fun h => hlt ((vec_len_lt stack next).mp h)
        simp only [hlt', ↓reduceIte, spec_ok]
        have hd : stack.val.drop next.val = [] := List.drop_of_length_le (by omega)
        rw [hd] at hL
        cases hL
        simpa using hres.symm
  · exact Or.inr ⟨rfl, L0, hnext0, hL0, hres0, hcnt0, hb0⟩

/-- `ranked_from` decides `Ranked` from an item that stands for the item of the Lean. -/
theorem rr_ranked_from (hL : Decide.leastType) (hTy : Decide.typedAs)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A) {item : plan.ranking.Item} {L : RkI}
    (hit : RkItemRep P rp ra item L)
    (hb : L.Γ.binders.length + L.t.size < nameLimit) (ho : L.ops.length + L.t.size < nameLimit) :
    plan.ranking_reasons.ranked_from rp ra item ⦃ r =>
      r = true ↔ Ranked P A L.Γ L.ops L.e L.a ⦄ := by
  unfold plan.ranking_reasons.ranked_from
  have hnew : (alloc.vec.Vec.new plan.ranking.Item).val.length < Usize.max := by
    simp [alloc.vec.Vec.new]; scalar_tac
  step as ⟨stack, hs⟩
  have hloop := rr_ranked_from_loop hL hTy hin hAll L.Γ L.ops L.e L.a
    (max (L.Γ.binders.length + L.t.size) (L.ops.length + L.t.size)) (by omega) stack 0#usize [L]
    (by simp [hs])
    ?_ ?_ ?_ ?_
  · exact hloop
  · rw [hs]
    refine .cons hit .nil
  · simp
  · simp
  · simp

end Lemma.Link
