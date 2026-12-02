module
public import Specification.Link.Plan
public import Proofs.Plan.PremisesBasic
public import Proofs.Plan.Pl2Base

/-! `plan::unit_rank`: the rank of a unit that the evidence names, or zero. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

theorem unit_rank_spec (ra : ir.annotations.Annotations) (d m u : Usize) :
    plan.unit_rank ra d m u ⦃ r =>
      match unitRankOf ra d.val m.val u.val with
      | some x => r = x
      | none => r.val = 0 ⦄ := by
  unfold plan.unit_rank plan.unit_rank_loop plan.unit_rank_loop.body
  apply loop.spec_decr_nat (measure := fun (i : Usize) => ra.unit_ranks.val.length - i.val)
    (inv := fun i => i.val ≤ ra.unit_ranks.val.length ∧
      ∀ j, j < i.val → ∀ x, ra.unit_ranks.val[j]? = some x →
        (x.definition.val == d.val && x.measure.val == m.val && x.unit.val == u.val) = false)
  · intro i ⟨hi, h⟩
    simp only [alloc.vec.Vec.index_slice_index]
    by_cases hl : i < alloc.vec.Vec.len ra.unit_ranks
    · simp only [hl, ↓reduceIte]
      have hs : i.val < ra.unit_ranks.val.length := (vec_len_lt _ i).mp hl
      obtain ⟨x, hx⟩ : ∃ x, ra.unit_ranks.val[i.val]? = some x := ⟨_, List.getElem?_eq_getElem hs⟩
      rw [vec_idx i hx]
      simp only [bind_ok]
      by_cases hm : x.definition = d ∧ x.measure = m ∧ x.unit = u
      · obtain ⟨h1, h2, h3⟩ := hm
        simp only [h1, h2, h3, ↓reduceIte, spec_ok]
        have hfind : ra.unit_ranks.val.find? (fun y => y.definition.val == d.val &&
            y.measure.val == m.val && y.unit.val == u.val) = some x :=
          PremFind_some _ _ i.val x hx (by simp [h1, h2, h3]) h
        simp [unitRankOf, hfind]
      · have hf : (x.definition.val == d.val && x.measure.val == m.val && x.unit.val == u.val) =
            false := by
          by_contra hc
          apply hm
          simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hc
          exact ⟨UScalar.eq_of_val_eq hc.1.1, UScalar.eq_of_val_eq hc.1.2,
            UScalar.eq_of_val_eq hc.2⟩
        have hstep : (if x.definition = d then if x.measure = m then if x.unit = u then
            (ok (done x.rank) : Result (ControlFlow Usize Usize))
            else (do let i2 ← i + 1#usize; ok (cont i2))
            else (do let i2 ← i + 1#usize; ok (cont i2))
            else (do let i2 ← i + 1#usize; ok (cont i2))) =
            (do let i2 ← i + 1#usize; ok (cont i2)) := by
          by_cases a1 : x.definition = d
          · by_cases a2 : x.measure = m
            · by_cases a3 : x.unit = u
              · exact absurd ⟨a1, a2, a3⟩ hm
              · simp [a1, a2, a3]
            · simp [a1, a2]
          · simp [a1]
        rw [hstep]
        step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro j hj y hy
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hi2 ▸ hj) with hlt | heq
        · exact h j hlt y hy
        · subst heq
          rw [hx] at hy
          cases hy
          exact hf
    · simp only [hl, ↓reduceIte, spec_ok]
      have : i.val = ra.unit_ranks.val.length := by
        have : ¬ i.val < ra.unit_ranks.val.length := fun h => hl ((vec_len_lt _ i).mpr h)
        omega
      have hnone : ra.unit_ranks.val.find? (fun y => y.definition.val == d.val &&
          y.measure.val == m.val && y.unit.val == u.val) = none :=
        PremFind_none _ _ i.val (by omega) h
      simp [unitRankOf, hnone]
  · exact ⟨by simp, fun j hj => by simp at hj⟩

end Lemma.Link
