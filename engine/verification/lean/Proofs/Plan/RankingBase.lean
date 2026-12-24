module
public import Proofs.Plan.Pl2Roots
public import Proofs.Plan.RankingWitness
public import Proofs.Plan.PremisesBasic
public import Proofs.Plan.ScopeBase
public import Proofs.Plan.RankingBasics
public import Proofs.Plan.OccAnn

/-! `ranked` of `engine/src/core/plan/ranking.rs`: the reads of the evidence (`below`, the ranks of the
members and of the units), and the copies of scopes and operand ranks. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem rk_below {ra : ir.annotations.Annotations} {a b : plan.AnnRef} {xa xb : Ann}
    (ha : AnnRefRep ra a xa) (hb : AnnRefRep ra b xb) :
    plan.ranking.below ra a b ⦃ r => r = true ↔ Ann.Below xa xb ⦄ := by
  unfold plan.ranking.below
  obtain ⟨i, hi, hiv⟩ := ha.rank
  obtain ⟨i1, hi1, hi1v⟩ := hb.rank
  rw [hi, hi1]
  simp only [bind_ok]
  by_cases h1 : i < i1
  · simp only [h1, ↓reduceIte, spec_ok]
    have : i.val < i1.val := by scalar_tac
    simp only [true_iff]
    left; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i = i1
    · simp only [h2, ↓reduceIte]
      obtain ⟨i2, hi2, hi2v⟩ := ha.layer
      obtain ⟨i3, hi3, hi3v⟩ := hb.layer
      rw [hi2, hi3]
      simp only [bind_ok, spec_ok]
      have h2' : xa.rank = xb.rank := by rw [← hiv, ← hi1v, h2]
      have : (i2 < i3) ↔ i2.val < i3.val := by scalar_tac
      simp only [decide_eq_true_eq, this, Ann.Below]
      constructor
      · intro h; right; exact ⟨h2', by omega⟩
      · rintro (h | ⟨-, h⟩)
        · omega
        · omega
    · simp only [h2, ↓reduceIte, spec_ok]
      have : ¬ i.val < i1.val := by scalar_tac
      have h3 : i.val ≠ i1.val := fun h => h2 (UScalar.eq_of_val_eq h)
      simp only [Bool.false_eq_true, false_iff, Ann.Below]
      omega

/-- The annotation of a member that `member_ann` finds stands for that of the Lean, wherever the
member is. -/
theorem rk_member_ann {ra : ir.annotations.Annotations} {A : Annotations} (hAll : AnnRepAll ra A)
    (d l : Usize) : plan.member_ann ra d l ⦃ r => AnnRefRep ra r (A.member d.val l.val) ⦄ := by
  obtain ⟨h1, bound⟩ := hAll.1 d.val l.val
  refine spec_mono (PremMemberAnn_spec ra d l) ?_
  intro r hr
  unfold TreeRep at h1
  revert hr
  rcases hroot : memberRoot ra d.val l.val with _ | u
  · rw [hroot] at h1
    intro hr; subst hr; exact h1
  · rw [hroot] at h1
    intro hr; subst hr; exact ⟨h1, bound⟩

theorem rk_root_annotation {ra : ir.annotations.Annotations} {A : Annotations}
    (hAll : AnnRepAll ra A) {roots : eval.table.KeyTable}
    (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    (d l : Usize) :
    plan.occurrences.root_annotation ra roots d l ⦃ r => AnnRefRep ra r (A.member d.val l.val) ⦄ := by
  rw [root_annotation_eq hRoots]
  exact rk_member_ann hAll d l

theorem rk_unit_rank {ra : ir.annotations.Annotations} {A : Annotations} (hAll : AnnRepAll ra A)
    (d m u : Usize) : plan.unit_rank ra d m u ⦃ r => r.val = A.unitRank d.val m.val u.val ⦄ := by
  have h1 := hAll.2 d.val m.val u.val
  unfold plan.unit_rank plan.unit_rank_loop plan.unit_rank_loop.body
  apply loop.spec_decr_nat (measure := fun (i : Usize) => ra.unit_ranks.val.length - i.val)
    (inv := fun i => i.val ≤ ra.unit_ranks.val.length ∧
      ∀ j, j < i.val → ∀ x, ra.unit_ranks.val[j]? = some x →
        (x.definition.val == d.val && x.measure.val == m.val && x.unit.val == u.val) = false)
  · intro i ⟨hi, h⟩
    simp only
    split_ifs with hl
    · have hs : i.val < ra.unit_ranks.val.length := hl
      step as ⟨r, hr⟩
      by_cases e1 : r.definition = d
      · by_cases e2 : r.measure = m
        · by_cases e3 : r.unit = u
          · simp only [e1, e2, e3, ↓reduceIte, spec_ok]
            have hfind : ra.unit_ranks.val.find? (fun x => x.definition.val == d.val &&
                x.measure.val == m.val && x.unit.val == u.val) = some r :=
              PremFind_some _ _ i.val r (by rw [hr, List.getElem?_eq_getElem hs])
                (by simp [e1, e2, e3]) h
            have : unitRankOf ra d.val m.val u.val = some r.rank := by simp [unitRankOf, hfind]
            rw [this] at h1
            exact h1.1
          · simp only [e1, e2, e3, ↓reduceIte]
            step as ⟨i', hi'⟩
            refine ⟨by scalar_tac, ?_, by scalar_tac⟩
            intro j hj x hx
            rcases Nat.lt_succ_iff_lt_or_eq.mp (hi' ▸ hj) with hlt | heq
            · exact h j hlt x hx
            · subst heq
              rw [List.getElem?_eq_getElem hs] at hx
              have : r = x := by rw [hr]; exact Option.some.inj hx
              subst this
              have : ¬ r.unit.val = u.val := fun hh => e3 (UScalar.eq_of_val_eq hh)
              simp [this]
        · simp only [e1, e2, ↓reduceIte]
          step as ⟨i', hi'⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          intro j hj x hx
          rcases Nat.lt_succ_iff_lt_or_eq.mp (hi' ▸ hj) with hlt | heq
          · exact h j hlt x hx
          · subst heq
            rw [List.getElem?_eq_getElem hs] at hx
            have : r = x := by rw [hr]; exact Option.some.inj hx
            subst this
            have : ¬ r.measure.val = m.val := fun hh => e2 (UScalar.eq_of_val_eq hh)
            simp [this]
      · simp only [e1, ↓reduceIte]
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro j hj x hx
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hi' ▸ hj) with hlt | heq
        · exact h j hlt x hx
        · subst heq
          rw [List.getElem?_eq_getElem hs] at hx
          have : r = x := by rw [hr]; exact Option.some.inj hx
          subst this
          have : ¬ r.definition.val = d.val := fun hh => e1 (UScalar.eq_of_val_eq hh)
          simp [this]
    · simp only [spec_ok]
      have : i.val = ra.unit_ranks.val.length := by scalar_tac
      have hnone : ra.unit_ranks.val.find? (fun x => x.definition.val == d.val &&
          x.measure.val == m.val && x.unit.val == u.val) = none :=
        PremFind_none _ _ i.val (by omega) h
      have : unitRankOf ra d.val m.val u.val = none := by simp [unitRankOf, hnone]
      rw [this] at h1
      simpa using h1.symm
  · exact ⟨by simp, fun j hj => by simp at hj⟩

end Lemma.Link
