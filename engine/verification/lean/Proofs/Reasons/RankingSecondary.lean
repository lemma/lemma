module
public import Proofs.Reasons.RankingNames
public import Proofs.Reasons.RankingUnsupported
public import Proofs.Plan.MeasuresMemberTy

/-! `secondary` of `engine/src/core/plan/ranking_reasons.rs` against `rkSec`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Ir.Typing Lemma.Proofs

open Classical

theorem rr_secondary (hL : Decide.leastType) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A) {w : plan.ranking_reasons.Walked}
    {p : RPos} (hw : WRep P rp ra w p) (S : Nat) (hS : p.Within S) (hSN : S < nameLimit) :
    plan.ranking_reasons.secondary rp ra w ⦃ r => r = true ↔ rkSec P A p ⦄ := by
  have hbig := rk_nameLimit_lt hin
  unfold plan.ranking_reasons.secondary
  obtain ⟨node, hn⟩ := Lemma.Link.ExprRep.node hw.1.1
  rw [alloc.vec.Vec.index_slice_index, vec_idx w.item.expr hn]
  simp only [bind_ok]
  obtain ⟨cnt, hcnt, hcntv⟩ := hw.1.2.2.2.1.parts_len
  rw [hcnt]
  simp only [bind_ok]
  have hPR := ExprRep.parts_rep hw.1.1 hn
  have hpl : (nodeParts node).length = p.e.parts.length := hPR.length_eq
  have hel : p.e.parts.length < nameLimit := by
    have h3 := rk_length_le_sum p.t.parts (fun u _ => Lemma.Ir.Typing.Ann.size_pos u)
    have h4 := rk_parts_size_le p.t
    have h5 := (Lemma.Ir.fits_parts hw.fits).1
    have h6 := hS.1
    omega
  obtain ⟨v, hv, hids⟩ := node_parts_ids node (by omega)
  rw [hv]
  simp only [bind_ok]
  have hvl : v.val.length = p.e.parts.length := by
    have := congrArg List.length hids
    simpa [ids, hpl] using this
  have hU := rr_unsupported hL hin hAll hw S hS hSN
  by_cases hne : p.a.parts.length = p.e.parts.length
  · have hb1 : (cnt != alloc.vec.Vec.len v) = false := by
      have : cnt.val = (alloc.vec.Vec.len v).val := by
        rw [hcntv]; simp [alloc.vec.Vec.len, hvl, hne]
      simp [bne, UScalar.eq_of_val_eq this]
    simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    step with hU as ⟨b, hb⟩
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte, spec_ok]
      unfold rkSec
      simp only [true_iff]
      exact Or.inr (Or.inl (hb.mp hbt))
    · have hbf : b = false := by simpa using hbt
      subst hbf
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnu : ¬ Ranked.Unsupported P A p.Γ p.e p.a := fun h => by simpa using hb.mpr h
      have hRk : rkSec P A p ↔
          (p.named = true ∧ ∃ l fb, p.e = .given l fb ∧ P.memberTy p.Γ.definition l = none) := by
        unfold rkSec; simp [hne, hnu]
      rw [hRk]
      have hE := hw.1.1
      have hSc := hw.1.2.1
      have hnm := hw.2.2
      have h2 : ∀ n' : ir.program.Node, (rp.exprs.nodes.val)[w.item.expr.val]? = some n' →
          n' = node := fun n' h => Option.some.inj (h.symm.trans hn)
      clear hn hU hb hPR hids
      generalize p.e = e0 at hE ⊢
      cases hE
      case givenNone u l hl h' =>
        have h3 := h2 _ h'
        subst h3
        have hmt := lm_member_ty rp P hin.1 w.item.scope.definition u p.Γ.definition l hSc.1 hl
        by_cases hnm' : w.named = true
        · simp only [hnm', ↓reduceIte]
          step with hmt as ⟨o, ho⟩
          have hpn : p.named = true := hnm ▸ hnm'
          cases o with
          | none => simp [hpn, ho]
          | some t =>
            obtain ⟨T, -, hT⟩ := ho
            simp [hpn, hT]
        · have hpn : p.named ≠ true := by rw [← hnm]; exact hnm'
          simp [hnm', hpn]
      case givenSome u j l e hl he h' =>
        have h3 := h2 _ h'
        subst h3
        have hmt := lm_member_ty rp P hin.1 w.item.scope.definition u p.Γ.definition l hSc.1 hl
        by_cases hnm' : w.named = true
        · simp only [hnm', ↓reduceIte]
          step with hmt as ⟨o, ho⟩
          have hpn : p.named = true := hnm ▸ hnm'
          cases o with
          | none => simp [hpn, ho]
          | some t =>
            obtain ⟨T, -, hT⟩ := ho
            simp [hpn, hT]
        · have hpn : p.named ≠ true := by rw [← hnm]; exact hnm'
          simp [hnm', hpn]
      all_goals
        have h3 := h2 _ ‹(rp.exprs.nodes.val)[w.item.expr.val]? = some _›
        subst h3
        simp [spec_ok]
  · have hb1 : (cnt != alloc.vec.Vec.len v) = true := by
      have : cnt.val ≠ (alloc.vec.Vec.len v).val := by
        rw [hcntv]; simp [alloc.vec.Vec.len, hvl, hne]
      simpa [bne] using fun h => this (by rw [h]; rfl)
    split
    · simp only [spec_ok]
      unfold rkSec
      simp only [true_iff]
      exact Or.inl hne
    · next h => exact absurd hb1 h

end Lemma.Link
