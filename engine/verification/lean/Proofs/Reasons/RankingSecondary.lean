module
public import Proofs.Reasons.RankingNames
public import Proofs.Reasons.RankingUnsupported
public import Proofs.Plan.MeasuresMemberTy

/-! `secondary` of `engine/src/core/plan/ranking_reasons.rs` against `rkSec`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Ir.Typing Lemma.Proofs

open Classical SC.DiscoveryWriter

theorem rr_secondary {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A)
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    {w : plan.ranking_reasons.Walked}
    {p : RPos} (hw : WRep P rp ra w p) (S : Nat) (hS : p.Within S) (hSN : S < nodeLimit) :
    Classifies (fun inst state => plan.ranking_reasons.secondary inst state members roots rp ra w)
      (rkSec P A p) := by
  have hbig := nodeLimit_room.1
  unfold plan.ranking_reasons.secondary
  obtain ⟨node, hn⟩ := Lemma.Link.ExprRep.node hw.1.1
  rw [alloc.vec.Vec.index_slice_index, vec_idx w.item.expr hn]
  simp only [bind_ok]
  obtain ⟨cnt, hcnt, hcntv⟩ := hw.1.2.2.2.1.parts_len
  rw [hcnt]
  simp only [bind_ok]
  have hPR := ExprRep.parts_rep hw.1.1 hn
  have hpl : (nodeParts node).length = p.e.parts.length := hPR.length_eq
  have hel : p.e.parts.length < nodeLimit := by
    have h3 := rk_length_le_sum p.t.parts (fun u _ => Lemma.Ir.Typing.Ann.size_pos u)
    have h4 := rk_parts_size_le p.t
    have h5 := (Lemma.Ir.fits_parts hw.fits).1
    have h6 := hS.1
    omega
  obtain ⟨v, hv, hids⟩ := operand_view node (by omega)
  rw [hv]
  simp only [bind_ok]
  have hvl : v.val.length = p.e.parts.length := by
    have := congrArg List.length hids
    simpa [ids, hpl] using this
  have hU := rr_unsupported hMembers hin hAll hRoots hw S hS hSN
  by_cases hne : p.a.parts.length = p.e.parts.length
  · have hb1 : (cnt != alloc.vec.Vec.len v) = false := by
      have : cnt.val = (alloc.vec.Vec.len v).val := by
        rw [hcntv]; simp [alloc.vec.Vec.len, hvl, hne]
      simp [bne, UScalar.eq_of_val_eq this]
    simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b,checked,hb⟩ := hU
    by_cases hbt : b = true
    · subst b
      refine ⟨true,checked.thenCall (Checks.pure true) ?_ ?_,?_⟩
      · intro M inst state next h
        simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M inst state reason next h
        simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      · exact ⟨fun _ => Or.inr (Or.inl (hb.mp rfl)),fun _ => rfl⟩
    · have hbf : b = false := by simpa using hbt
      subst b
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
      clear hn hb hPR hids
      generalize p.e = e0 at hE ⊢
      cases hE
      case givenNone u l hl h' | givenSome u _ l _ hl _ h' =>
        have h3 := h2 _ h'
        subst h3
        obtain ⟨value,read,ho⟩ := spec_imp_exists (scopeA_member_index hin.1 hMembers w.item.scope.definition u)
        rw [hSc.1.1,hl.1] at ho
        have missing : value = none ↔ P.memberTy p.Γ.definition l = none := by
          simpa using not_congr ho
        refine ⟨_,checked.thenCall (Checks.pure (w.named && value.isNone)) ?_ ?_,?_⟩
        · intro M inst state next h
          cases w.named <;>
            simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,read,core.option.Option.is_none]
        · intro M inst state reason next h
          simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
        · simp [hnm,missing]
      all_goals
        have h3 := h2 _ ‹(rp.exprs.nodes.val)[w.item.expr.val]? = some _›
        subst h3
        refine ⟨_,checked.thenCall (Checks.pure false) ?_ ?_,?_⟩
        · intro M inst state next h
          simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        · intro M inst state reason next h
          simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
        · simp
  · have hb1 : (cnt != alloc.vec.Vec.len v) = true := by
      have : cnt.val ≠ (alloc.vec.Vec.len v).val := by
        rw [hcntv]; simp [alloc.vec.Vec.len, hvl, hne]
      simpa [bne] using fun h => this (by rw [h]; rfl)
    simp only [hb1,ite_true]
    exact ⟨_,Checks.pure true,⟨fun _ => Or.inl hne,fun _ => rfl⟩⟩

end Lemma.Link
