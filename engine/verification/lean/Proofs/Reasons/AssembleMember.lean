module
public import Proofs.Plan.RankingFinal
public import Proofs.Plan.ScopeMain
public import Proofs.Plan.WalkRead
public import Specification.Link.Plan
public import Proofs.Plan.ReportsSpots
public import Proofs.Reasons.AssembleHolds
public import Proofs.Plan.ReportsSizes

/-! `plan::holds_member`: the premises of one kind at the expression of a member. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open SC.DiscoveryWriter

/-- `find_member` gives the place of the first member with the label, as the Lean has it. -/
theorem find_member_idx {nodes : List ir.program.Node} {rd : ir.program.Definition}
    {D : Definition} (hdr : DefRep nodes rd D) (label : Usize) :
    plan.measures.find_member rd label ⦃ r => match r with
      | none => D.member label.val = none
      | some k => ∃ mr md, rd.members.val[k.val]? = some mr ∧ D.members[k.val]? = some md ∧
          D.member label.val = some md ∧ MemberRep nodes mr md ⦄ := by
  refine spec_mono (Meas.find_member_spec rd label) ?_
  intro r hr
  have hrel := findIdx?_rel hdr.1 (p := fun x => decide (x.label = label))
    (q := fun y => decide (y.label = label.val)) (fun a b hab => by
      have := hab.1.1
      simp only [decide_eq_decide]
      constructor
      · intro h; rw [← this, h]
      · intro h; exact UScalar.eq_of_val_eq (by rw [this]; exact h))
  rw [hrel] at hr
  have hfi : D.members.find? (fun y => decide (y.label = label.val)) =
      (D.members.findIdx? (fun y => decide (y.label = label.val))).bind (D.members[·]?) :=
    List.find?_eq_bind_findIdx?_getElem?
  cases r with
  | none =>
    simp only [Option.map_none] at hr
    unfold Definition.member
    rw [hfi, ← hr]; rfl
  | some k =>
    simp only [Option.map_some] at hr
    have hlt := (List.findIdx?_eq_some_iff_getElem.mp hr.symm).1
    have hget : D.members[k.val]? = some D.members[k.val] := List.getElem?_eq_getElem hlt
    have hmem : D.member label.val = some D.members[k.val] := by
      unfold Definition.member
      rw [hfi, ← hr]; simp
    obtain ⟨mr, hmr, hrep⟩ := PremMember_of_rep hdr hget
    exact ⟨mr, _, hmr, hget, hmem, hrep⟩

theorem forall_member_iff (P : Program) (dl ll : Nat) (D : Definition) (m : MemberDecl)
    (hD : P.definitions[dl]? = some D) (hm : D.member ll = some m) (Q : MemberDecl → Prop) :
    (∀ (D' : Definition) (m' : MemberDecl), P.definitions[dl]? = some D' → D'.member ll = some m' →
      Q m') ↔ Q m := by
  constructor
  · intro h; exact h D m hD hm
  · intro h D' m' hD' hm'
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    exact h

theorem member_label (D : Definition) (ll : Nat) (m : MemberDecl) (hm : D.member ll = some m) :
    m.label = ll ∧ m ∈ D.members := by
  unfold Definition.member at hm
  exact ⟨by simpa using List.find?_some hm, List.mem_of_find?_eq_some hm⟩

theorem holds_member_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} {sh : plan.Shared}
    (E : Env rp ra P A sh) (d l : Usize) (dl ll : Nat) (D : Definition) (m : MemberDecl)
    (hd : NatRep d dl) (hl : NatRep l ll) (hD : P.definitions[dl]? = some D)
    (hm : D.member ll = some m) (k : plan.reports.Rejection)
    (hprev : ∀ k', KindBefore k' (rejectionIr k) → Spot.Holds P A k' (Spot.member dl ll)) :
    Classifies (fun inst state => plan.holds_member inst state rp ra sh d l k)
      (Spot.Holds P A (rejectionIr k) (Spot.member dl ll)) := by
  have hin := E.hin
  obtain ⟨hprog, hwp, hann, hwa, hrep, harep, -⟩ := hin
  obtain ⟨hml, hmmem⟩ := member_label D ll m hm
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hprog hd hD
  unfold plan.holds_member
  rw [declaration_lookup_eq E.hsh.indexes.members d l hrd]
  obtain ⟨o, ho, hq⟩ := Lemma.Proofs.spec_imp_exists (find_member_idx hdr l)
  rw [ho]
  rw [hl.1] at hq
  cases o with
  | none => rw [hm] at hq; simp at hq
  | some i =>
    obtain ⟨mr, md, hmr, hmd, hmem2, hrep2⟩ := hq
    rw [hm] at hmem2
    have hmdm : md = m := (Option.some.inj hmem2).symm
    subst hmdm
    simp only [bind_ok]
    simp only [alloc.vec.Vec.index_slice_index, vec_idx d hrd, bind_ok]
    rw [vec_idx i hmr]
    simp only [bind_ok]
    have hlm : NatRep l md.label := by rw [hml]; exact hl
    obtain ⟨a, hae, ha⟩ := Lemma.Proofs.spec_imp_exists
      (PremMemberAnn_rep hann harep d l dl D md hd hD hmmem hlm)
    rw [root_annotation_eq E.hsh.indexes.roots, hae]
    simp only [bind_ok]
    have hhas : P.HasExpr md.expr :=
      ⟨D, List.mem_of_getElem? hD, Or.inl ⟨md, hmmem, Relation.ReflTransGen.refl⟩⟩
    rw [hml] at ha
    cases k with
    | Scope =>
      simp only [rejectionIr, Spot.Holds]
      rw [forall_member_iff P dl ll D md hD hm]
      obtain ⟨walk, get, rep⟩ := definitionWalk_at (occsRep_zipIdx E.hsh.occs) hd hD
      obtain ⟨v,hv,hvr⟩ := rep.member i hmd
      rw [hml] at hvr
      simp only [vec_idx d get,bind_ok,hv]
      obtain ⟨b,hb,hbi⟩ := scopeA_scope_ok_decides E.hin E.hsh.indexes.members
        (alloc.vec.Vec.deref sh.facts.sealed) (by simpa using E.hsh.sealed)
        d mr.expr a v dl md.expr (A.member dl ll) hhas hd hrep2.2.2.2.1 ha hvr
      refine ⟨b,hb.thenCall (Checks.pure _) ?_ ?_,hbi⟩
      · intro M inst state mid h
        simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M inst state reason mid h
        simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    | Ranking =>
      simp only [rejectionIr, Spot.Holds]
      rw [forall_member_iff P dl ll D md hD hm]
      have hsc := hprev Rejection.scope ⟨0, 1, rfl, rfl, by omega⟩
      simp only [Spot.Holds] at hsc
      rw [forall_member_iff P dl ll D md hD hm] at hsc
      obtain ⟨b, hb, hbi⟩ := rk_ranked (typedAs_proof tyDec_tmNeeds) rp ra P A sh.members sh.roots d mr.expr a dl md.expr (A.member dl ll)
        E.hin E.hA E.hsh.indexes.members E.hsh.indexes.roots hd hrep2.2.2.2.1 ha ⟨A.member dl ll, hsc.1, by
          have := member_tree_lt harep hD hmmem; rwa [hml] at this⟩
      refine ⟨b,hb.thenCall (Checks.pure _) ?_ ?_,hbi⟩
      · intro M inst state mid h
        simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M inst state reason mid h
        simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    | Typing =>
      simp only [rejectionIr, Spot.Holds]
      rw [forall_member_iff P dl ll D md hD hm]
      have hsc := hprev Rejection.scope ⟨0, 2, rfl, rfl, by omega⟩
      simp only [Spot.Holds] at hsc
      rw [forall_member_iff P dl ll D md hD hm] at hsc
      obtain ⟨b, hb, hbi⟩ := E.hsh.memberOk d i dl D md hd hD hmd ⟨A.member dl ll, hsc.1, by
        have := member_tree_lt harep hD hmmem; rwa [hml] at this⟩
      exact ⟨b,Checks.constant _ (by intros; simp [hb]),hbi⟩

end Lemma.Link
