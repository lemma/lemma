module
public import Specification.Link.Plan
public import Proofs.Plan.ReportsSpots
public import Proofs.Reasons.AssembleHolds
public import Proofs.Plan.ReportsSizes

/-! `plan::holds_member`: the premises of one kind at the expression of a member. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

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
    {P : Program} {A : Annotations} {L : Limits} {rl : plan.reports.Limits} {sh : plan.Shared}
    (E : Env rp ra P A L rl sh) (d l : Usize) (dl ll : Nat) (D : Definition) (m : MemberDecl)
    (hd : NatRep d dl) (hl : NatRep l ll) (hD : P.definitions[dl]? = some D)
    (hm : D.member ll = some m) (k : plan.reports.Rejection)
    (hprev : ∀ k', KindBefore k' (rejectionIr k) → Spot.Holds P A L k' (Spot.member dl ll)) :
    ∃ b, plan.holds_member rp ra rl sh d l k = ok b ∧
      (b = true ↔ Spot.Holds P A L (rejectionIr k) (Spot.member dl ll)) := by
  have hin := E.hin
  obtain ⟨hprog, hwp, hann, hwa, hrep, harep⟩ := hin
  obtain ⟨hml, hmmem⟩ := member_label D ll m hm
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hprog hd hD
  unfold plan.holds_member
  simp only [alloc.vec.Vec.index_slice_index]
  rw [vec_idx d hrd]
  simp only [bind_ok]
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
    rw [vec_idx i hmr]
    simp only [bind_ok]
    have hlm : NatRep l md.label := by rw [hml]; exact hl
    obtain ⟨a, hae, ha⟩ := Lemma.Proofs.spec_imp_exists
      (PremMemberAnn_rep hann d l dl D md hd hD hmmem hlm)
    rw [hae]
    simp only [bind_ok]
    have hhas : P.HasExpr md.expr :=
      ⟨D, List.mem_of_getElem? hD, Or.inl ⟨md, hmmem, Relation.ReflTransGen.refl⟩⟩
    rw [hml] at ha
    cases k with
    | Scope =>
      simp only [rejectionIr, Spot.Holds]
      rw [forall_member_iff P dl ll D md hD hm]
      obtain ⟨v, hv, hvr⟩ := E.hy.occ rp ra P A 0#u128 mr.expr a 0 md.expr (A.member dl ll)
        E.hin hhas rfl hrep2.2.2.2 ha
      rw [hv]
      simp only [bind_ok]
      obtain ⟨b, hb, hbi⟩ := E.hy.scopeOk rp ra P A (alloc.vec.Vec.deref sh.facts.sealed) d mr.expr
        a (alloc.vec.Vec.deref v) dl md.expr (A.member dl ll) E.hin
        (by simpa using E.hsh.sealed) hhas hd (List.getElem?_eq_some_iff.mp hD).1
        hrep2.2.2.2 ha (by simpa using hvr)
      exact ⟨b, hb, hbi⟩
    | Ranking =>
      simp only [rejectionIr, Spot.Holds]
      rw [forall_member_iff P dl ll D md hD hm]
      have hsc := hprev Rejection.scope ⟨0, 1, rfl, rfl, by omega⟩
      simp only [Spot.Holds] at hsc
      rw [forall_member_iff P dl ll D md hD hm] at hsc
      obtain ⟨b, hb, hbi⟩ := E.hy.ranked rp ra P A d mr.expr a dl md.expr (A.member dl ll)
        E.hin E.hA hd hrep2.2.2.2 ha ⟨A.member dl ll, hsc.1, by
          have := member_tree_lt harep hD hmmem; rwa [hml] at this⟩
      exact ⟨b, hb, hbi⟩
    | Typing =>
      simp only [rejectionIr, Spot.Holds]
      rw [forall_member_iff P dl ll D md hD hm]
      have hsc := hprev Rejection.scope ⟨0, 2, rfl, rfl, by omega⟩
      simp only [Spot.Holds] at hsc
      rw [forall_member_iff P dl ll D md hD hm] at hsc
      obtain ⟨b, hb, hbi⟩ := E.hsh.memberOk d i dl D md hd hD hmd ⟨A.member dl ll, hsc.1, by
        have := member_tree_lt harep hD hmmem; rwa [hml] at this⟩
      exact ⟨b, hb, hbi⟩
    | Lengths =>
      simp only [rejectionIr, Spot.Holds]
      rw [forall_member_iff P dl ll D md hD hm]
      have hty := hprev Rejection.typing ⟨2, 3, rfl, rfl, by omega⟩
      simp only [Spot.Holds] at hty
      rw [forall_member_iff P dl ll D md hD hm] at hty
      have htyped : Typed P ⟨dl, []⟩ md.expr md.ty := hty.2.2.2.1
      have hom : P.SubMembers dl md.expr := typed_subMembers htyped
      have hdlt : dl < P.definitions.length := (List.getElem?_eq_some_iff.mp hD).1
      obtain ⟨Fv, hFv, hFvv⟩ := forall₂_getElem?' E.hsh.frames (i := dl) (b := dl)
        (by simp [hdlt])
      rw [vec_idx d (by rw [hd.1]; exact hFv)]
      simp only [bind_ok]
      have hlens : LengthsRep ⟨rp, ra, alloc.vec.Vec.deref sh.facts.applications, rl.rows⟩
          rp ra P A L.rows :=
        ⟨rfl, rfl, by simpa using E.hsh.apps, E.hL.2⟩
      obtain ⟨b, hb, hbi⟩ := E.hy.long rp ra P A ⟨rp, ra, alloc.vec.Vec.deref sh.facts.applications,
        rl.rows⟩ L.rows d mr.expr Fv a dl md.expr (A.member dl ll) E.hin hhas hlens hd hFvv
        hrep2.2.2.2 ha hom
      rw [hb]
      simp only [bind_ok]
      obtain ⟨b2, hb2, hbi2⟩ := E.hy.totalOk rp ra P A ⟨rp, ra, alloc.vec.Vec.deref sh.facts.applications,
        rl.rows⟩ L.rows d i dl D md E.hin hlens hd hD hmd
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        exact ⟨b2, hb2, by rw [hbi2]; exact ⟨fun h => ⟨hbi.mp hbt, h⟩, fun h => h.2⟩⟩
      · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
        exact ⟨false, rfl, ⟨fun h => absurd h (by simp), fun h => absurd (hbi.mpr h.1) hbt⟩⟩
    | Size =>
      simp only [rejectionIr, Spot.Holds]
      exact ⟨true, rfl, by simp⟩
    | Steps =>
      simp only [rejectionIr, Spot.Holds]
      exact ⟨true, rfl, by simp⟩

end Lemma.Link
