module
public import Proofs.Reasons.TypingShapeTables

/-! `definition_reasons`: the reasons of `Program.ShapeFails` of a definition. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

theorem definition_reasons_spec (rp : ir.program.Program) (P : Program) (hprog : ProgramRep rp P)
    {members : eval.table.KeyTable} (ht : KeyTableRep members (onTwo (memberAt rp)))
    (d : Usize) (D : Definition) (dr : ir.program.Definition)
    (hdlt : d.val < rp.definitions.val.length) (hdr : rp.definitions.val[d.val] = dr)
    (hDR : DefRep rp.exprs.nodes.val dr D) (F : Reason → Prop) (hF : ∀ c, ¬ F c)
    (hnl : D.tables.length < nameLimit) (out : alloc.vec.Vec plan.reports.Report)
    (hroom : out.val.length + 6 + 2 * D.tables.length < Usize.max) :
    Spec' (SC.delivered (plan.typing_reasons.definition_reasons SC.directReports members rp d ((),out))) (fun r =>
      ∃ new, r.val = out.val ++ new ∧
        TyAre SlotLt (plan.reports.Spot.Definition d) F new (fun c => P.ShapeFails D c) ∧
        new.length ≤ 6 + 2 * D.tables.length) := by
  have hmlenD : dr.members.val.length = D.members.length := hDR.1.length_eq
  have hlt : d < alloc.vec.Vec.len rp.definitions := by rw [vec_len_lt]; exact hdlt
  unfold plan.typing_reasons.definition_reasons
  simp only [hlt, ↓reduceIte]
  rw [Meas.vindex_eq _ _ hdlt, hdr]
  simp only [Aeneas.Std.bind_ok]
  -- distinct labels
  obtain ⟨b1, hb1, hb1i⟩ := Lemma.Proofs.spec_imp_exists (Meas.distinct_labels_spec ht d dr (by rw [List.getElem?_eq_getElem hdlt,hdr]))
  rw [hb1]
  simp only [Aeneas.Std.bind_ok]
  obtain ⟨o1, n1, h1, e1, a1, l1⟩ := push_unless (R := SlotLt) (plan.reports.Spot.Definition d) F b1
    plan.reports.Reason.DuplicateMemberLabel .duplicateMemberLabel trivial (hF _) out
    (by omega)
  simp only [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.report,
    Std.bind_assoc,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
    SC.delivered_bind,SC.delivered_if]
  rw [← ite_not (b1 = true), SC.report_then, ite_not]
  rw [h1]
  simp only [Aeneas.Std.bind_ok]
  -- distinct tables
  obtain ⟨b2, hb2, hb2i⟩ := Lemma.Proofs.spec_imp_exists (Meas.distinct_tables_spec dr)
  rw [hb2]
  simp only [Aeneas.Std.bind_ok]
  obtain ⟨o2, n2, h2, e2, a2, l2⟩ := push_unless (R := SlotLt) (plan.reports.Spot.Definition d) F b2
    plan.reports.Reason.DuplicateTableMeasure .duplicateTableMeasure trivial (hF _) o1
    (by rw [e1]; simp only [List.length_append]; omega)
  rw [← ite_not (b2 = true), SC.report_then, ite_not]
  rw [h2]
  simp only [Aeneas.Std.bind_ok]
  -- the tables
  obtain ⟨o3, ho3, n3, e3, a3, l3⟩ := table_reasons_spec rp P hprog d D dr hdlt hdr hDR F hF hnl o2
    (by rw [e2, e1]; simp only [List.length_append]; omega)
  rw [SC.delivered_ok.mp ho3]
  simp only [bind_ok,SC.delivered_bind,SC.delivered_if,SC.delivered_value]
  -- the key
  have hkd := Meas.key_distinct_spec rp d hdlt
  obtain ⟨b4, hb4, hb4i⟩ := Lemma.Proofs.spec_imp_exists hkd
  rw [hdr] at hb4i
  rw [hb4]
  simp only [Aeneas.Std.bind_ok]
  obtain ⟨o4, n4, h4, e4, a4, l4⟩ := push_unless (R := SlotLt) (plan.reports.Spot.Definition d) F b4
    plan.reports.Reason.DuplicateKeyLabel .duplicateKeyLabel trivial (hF _) o3
    (by rw [e3, e2, e1]; simp only [List.length_append]; omega)
  rw [← ite_not (b4 = true), SC.report_then, ite_not]
  rw [h4]
  simp only [Aeneas.Std.bind_ok]
  obtain ⟨me, hme, hmei⟩ : ∃ me, plan.typing_reasons.key_members_exist members rp d = ok me ∧
      (me = true ↔ ∀ k ∈ D.key, (D.member k).isSome = true) := by
    unfold plan.typing_reasons.key_members_exist
    rw [Meas.vindex_eq _ _ hdlt, hdr]
    simp only [Aeneas.Std.bind_ok]
    exact Lemma.Proofs.spec_imp_exists (Meas.key_members_exist_spec ht d (by rw [List.getElem?_eq_getElem hdlt, hdr]) hDR)
  rw [hme]
  simp only [Aeneas.Std.bind_ok]
  obtain ⟨o5, n5, h5, e5, a5, l5⟩ := push_unless (R := SlotLt) (plan.reports.Spot.Definition d) F me
    plan.reports.Reason.KeyMemberMissing .keyMemberMissing trivial (hF _) o4
    (by rw [e4, e3, e2, e1]; simp only [List.length_append]; omega)
  rw [← ite_not (me = true), SC.report_then, ite_not]
  rw [h5]
  simp only [Aeneas.Std.bind_ok]
  have hkl : dr.key.val.length = D.key.length := hDR.2.1.length_eq
  have hb3 : dr.key.is_empty = ok (decide (D.key = [])) := by
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hkl]
  rw [hb3]
  simp only [Aeneas.Std.bind_ok]
  refine Spec'.mono (Q := fun r => ∃ n6, r.val = o5.val ++ n6 ∧
      TyAre SlotLt (plan.reports.Spot.Definition d) F n6
        (fun c => c = .keyNotPart ∧ D.key ≠ [] ∧ me = true ∧ D.keyParts = none) ∧ n6.length ≤ 1) ?_ ?_
  · by_cases hke : D.key = []
    · have hdk : decide (D.key = []) = true := by simpa using hke
      rw [hdk]
      simp only [↓reduceIte]
      refine Spec'.of_ok ⟨[], by simp, ?_, by simp⟩
      exact (TyAre.nil _ F).congr (fun c => by simp [hke])
    · simp only [hke, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hme' : me = true
      · simp only [hme', ↓reduceIte]
        obtain ⟨o, ho, hoi⟩ := Lemma.Proofs.spec_imp_exists (Meas.key_shape_spec ht d (by rw [List.getElem?_eq_getElem hdlt, hdr]) hDR)
        rw [ho]
        simp only [Aeneas.Std.bind_ok]
        obtain ⟨o6, n6, h6, e6, a6, l6⟩ := push_unless (R := SlotLt) (plan.reports.Spot.Definition d) F o
          plan.reports.Reason.KeyNotPart .keyNotPart trivial (hF _) o5
          (by rw [e5, e4, e3, e2, e1]; simp only [List.length_append]; omega)
        simp only [Std.bind_pure]
        rw [h6]
        refine Spec'.of_ok ⟨n6, e6, ?_, l6⟩
        refine a6.congr (fun c => ?_)
        have rejected : o = false ↔ D.keyParts = none := by
          cases o <;> cases hp : D.keyParts <;> simp_all [Meas.KeyShape]
        simp [rejected, hke]
      · simp only [hme', Bool.false_eq_true, ↓reduceIte]
        refine Spec'.of_ok ⟨[], by simp, ?_, by simp⟩
        exact (TyAre.nil _ F).congr (fun c => by simp)
  · rintro r ⟨n6, e6, a6, l6⟩
    have hm1 : (List.map (fun x => x.label.val) dr.members.val) = D.members.map (·.label) :=
      Meas.forall₂_map_eq _ _ hDR.1 (fun a b hab => hab.1.1)
    have hm2 : (List.map (fun x => x.measure.val) dr.tables.val) = D.tables.map (·.measure) :=
      Meas.forall₂_map_eq _ _ hDR.2.2 (fun a b hab => hab.1.1)
    have hm4 : (List.map (fun x => x.val) dr.key.val) = D.key := by
      have := Meas.forall₂_map_eq (fun (u : Usize) => u.val) (fun n : Nat => n) hDR.2.1
        (fun a b hab => hab.1)
      simpa using this
    have hb1' : b1 = false ↔ ¬ (D.members.map (·.label)).Nodup := by
      rw [← hm1]
      constructor
      · intro h h'
        have := hb1i.mpr h'
        rw [h] at this
        exact absurd this (by simp)
      · intro h
        cases hb : b1
        · rfl
        · exact absurd (hb1i.mp hb) h
    have hb2' : b2 = false ↔ ¬ (D.tables.map (·.measure)).Nodup := by
      rw [← hm2]
      constructor
      · intro h h'
        have := hb2i.mpr h'
        rw [h] at this
        exact absurd this (by simp)
      · intro h
        cases hb : b2
        · rfl
        · exact absurd (hb2i.mp hb) h
    have hb4' : b4 = false ↔ ¬ D.key.Nodup := by
      rw [← hm4]
      constructor
      · intro h h'
        have := hb4i.mpr h'
        rw [h] at this
        exact absurd this (by simp)
      · intro h
        cases hb : b4
        · rfl
        · exact absurd (hb4i.mp hb) h
    have hme' : me = false ↔ ¬ ∀ k ∈ D.key, (D.member k).isSome = true := by
      constructor
      · intro h h'
        have := hmei.mpr h'
        rw [h] at this
        exact absurd this (by simp)
      · intro h
        cases hb : me
        · rfl
        · exact absurd (hmei.mp hb) h
    refine ⟨n1 ++ n2 ++ n3 ++ n4 ++ n5 ++ n6, ?_, ?_, ?_⟩
    · rw [e6, e5, e4, e3, e2, e1]; simp
    · have hA := (((((a1.append a2 (fun c c' h1 h2 => by
          obtain ⟨rfl, -⟩ := h1; obtain ⟨rfl, -⟩ := h2; exact RLt.clause (by simp [Reason.slot]))).append a3
        (fun c c' h1 h2 => by
          rcases h2 with ⟨i, t, -, -, -, rfl⟩ | ⟨i, t, -, -, -, rfl⟩ <;>
            rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact RLt.clause (by simp [Reason.slot]))).append a4
        (fun c c' h1 h2 => by
          obtain ⟨rfl, -⟩ := h2
          rcases h1 with (⟨rfl, -⟩ | ⟨rfl, -⟩) | (⟨i, t, -, -, -, rfl⟩ | ⟨i, t, -, -, -, rfl⟩) <;>
            exact RLt.clause (by simp [Reason.slot]))).append a5
        (fun c c' h1 h2 => by
          obtain ⟨rfl, -⟩ := h2
          rcases h1 with ((⟨rfl, -⟩ | ⟨rfl, -⟩) | (⟨i, t, -, -, -, rfl⟩ | ⟨i, t, -, -, -, rfl⟩)) | ⟨rfl, -⟩ <;>
            exact RLt.clause (by simp [Reason.slot]))).append a6
        (fun c c' h1 h2 => by
          obtain ⟨rfl, -⟩ := h2
          rcases h1 with (((⟨rfl, -⟩ | ⟨rfl, -⟩) | (⟨i, t, -, -, -, rfl⟩ | ⟨i, t, -, -, -, rfl⟩)) | ⟨rfl, -⟩) |
            ⟨rfl, -⟩ <;> exact RLt.clause (by simp [Reason.slot])))
      refine hA.congr (fun c => ?_)
      cases c <;> simp [Program.ShapeFails, QTab, hb1', hb2', hb4', hme', hmei, List.getElem?_eq_some_iff]
    · simp only [List.length_append]
      omega

end Lemma.Link
