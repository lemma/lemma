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
        TyAre (plan.reports.Spot.Definition d) F new (fun c => P.ShapeFails D c) ∧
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
  obtain ⟨o1, n1, h1, e1, a1, l1⟩ := push_unless (plan.reports.Spot.Definition d) F b1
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
  obtain ⟨o2, n2, h2, e2, a2, l2⟩ := push_unless (plan.reports.Spot.Definition d) F b2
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
  obtain ⟨o4, n4, h4, e4, a4, l4⟩ := push_unless (plan.reports.Spot.Definition d) F b4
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
  obtain ⟨o5, n5, h5, e5, a5, l5⟩ := push_unless (plan.reports.Spot.Definition d) F me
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
      TyAre (plan.reports.Spot.Definition d) F n6
        (fun c => (c = .keyNotPart ∧ D.key ≠ [] ∧ me = true ∧ D.keyParts = none) ∨
          (c = .keyPartRange ∧ D.key ≠ [] ∧ me = true ∧ ∃ ps, D.keyParts = some ps ∧
            ¬ ∀ p ∈ ps.dropLast, ¬ p.IsRange)) ∧ n6.length ≤ 1) ?_ ?_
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
        cases o with
        | none =>
          obtain ⟨a, ha, hq⟩ := Spec'.push o5
            (⟨plan.reports.Spot.Definition d, plan.reports.Rejection.Typing,
              plan.reports.Reason.KeyNotPart, false⟩ : plan.reports.Report)
            (by rw [e5, e4, e3, e2, e1]; simp only [List.length_append]; omega)
          simp only [plan.typing_reasons.report, Aeneas.Std.bind_ok, SC.delivered_bind, SC.delivered_value, Std.bind_pure]
          rw [ha]
          refine Spec'.of_ok ⟨_, hq, ?_, by simp⟩
          refine (TyAre.single _ F (⟨plan.reports.Spot.Definition d,
            plan.reports.Rejection.Typing, plan.reports.Reason.KeyNotPart, false⟩ :
              plan.reports.Report) .keyNotPart rfl rfl trivial ?_).congr (fun c => ?_)
          · simp only [Bool.false_eq_true, false_iff]; exact hF _
          · constructor
            · intro h; exact Or.inl ⟨h, hke, trivial, hoi⟩
            · rintro (h | ⟨-, -, -, ps, hps, -⟩)
              · exact h.1
              · rw [hoi] at hps; exact absurd hps (by simp)
        | some b4' =>
          obtain ⟨ps, hps, hR⟩ := hoi
          have hb4'i : b4' = true ↔ ∀ p ∈ ps.dropLast, ¬p.IsRange := by simpa using hR
          obtain ⟨o6, n6, h6, e6, a6, l6⟩ := push_unless (plan.reports.Spot.Definition d) F b4'
            plan.reports.Reason.KeyPartRange .keyPartRange trivial (hF _) o5
            (by rw [e5, e4, e3, e2, e1]; simp only [List.length_append]; omega)
          simp only [SC.delivered_if, SC.delivered_bind, SC.delivered_value, Std.bind_pure]
          rw [h6]
          refine Spec'.of_ok ⟨n6, e6, ?_, l6⟩
          refine a6.congr (fun c => ?_)
          have hb4f : b4' = false ↔ ¬ ∀ p ∈ ps.dropLast, ¬ p.IsRange := by
            constructor
            · intro h h'
              have := hb4'i.mpr h'
              rw [h] at this
              exact absurd this (by simp)
            · intro h
              cases hb : b4'
              · rfl
              · exact absurd (hb4'i.mp hb) h
          constructor
          · rintro ⟨h1, h2⟩
            exact Or.inr ⟨h1, hke, trivial, ps, hps, hb4f.mp h2⟩
          · rintro (⟨-, -, -, h⟩ | ⟨h1, -, -, ps', hps', h2⟩)
            · rw [hps] at h; exact absurd h (by simp)
            · have e7 : ps' = ps := by
                rw [hps] at hps'; exact (Option.some.inj hps').symm
              subst e7
              exact ⟨h1, hb4f.mpr h2⟩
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
    · have hA := (((((a1.append a2 (fun c h1 h2 => by
          obtain ⟨h1, -⟩ := h1; obtain ⟨h2, -⟩ := h2; subst h1; cases h2)).append a3
        (fun c h1 h2 => by
          rcases h2 with ⟨i, t, -, -, -, rfl⟩ | ⟨i, t, -, -, -, rfl⟩ <;>
            rcases h1 with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h)).append a4
        (fun c h1 h2 => by
          obtain ⟨h2, -⟩ := h2
          subst h2
          rcases h1 with (⟨h, -⟩ | ⟨h, -⟩) | (⟨i, t, -, -, -, h⟩ | ⟨i, t, -, -, -, h⟩) <;>
            cases h)).append a5
        (fun c h1 h2 => by
          obtain ⟨h2, -⟩ := h2
          subst h2
          rcases h1 with ((⟨h, -⟩ | ⟨h, -⟩) | (⟨i, t, -, -, -, h⟩ | ⟨i, t, -, -, -, h⟩)) | ⟨h, -⟩ <;>
            cases h)).append a6
        (fun c h1 h2 => by
          rcases h2 with ⟨h2, -⟩ | ⟨h2, -⟩ <;> subst h2 <;>
            rcases h1 with (((⟨h, -⟩ | ⟨h, -⟩) | (⟨i, t, -, -, -, h⟩ | ⟨i, t, -, -, -, h⟩)) | ⟨h, -⟩) |
              ⟨h, -⟩ <;> cases h))
      refine hA.congr (fun c => ?_)
      have hkp : ∀ ps, D.keyParts = some ps → me = true :=
        fun ps h => hmei.mpr (Meas.keyParts_members h)
      cases c with
      | keyPartRange =>
        show _ ↔ (D.key ≠ [] ∧ ∃ ps, D.keyParts = some ps ∧ ¬ ∀ p ∈ ps.dropLast, ¬ p.IsRange)
        constructor
        · rintro (((((⟨h, -⟩ | ⟨h, -⟩) | (⟨i, t, -, -, -, h⟩ | ⟨i, t, -, -, -, h⟩)) | ⟨h, -⟩) |
            ⟨h, -⟩) | (⟨h, -⟩ | ⟨-, hk, -, ps, hps, hr⟩)) <;>
            first | cases h | exact ⟨hk, ps, hps, hr⟩
        · rintro ⟨hk, ps, hps, hr⟩
          exact Or.inr (Or.inr ⟨rfl, hk, hkp ps hps, ps, hps, hr⟩)
      | _ =>
        simp [Program.ShapeFails, QTab, hb1', hb2', hb4', hme', hmei, List.getElem?_eq_some_iff]
    · simp only [List.length_append]
      omega

end Lemma.Link
