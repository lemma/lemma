module
public import Proofs.Reasons.TypingShapePush

/-! The loop of `table_reasons`: a reason for each table of a measure that the program has not, and
for each table with a unit name twice. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

/-- The reasons of the tables before the index `b`. -/
def QTab (P : Program) (D : Definition) (b : Nat) (c : Reason) : Prop :=
  (∃ i t, i < b ∧ D.tables[i]? = some t ∧ ¬ t.measure < P.measures.length ∧
      c = .tableMeasureOutOfRange i) ∨
  (∃ i t, i < b ∧ D.tables[i]? = some t ∧ ¬ (t.rows.map (·.name)).Nodup ∧
      c = .duplicateUnitName i)

theorem table_reasons_spec (rp : ir.program.Program) (P : Program) (hprog : ProgramRep rp P)
    (d : Usize) (D : Definition) (dr : ir.program.Definition)
    (hd : d.val < rp.definitions.val.length) (hdr : rp.definitions.val[d.val] = dr)
    (hDR : DefRep rp.exprs.nodes.val dr D) (F : Reason → Prop) (hF : ∀ c, ¬ F c)
    (hnl : D.tables.length < nameLimit) (out : alloc.vec.Vec plan.reports.Report)
    (hroom : out.val.length + 2 * D.tables.length < Usize.max) :
    Spec' (SC.delivered (plan.typing_reasons.table_reasons SC.directReports rp d ((),out))) (fun r =>
      ∃ new, r.val = out.val ++ new ∧
        TyAre SlotLt (plan.reports.Spot.Definition d) F new (QTab P D D.tables.length) ∧
        new.length ≤ 2 * D.tables.length) := by
  have hTl : dr.tables.val.length = D.tables.length := hDR.2.2.length_eq
  have hmlen : rp.measures.val.length = P.measures.length := hprog.2.1.length_eq
  unfold plan.typing_reasons.table_reasons plan.typing_reasons.table_reasons_loop
  apply SC.delivered_spec.mpr
  apply loop_spec' (measure := fun (q : Unit × alloc.vec.Vec plan.reports.Report × Usize) =>
      dr.tables.val.length - q.2.2.val)
    (inv := fun (q : Unit × alloc.vec.Vec plan.reports.Report × Usize) => q.2.2.val ≤ D.tables.length ∧ ∃ new, q.2.1.val = out.val ++ new ∧
      TyAre SlotLt (plan.reports.Spot.Definition d) F new (QTab P D q.2.2.val) ∧ new.length ≤ 2 * q.2.2.val)
    (post := SC.Delivered (fun (r : alloc.vec.Vec plan.reports.Report) => ∃ new, r.val = out.val ++ new ∧
        TyAre SlotLt (plan.reports.Spot.Definition d) F new (QTab P D D.tables.length) ∧
        new.length ≤ 2 * D.tables.length))
  · rintro ⟨⟨⟩, o1, t⟩ ⟨ht, new, ho, ha, hl⟩
    simp only at ht ho ha hl ⊢
    unfold plan.typing_reasons.table_reasons_loop.body
    rw [Meas.vindex_eq _ _ hd, hdr]
    simp only [Aeneas.Std.bind_ok]
    by_cases hlt : t.val < D.tables.length
    · have hlt1 : t < alloc.vec.Vec.len dr.tables := by
        rw [vec_len_lt]; omega
      simp only [hlt1, ↓reduceIte]
      have hlt2 : t.val < dr.tables.val.length := by omega
      rw [Meas.vindex_eq _ _ hlt2]
      simp only [Aeneas.Std.bind_ok]
      obtain ⟨tb, htb, hrep⟩ := Tt_F2_get' hDR.2.2 t.val _
        (List.getElem?_eq_getElem hlt2)
      have hmeas : dr.tables.val[t.val].measure.val = tb.measure := hrep.1.1
      have hnames : (dr.tables.val[t.val].rows.val.map (·.name.val)) = tb.rows.map (·.name) :=
        Meas.forall₂_map_eq _ _ hrep.2 (fun a b hab => hab.1.1)
      have hroom1 : o1.val.length < Usize.max := by
        rw [ho]; simp only [List.length_append]; omega
      obtain ⟨o2, n2, h2, e2, a2, l2⟩ := push_when (R := SlotLt) (plan.reports.Spot.Definition d) F
        (decide (dr.tables.val[t.val].measure ≥ alloc.vec.Vec.len rp.measures))
        (plan.reports.Reason.TableMeasureOutOfRange t) (.tableMeasureOutOfRange t.val)
        ⟨rfl, by omega⟩ (hF _) o1 hroom1
      simp only [decide_eq_true_eq] at h2 a2
      simp only [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.report,
        Std.bind_assoc,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      rw [SC.report_then]
      rw [h2]
      simp only [Aeneas.Std.bind_ok]
      have hroom2 : o2.val.length < Usize.max := by
        rw [e2, ho]; simp only [List.length_append]; omega
      have hd2 : d.val < rp.definitions.val.length := hd
      have hs := Meas.unit_names_distinct_spec rp d t hd (by rw [hdr]; exact hlt2)
      obtain ⟨b, hb, hbi⟩ := Lemma.Proofs.spec_imp_exists hs
      rw [hb]
      simp only [Aeneas.Std.bind_ok]
      obtain ⟨o3, n3, h3, e3, a3, l3⟩ := push_unless (R := SlotLt) (plan.reports.Spot.Definition d) F b
        (plan.reports.Reason.DuplicateUnitName t) (.duplicateUnitName t.val)
        ⟨rfl, by omega⟩ (hF _) o2 hroom2
      rw [← ite_not (b = true), SC.report_then, ite_not]
      rw [h3]
      simp only [Aeneas.Std.bind_ok]
      simp only [hdr, hnames] at hbi
      have hge : ((dr.tables.val[t.val]).measure ≥ alloc.vec.Vec.len rp.measures) ↔
          ¬ tb.measure < P.measures.length := by
        have h1 : (alloc.vec.Vec.len rp.measures).val = rp.measures.val.length :=
          alloc.vec.Vec.len_val rp.measures
        rw [ge_iff_le, UScalar.le_equiv, h1, hmeas]
        omega
      sstep t2 ht2
      have ht2v : t2.val = t.val + 1 := by scalar_tac
      refine Spec'.of_ok ?_
      show (t2.val ≤ D.tables.length ∧ ∃ new', o3.val = out.val ++ new' ∧
        TyAre SlotLt (plan.reports.Spot.Definition d) F new' (QTab P D t2.val) ∧
          new'.length ≤ 2 * t2.val) ∧ dr.tables.val.length - t2.val < dr.tables.val.length - t.val
      refine ⟨⟨by omega, new ++ n2 ++ n3, ?_, ?_, ?_⟩, by omega⟩
      · rw [e3, e2, ho]; simp
      · have hA := (ha.append a2 (fun c c' h1 h2 => by
          obtain ⟨rfl, -⟩ := h2
          obtain ⟨i1, t1, hi1, -, -, rfl⟩ | ⟨i1, t1, hi1, -, -, rfl⟩ := h1 <;>
            exact .inr ⟨rfl, .inr ⟨rfl, .inl (.sibling [] hi1)⟩⟩)).append a3 (fun c c' h1 h2 => by
          obtain ⟨rfl, -⟩ := h2
          rcases h1 with (⟨i1, t1, hi1, -, -, rfl⟩ | ⟨i1, t1, hi1, -, -, rfl⟩) | ⟨rfl, -⟩
          · exact .inr ⟨rfl, .inr ⟨rfl, .inl (.sibling [] hi1)⟩⟩
          · exact .inr ⟨rfl, .inr ⟨rfl, .inl (.sibling [] hi1)⟩⟩
          · exact .inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, by simp [Reason.slot]⟩⟩⟩)
        refine hA.congr (fun c => ?_)
        simp only [QTab, ht2v]
        constructor
        · rintro (((⟨i, t1, hi, h1, h2, h3⟩ | ⟨i, t1, hi, h1, h2, h3⟩) | hq) | hq)
          · exact Or.inl ⟨i, t1, by omega, h1, h2, h3⟩
          · exact Or.inr ⟨i, t1, by omega, h1, h2, h3⟩
          · exact Or.inl ⟨t.val, tb, by omega, htb, hge.mp hq.2, hq.1⟩
          · refine Or.inr ⟨t.val, tb, by omega, htb, ?_, hq.1⟩
            intro hn
            have := hbi.mpr hn
            simp_all
        · rintro (⟨i, t1, hi, h1, h2, h3⟩ | ⟨i, t1, hi, h1, h2, h3⟩)
          · by_cases hit : i < t.val
            · exact Or.inl (Or.inl (Or.inl ⟨i, t1, hit, h1, h2, h3⟩))
            · have : i = t.val := by omega
              subst this
              rw [htb] at h1
              have e1 := Option.some.inj h1
              subst e1
              exact Or.inl (Or.inr ⟨h3, hge.mpr h2⟩)
          · by_cases hit : i < t.val
            · exact Or.inl (Or.inl (Or.inr ⟨i, t1, hit, h1, h2, h3⟩))
            · have : i = t.val := by omega
              subst this
              rw [htb] at h1
              have e1 := Option.some.inj h1
              subst e1
              refine Or.inr ⟨h3, ?_⟩
              cases hb' : b
              · rfl
              · exact absurd (hbi.mp hb') h2
      · rw [ht2v]
        simp only [List.length_append]
        omega
    · have hlt' : ¬ t < alloc.vec.Vec.len dr.tables := by
        rw [vec_len_lt]; omega
      simp only [hlt', ↓reduceIte]
      have htv : t.val = D.tables.length := by omega
      refine Spec'.of_ok ⟨new, ho, ?_, by omega⟩
      rw [← htv]
      exact ha
  · refine ⟨by simp, [], by simp, ?_, by simp⟩
    exact (TyAre.nil _ F).congr (fun c => by simp [QTab])

end Lemma.Link
