module
public import Proofs.Plan.MeasuresOk2

/-! `shares` (`engine/src/core/plan/measures.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem mo_share_rows {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (d e m t : Usize) (rd : ir.program.Definition) (D E : Definition)
    (hrd : rp.definitions.val[d.val]? = some rd) (hD : P.definitions[d.val]? = some D)
    (hE : P.definitions[e.val]? = some E)
    (rt : ir.program.Table) (T : Table)
    (hrt : rd.tables.val[t.val]? = some rt) (hrep : TableRep rp.exprs.nodes.val rt T) :
    plan.measures.shares_loop0_loop0 rp.exprs rp.definitions rp.measures rp.root m d e
      false t 0#usize ⦃ b => b = true ↔
        ∃ R ∈ T.rows, ∃ q, D.constSize m.val R.name = some q ∧ E.constSize m.val R.name = some q ⦄ := by
  have hn : rt.rows.val.length ≤ Usize.max := rt.rows.property
  have hscan := scan_any_spec (n := rt.rows.val.length) hn
    (fun found i => plan.measures.shares_loop0_loop0.body rp.exprs rp.definitions
      rp.measures rp.root m d e t found i)
    (fun r => do
      let t2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Table) rd.tables t
      let ur ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.UnitRow) t2.rows r
      plan.measures.same_const_size rp d e m ur.name)
    (P := fun r => ∃ R, T.rows[r]? = some R ∧
      ∃ q, D.constSize m.val R.name = some q ∧ E.constSize m.val R.name = some q) ?_ ?_ false 0#usize
    (by simp)
  · refine spec_mono hscan ?_
    intro r hr
    rw [hr]
    simp only [Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨j, -, hj, R, hR, hq⟩
      exact ⟨R, List.mem_of_getElem? hR, hq⟩
    · rintro ⟨R, hR, hq⟩
      obtain ⟨j, hj, hjR⟩ := List.getElem_of_mem hR
      have hrl : rt.rows.val.length = T.rows.length := hrep.2.length_eq
      exact ⟨j, by simp, by omega, R, by rw [List.getElem?_eq_getElem hj, hjR], hq⟩
  · intro found i hi
    unfold plan.measures.shares_loop0_loop0.body
    cases found with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Lemma.Link.vec_at d hrd]
      simp only [bind_ok]
      rw [Lemma.Link.vec_at t hrt]
      simp only [bind_ok]
      by_cases hlt : i.val < rt.rows.val.length
      · have : i < alloc.vec.Vec.len rt.rows := by scalar_tac
        simp only [this, hlt, ↓reduceIte, Std.bind_assoc]
      · have : ¬ i < alloc.vec.Vec.len rt.rows := by scalar_tac
        simp only [this, hlt, ↓reduceIte]
  · intro i hi
    have hrl : rt.rows.val.length = T.rows.length := hrep.2.length_eq
    obtain ⟨rr, R, hrr, hR, hrow⟩ : ∃ rr R, rt.rows.val[i.val]? = some rr ∧ T.rows[i.val]? = some R ∧
        UnitRowRep rp.exprs.nodes.val rr R := by
      have hf := hrep.2
      rw [List.forall₂_iff_get] at hf
      obtain ⟨hl, hr⟩ := hf
      exact ⟨rt.rows.val[i.val], T.rows[i.val], by simp, by simp [hl ▸ hi], by simpa using hr i.val hi (by omega)⟩
    rw [Lemma.Link.vec_at t hrt]
    simp only [bind_ok]
    rw [Lemma.Link.vec_at i hrr]
    simp only [bind_ok]
    have hnm : rr.name.val = R.name := hrow.1.1
    refine spec_mono (same_const_size_spec rp P h d e m rr.name D E hD hE) ?_
    intro b hb
    rw [hb, hnm]
    constructor
    · exact fun hq => ⟨R, hR, hq⟩
    · rintro ⟨R', hR', hq⟩
      rw [hR] at hR'
      have := Option.some.inj hR'
      subst this
      exact hq

theorem mo_shares_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (m d e : Usize) (D E : Definition) (hD : P.definitions[d.val]? = some D)
    (hE : P.definitions[e.val]? = some E) :
    plan.measures.shares rp m d e ⦃ b => b = true ↔ P.Shares m.val d.val e.val ⦄ := by
  have hdl : d.val < P.definitions.length := (List.getElem?_eq_some_iff.mp hD).1
  obtain ⟨rd, D', hrd, hD', hdef⟩ := mo_def h hdl
  have : D' = D := by rw [hD] at hD'; exact (Option.some.inj hD').symm
  subst this
  have hn : rd.tables.val.length ≤ Usize.max := rd.tables.property
  unfold plan.measures.shares plan.measures.shares_loop0
  have hscan := scan_any_spec (n := rd.tables.val.length) hn
    (fun found i => plan.measures.shares_loop0.body rp m d e found i)
    (fun t => do
      let t1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Table) rd.tables t
      if t1.measure = m then
        plan.measures.shares_loop0_loop0 rp.exprs rp.definitions rp.measures rp.root m d e
          false t 0#usize
      else ok false)
    (P := fun t => ∃ T, D'.tables[t]? = some T ∧ T.measure = m.val ∧
      ∃ R ∈ T.rows, ∃ q, D'.constSize m.val R.name = some q ∧ E.constSize m.val R.name = some q)
    ?_ ?_ false 0#usize (by simp)
  · refine spec_mono hscan ?_
    intro r hr
    rw [hr]
    simp only [Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨j, -, hj, T, hT, hm, R, hR, q, hq⟩
      exact ⟨D', E, R.name, q, hD, hE, hq⟩
    · rintro ⟨D1, E1, u, q, hD1, hE1, hq1, hq2⟩
      rw [hD] at hD1; rw [hE] at hE1
      have h1 := Option.some.inj hD1; have h2 := Option.some.inj hE1
      subst h1; subst h2
      obtain ⟨T, hT, hm, R, hR, hRu⟩ := mo_const_size_row hq1
      obtain ⟨j, hj, hjT⟩ := List.getElem_of_mem hT
      have := mo_tables_len hdef
      refine ⟨j, by simp, by omega, T, by rw [List.getElem?_eq_getElem hj, hjT], hm, R, hR, q, ?_, ?_⟩
      · rw [hRu]; exact hq1
      · rw [hRu]; exact hq2
  · intro found i hi
    unfold plan.measures.shares_loop0.body
    cases found with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Lemma.Link.vec_at d hrd]
      simp only [bind_ok]
      by_cases hlt : i.val < rd.tables.val.length
      · have hl2 : i < alloc.vec.Vec.len rd.tables := by scalar_tac
        simp only [hl2, hlt, ↓reduceIte]
        obtain ⟨rt, hrt⟩ : ∃ rt, rd.tables.val[i.val]? = some rt :=
          ⟨rd.tables.val[i.val], List.getElem?_eq_getElem hlt⟩
        rw [Lemma.Link.vec_at i hrt]
        simp only [bind_ok]
        by_cases hmm : rt.measure = m
        · simp only [hmm, ↓reduceIte]
        · simp only [hmm, ↓reduceIte, bind_ok]
      · have hl2 : ¬ i < alloc.vec.Vec.len rd.tables := by scalar_tac
        simp only [hl2, hlt, ↓reduceIte]
  · intro i hi
    obtain ⟨rt, T, hrt, hT, hrep⟩ := mo_table hdef (t := i.val)
      (by have := mo_tables_len hdef; omega)
    rw [Lemma.Link.vec_at i hrt]
    simp only [bind_ok]
    by_cases hmm : rt.measure = m
    · simp only [hmm, ↓reduceIte]
      refine spec_mono (mo_share_rows h d e m i rd D' E hrd hD hE rt T hrt hrep) ?_
      intro b hb
      rw [hb]
      have hmeas : T.measure = m.val := by rw [← hrep.1.1, hmm]
      constructor
      · rintro ⟨R, hR, hq⟩; exact ⟨T, hT, hmeas, R, hR, hq⟩
      · rintro ⟨T', hT', -, R, hR, hq⟩
        rw [hT] at hT'
        have := Option.some.inj hT'
        subst this
        exact ⟨R, hR, hq⟩
    · simp only [hmm, ↓reduceIte, spec_ok]
      constructor
      · intro hh; simp at hh
      · rintro ⟨T', hT', hm', -⟩
        rw [hT] at hT'
        have := Option.some.inj hT'
        subst this
        exact absurd (UScalar.eq_of_val_eq (by rw [hrep.1.1, hm'])) hmm

end Lemma.Link.Meas
