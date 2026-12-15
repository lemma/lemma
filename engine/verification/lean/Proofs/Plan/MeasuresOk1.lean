module
public import Proofs.Plan.MeasuresDimSpec
public import Proofs.Plan.MeasuresLookupSpec

/-! Package PM-D: the tables of the definitions that hold a measure (`holders`), and the constant
units (`has_constant_unit`, `defines_constant_unit`) of `engine/src/core/plan/measures.rs`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem mo_defs_len {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P) :
    rp.definitions.val.length = P.definitions.length := h.1.length_eq

theorem mo_def {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P) {d : Nat}
    (hd : d < P.definitions.length) :
    ∃ rd D, rp.definitions.val[d]? = some rd ∧ P.definitions[d]? = some D ∧
      DefRep rp.exprs.nodes.val rd D := by
  have hf := h.1
  rw [List.forall₂_iff_get] at hf
  obtain ⟨hl, hr⟩ := hf
  have hlt : d < rp.definitions.val.length := by omega
  exact ⟨rp.definitions.val[d], P.definitions[d], by simp, by simp, by simpa using hr d hlt hd⟩

theorem mo_tables_len {nodes : List ir.program.Node} {rd : ir.program.Definition} {D : Definition}
    (h : DefRep nodes rd D) : rd.tables.val.length = D.tables.length := h.2.2.length_eq

theorem mo_table {nodes : List ir.program.Node} {rd : ir.program.Definition} {D : Definition}
    (h : DefRep nodes rd D) {t : Nat} (ht : t < D.tables.length) :
    ∃ rt T, rd.tables.val[t]? = some rt ∧ D.tables[t]? = some T ∧ TableRep nodes rt T := by
  have hf := h.2.2
  rw [List.forall₂_iff_get] at hf
  obtain ⟨hl, hr⟩ := hf
  have hlt : t < rd.tables.val.length := by omega
  exact ⟨rd.tables.val[t], D.tables[t], by simp, by simp, by simpa using hr t hlt ht⟩

theorem mo_held_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P) (m d : Usize)
    (hd : d.val < P.definitions.length) :
    plan.measures.holders_loop0_loop0 rp.definitions m d false 0#usize ⦃ b =>
      b = true ↔ d.val ∈ P.holders m.val ⦄ := by
  obtain ⟨rd, D, hrd, hD, hdef⟩ := mo_def h hd
  have hn : rd.tables.val.length ≤ Usize.max := rd.tables.property
  have hscan := scan_any_spec (n := rd.tables.val.length) hn
    (fun found i => plan.measures.holders_loop0_loop0.body rp.definitions m d found i)
    (fun t => do
      let t1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Table) rd.tables t
      ok (decide (t1.measure = m)))
    (P := fun t => ∃ T, D.tables[t]? = some T ∧ T.measure = m.val) ?_ ?_ false 0#usize (by simp)
  · refine spec_mono hscan ?_
    intro r hr
    rw [hr]
    simp only [Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨j, -, hj, T, hT, hm⟩
      exact ⟨D, hD, T, List.mem_of_getElem? hT, hm⟩
    · rintro ⟨D', hD', T, hT, hm⟩
      have : D' = D := by rw [hD] at hD'; exact (Option.some.inj hD').symm
      subst this
      obtain ⟨j, hj, hjT⟩ := List.getElem_of_mem hT
      refine ⟨j, by simp, ?_, T, by rw [List.getElem?_eq_getElem hj, hjT], hm⟩
      have := mo_tables_len hdef
      omega
  · intro found i hi
    unfold plan.measures.holders_loop0_loop0.body
    cases found with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [mvec_at d hrd]
      simp only [bind_ok]
      by_cases hlt : i.val < rd.tables.val.length
      · have : i < alloc.vec.Vec.len rd.tables := by scalar_tac
        simp only [this, hlt, ↓reduceIte]
        simp
      · have : ¬ i < alloc.vec.Vec.len rd.tables := by scalar_tac
        simp only [this, hlt, ↓reduceIte]
  · intro i hi
    obtain ⟨rt, T, hrt, hT, hrep⟩ := mo_table hdef (t := i.val) (by have := mo_tables_len hdef; omega)
    rw [mvec_at i hrt]
    simp only [bind_ok, spec_ok]
    constructor
    · intro hb
      refine ⟨T, hT, ?_⟩
      have := hrep.1.1
      simp only [decide_eq_true_eq] at hb
      have := congrArg UScalar.val hb
      omega
    · rintro ⟨T', hT', hm⟩
      rw [hT] at hT'
      have : T' = T := (Option.some.inj hT').symm
      subst this
      simp only [decide_eq_true_eq]
      have := hrep.1.1
      exact UScalar.eq_of_val_eq (by omega)

theorem mo_holders_lt {P : Program} {m d : Nat} (h : d ∈ P.holders m) : d < P.definitions.length := by
  obtain ⟨D, hD, -⟩ := h
  exact (List.getElem?_eq_some_iff.mp hD).1

theorem holders_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P) (m : Usize) :
    plan.measures.holders rp m ⦃ v => (v.val.map (·.val)).Pairwise (· < ·) ∧
      ∀ d, d ∈ v.val.map (·.val) ↔ d ∈ P.holders m.val ⦄ := by
  unfold plan.measures.holders plan.measures.holders_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => P.definitions.length - q.2.val)
    (inv := fun q => q.2.val ≤ P.definitions.length ∧ (q.1.val.map (·.val)).Pairwise (· < ·) ∧
      ∀ d, d ∈ q.1.val.map (·.val) ↔ d < q.2.val ∧ d ∈ P.holders m.val)
  · rintro ⟨out, d⟩ ⟨hd, hs, hmem⟩
    simp only at hd hs hmem
    dsimp only
    unfold plan.measures.holders_loop0.body
    by_cases hlt : d.val < P.definitions.length
    · have hl2 : d < alloc.vec.Vec.len rp.definitions := by
        have := mo_defs_len h; scalar_tac
      simp only [hl2, ↓reduceIte]
      step with mo_held_spec h m d hlt as ⟨held, hh⟩
      have hlen : out.val.length ≤ d.val := by
        have := nd_len (l := out.val) (n := d.val) ?_ ?_
        · exact this
        · exact hs.nodup
        · intro x hx
          have := (hmem x.val).mp (List.mem_map.mpr ⟨x, hx, rfl⟩)
          exact this.1
      by_cases hht : held = true
      · simp only [hht, ↓reduceIte]
        step as ⟨out', ho⟩
        step as ⟨d', hd'⟩
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [ho]
          simp only [List.map_append, List.map_cons, List.map_nil]
          rw [List.pairwise_append]
          refine ⟨hs, by simp, ?_⟩
          intro a ha b hb
          simp only [List.mem_singleton] at hb
          subst hb
          exact ((hmem a).mp ha).1
        · intro x
          rw [ho, hd']
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
          constructor
          · rintro (hx | rfl)
            · have := (hmem x).mp hx; exact ⟨by omega, this.2⟩
            · exact ⟨by omega, hh.mp hht⟩
          · rintro ⟨hx1, hx2⟩
            by_cases hxd : x = d.val
            · exact Or.inr hxd
            · exact Or.inl ((hmem x).mpr ⟨by omega, hx2⟩)
      · simp only [hht, Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨d', hd'⟩
        refine ⟨by omega, hs, ?_, by omega⟩
        intro x
        rw [hd']
        have hnh : d.val ∉ P.holders m.val := fun hx => hht (hh.mpr hx)
        constructor
        · intro hx; have := (hmem x).mp hx; exact ⟨by omega, this.2⟩
        · rintro ⟨hx1, hx2⟩
          have : x ≠ d.val := fun hxd => hnh (hxd ▸ hx2)
          exact (hmem x).mpr ⟨by omega, hx2⟩
    · have hl2 : ¬ d < alloc.vec.Vec.len rp.definitions := by
        have := mo_defs_len h; scalar_tac
      simp only [hl2, ↓reduceIte, spec_ok]
      refine ⟨hs, ?_⟩
      intro x
      rw [hmem x]
      constructor
      · intro hx; exact hx.2
      · intro hx; exact ⟨by have := mo_holders_lt hx; omega, hx⟩
  · refine ⟨by simp, by simp [alloc.vec.Vec.new], ?_⟩
    intro x; simp [alloc.vec.Vec.new]

end Lemma.Link.Meas
