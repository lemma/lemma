module
public import Proofs.Plan.MeasuresShapeScan

/-! The loops of `distinct_labels`, `distinct_tables` and `table_ok` of
`engine/src/core/plan/measures.rs` (package PM-A): no label, no measure, no unit name twice. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem usize_bne (a b : Usize) : (a != b) = true ↔ a.val ≠ b.val := by
  simp only [bne_iff_ne, ne_eq]
  exact not_congr ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

theorem distinct_labels_spec (d : ir.program.Definition) :
    plan.measures.distinct_labels d ⦃ b =>
      b = true ↔ (d.members.val.map (·.label.val)).Nodup ⦄ := by
  unfold plan.measures.distinct_labels plan.measures.distinct_labels_loop0
  have hn : d.members.val.length ≤ Usize.max := d.members.property
  have h := scan_pairs0_spec (n := d.members.val.length) hn
    (fun fl i => plan.measures.distinct_labels_loop0.body d fl i)
    (fun i j => plan.measures.distinct_labels_loop0_loop0 d.members true i j)
    (Q := fun i k => (d.members.val.map (·.label.val))[i]? ≠ (d.members.val.map (·.label.val))[k]?)
    ?_ ?_ true
  · refine spec_mono h ?_
    intro r hr
    rw [hr, List.nodup_iff_getElem?_ne_getElem?]
    simp
  · intro fl i hi
    unfold plan.measures.distinct_labels_loop0.body
    cases fl
    · simp
    · by_cases hlt : i.val < d.members.val.length
      · have hlt' : i < alloc.vec.Vec.len d.members := by simpa [UScalar.lt_equiv] using hlt
        simp [hlt, hlt']
      · have hlt' : ¬ i < alloc.vec.Vec.len d.members := by simpa [UScalar.lt_equiv] using hlt
        simp [hlt, hlt']
  · intro i j hi hj
    unfold plan.measures.distinct_labels_loop0_loop0
    have hi' : i.val < d.members.val.length := hi
    have h2 := scan_all_spec hn
      (fun fl k => plan.measures.distinct_labels_loop0_loop0.body d.members i fl k)
      (fun k => do
        let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Member)
          d.members i
        let m1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Member)
          d.members k
        ok (m.label != m1.label))
      (P := fun k => (d.members.val.map (·.label.val))[i.val]? ≠ (d.members.val.map (·.label.val))[k]?)
      ?_ ?_ true j (by omega)
    · refine spec_mono h2 ?_
      intro r hr
      rw [hr]
      simp
    · intro fl k hk
      unfold plan.measures.distinct_labels_loop0_loop0.body
      cases fl
      · simp
      · by_cases hlt : k.val < d.members.val.length
        · have hlt' : k < alloc.vec.Vec.len d.members := by simpa [UScalar.lt_equiv] using hlt
          simp [hlt, hlt']
        · have hlt' : ¬ k < alloc.vec.Vec.len d.members := by simpa [UScalar.lt_equiv] using hlt
          simp [hlt, hlt']
    · intro k hk
      rw [vindex_eq _ _ hi', vindex_eq _ _ hk]
      simp only [Aeneas.Std.bind_ok, spec_ok]
      rw [usize_bne]
      simp [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hk]

theorem distinct_tables_spec (d : ir.program.Definition) :
    plan.measures.distinct_tables d ⦃ b =>
      b = true ↔ (d.tables.val.map (·.measure.val)).Nodup ⦄ := by
  unfold plan.measures.distinct_tables plan.measures.distinct_tables_loop0
  have hn : d.tables.val.length ≤ Usize.max := d.tables.property
  have h := scan_pairs0_spec (n := d.tables.val.length) hn
    (fun fl i => plan.measures.distinct_tables_loop0.body d fl i)
    (fun i j => plan.measures.distinct_tables_loop0_loop0 d.tables true i j)
    (Q := fun i k => (d.tables.val.map (·.measure.val))[i]? ≠ (d.tables.val.map (·.measure.val))[k]?)
    ?_ ?_ true
  · refine spec_mono h ?_
    intro r hr
    rw [hr, List.nodup_iff_getElem?_ne_getElem?]
    simp
  · intro fl i hi
    unfold plan.measures.distinct_tables_loop0.body
    cases fl
    · simp
    · by_cases hlt : i.val < d.tables.val.length
      · have hlt' : i < alloc.vec.Vec.len d.tables := by simpa [UScalar.lt_equiv] using hlt
        simp [hlt, hlt']
      · have hlt' : ¬ i < alloc.vec.Vec.len d.tables := by simpa [UScalar.lt_equiv] using hlt
        simp [hlt, hlt']
  · intro i j hi hj
    unfold plan.measures.distinct_tables_loop0_loop0
    have hi' : i.val < d.tables.val.length := hi
    have h2 := scan_all_spec hn
      (fun fl k => plan.measures.distinct_tables_loop0_loop0.body d.tables i fl k)
      (fun k => do
        let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Table)
          d.tables i
        let m1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Table)
          d.tables k
        ok (m.measure != m1.measure))
      (P := fun k => (d.tables.val.map (·.measure.val))[i.val]? ≠ (d.tables.val.map (·.measure.val))[k]?)
      ?_ ?_ true j (by omega)
    · refine spec_mono h2 ?_
      intro r hr
      rw [hr]
      simp
    · intro fl k hk
      unfold plan.measures.distinct_tables_loop0_loop0.body
      cases fl
      · simp
      · by_cases hlt : k.val < d.tables.val.length
        · have hlt' : k < alloc.vec.Vec.len d.tables := by simpa [UScalar.lt_equiv] using hlt
          simp [hlt, hlt']
        · have hlt' : ¬ k < alloc.vec.Vec.len d.tables := by simpa [UScalar.lt_equiv] using hlt
          simp [hlt, hlt']
    · intro k hk
      rw [vindex_eq _ _ hi', vindex_eq _ _ hk]
      simp only [Aeneas.Std.bind_ok, spec_ok]
      rw [usize_bne]
      simp [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hk]

/-- The table `t` of the definition `d` is of a measure of the program and its unit names are
distinct. -/
theorem table_ok_spec (program : ir.program.Program) (d t : Usize)
    (hd : d.val < program.definitions.val.length)
    (ht : t.val < (program.definitions.val[d.val]).tables.val.length) :
    plan.measures.table_ok program d t ⦃ b => b = true ↔
      ((program.definitions.val[d.val]).tables.val[t.val].measure.val < program.measures.val.length ∧
        ((program.definitions.val[d.val]).tables.val[t.val].rows.val.map (·.name.val)).Nodup) ⦄ := by
  unfold plan.measures.table_ok
  rw [vindex_eq _ _ hd]
  simp only [Aeneas.Std.bind_ok]
  rw [vindex_eq _ _ ht]
  simp only [Aeneas.Std.bind_ok]
  unfold plan.measures.table_ok_loop0
  have hn : (program.definitions.val[d.val]).tables.val[t.val].rows.val.length ≤ Usize.max :=
    (program.definitions.val[d.val]).tables.val[t.val].rows.property
  have h := scan_pairs0_spec
    (n := (program.definitions.val[d.val]).tables.val[t.val].rows.val.length) hn
    (fun fl i => plan.measures.table_ok_loop0.body program.definitions d t
      (alloc.vec.Vec.len (program.definitions.val[d.val]).tables.val[t.val].rows) fl i)
    (fun i j => plan.measures.table_ok_loop0_loop0 program.definitions d t true
      (alloc.vec.Vec.len (program.definitions.val[d.val]).tables.val[t.val].rows) i j)
    (Q := fun i k => ((program.definitions.val[d.val]).tables.val[t.val].rows.val.map
        (·.name.val))[i]? ≠
      ((program.definitions.val[d.val]).tables.val[t.val].rows.val.map (·.name.val))[k]?)
    ?_ ?_ (decide ((program.definitions.val[d.val]).tables.val[t.val].measure <
      alloc.vec.Vec.len program.measures))
  · refine spec_mono h ?_
    intro r hr
    rw [hr, List.nodup_iff_getElem?_ne_getElem?]
    simp [UScalar.lt_equiv]
  · intro fl i hi
    unfold plan.measures.table_ok_loop0.body
    cases fl
    · simp
    · by_cases hlt : i.val < (program.definitions.val[d.val]).tables.val[t.val].rows.val.length
      · have hlt' : i < alloc.vec.Vec.len (program.definitions.val[d.val]).tables.val[t.val].rows := by
          simpa [UScalar.lt_equiv] using hlt
        simp [hlt, hlt']
      · have hlt' : ¬ i < alloc.vec.Vec.len (program.definitions.val[d.val]).tables.val[t.val].rows := by
          simpa [UScalar.lt_equiv] using hlt
        simp [hlt, hlt']
  · intro i j hi hj
    unfold plan.measures.table_ok_loop0_loop0
    have hi' : i.val < (program.definitions.val[d.val]).tables.val[t.val].rows.val.length := hi
    have h2 := scan_all_spec hn
      (fun fl k => plan.measures.table_ok_loop0_loop0.body program.definitions d t
        (alloc.vec.Vec.len (program.definitions.val[d.val]).tables.val[t.val].rows) i fl k)
      (fun k => do
        let d1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Definition)
          program.definitions d
        let t1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Table)
          d1.tables t
        let ur ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.UnitRow)
          t1.rows i
        let t2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Table)
          d1.tables t
        let ur1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.UnitRow)
          t2.rows k
        ok (ur.name != ur1.name))
      (P := fun k => ((program.definitions.val[d.val]).tables.val[t.val].rows.val.map
          (·.name.val))[i.val]? ≠
        ((program.definitions.val[d.val]).tables.val[t.val].rows.val.map (·.name.val))[k]?)
      ?_ ?_ true j (by omega)
    · refine spec_mono h2 ?_
      intro r hr
      rw [hr]
      simp
    · intro fl k hk
      unfold plan.measures.table_ok_loop0_loop0.body
      cases fl
      · simp
      · by_cases hlt : k.val < (program.definitions.val[d.val]).tables.val[t.val].rows.val.length
        · have hlt' : k < alloc.vec.Vec.len (program.definitions.val[d.val]).tables.val[t.val].rows := by
            simpa [UScalar.lt_equiv] using hlt
          simp [hlt, hlt']
        · have hlt' : ¬ k < alloc.vec.Vec.len (program.definitions.val[d.val]).tables.val[t.val].rows := by
            simpa [UScalar.lt_equiv] using hlt
          simp [hlt, hlt']
    · intro k hk
      rw [vindex_eq _ _ hd]
      simp only [Aeneas.Std.bind_ok]
      rw [vindex_eq _ _ ht]
      simp only [Aeneas.Std.bind_ok]
      rw [vindex_eq _ _ hi', vindex_eq _ _ hk]
      simp only [Aeneas.Std.bind_ok, spec_ok]
      rw [usize_bne]
      simp [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hk]

end Lemma.Link.Meas
