module
public import Proofs.Reasons.TypingSpecs
public import Proofs.Plan.MeasuresShape

/-! The loops that `definition_reasons` (`engine/src/core/plan/typing_reasons.rs`) uses: the unit names of
a table are distinct, the key has no label twice, every label of the key is a member. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem unit_names_distinct_spec (program : ir.program.Program) (d t : Usize)
    (hd : d.val < program.definitions.val.length)
    (ht : t.val < (program.definitions.val[d.val]).tables.val.length) :
    plan.typing_reasons.unit_names_distinct program d t ⦃ b => b = true ↔
      ((program.definitions.val[d.val]).tables.val[t.val].rows.val.map (·.name.val)).Nodup ⦄ := by
  unfold plan.typing_reasons.unit_names_distinct
  rw [vindex_eq _ _ hd]
  simp only [Aeneas.Std.bind_ok]
  rw [vindex_eq _ _ ht]
  simp only [Aeneas.Std.bind_ok]
  unfold plan.typing_reasons.unit_names_distinct_loop0
  have hn : (program.definitions.val[d.val]).tables.val[t.val].rows.val.length ≤ Usize.max :=
    (program.definitions.val[d.val]).tables.val[t.val].rows.property
  have h := scan_pairs0_spec
    (n := (program.definitions.val[d.val]).tables.val[t.val].rows.val.length) hn
    (fun fl i => plan.typing_reasons.unit_names_distinct_loop0.body program.definitions d t
      (alloc.vec.Vec.len (program.definitions.val[d.val]).tables.val[t.val].rows) fl i)
    (fun i j => plan.typing_reasons.unit_names_distinct_loop0_loop0 program.definitions d t
      (alloc.vec.Vec.len (program.definitions.val[d.val]).tables.val[t.val].rows) true i j)
    (Q := fun i k => ((program.definitions.val[d.val]).tables.val[t.val].rows.val.map
        (·.name.val))[i]? ≠
      ((program.definitions.val[d.val]).tables.val[t.val].rows.val.map (·.name.val))[k]?)
    ?_ ?_ true
  · refine spec_mono h ?_
    intro r hr
    rw [hr, List.nodup_iff_getElem?_ne_getElem?]
    simp
  · intro fl i hi
    unfold plan.typing_reasons.unit_names_distinct_loop0.body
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
    unfold plan.typing_reasons.unit_names_distinct_loop0_loop0
    have hi' : i.val < (program.definitions.val[d.val]).tables.val[t.val].rows.val.length := hi
    have h2 := scan_all_spec hn
      (fun fl k => plan.typing_reasons.unit_names_distinct_loop0_loop0.body program.definitions d t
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
      unfold plan.typing_reasons.unit_names_distinct_loop0_loop0.body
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


theorem key_distinct_spec (program : ir.program.Program) (d : Usize)
    (hd : d.val < program.definitions.val.length) :
    plan.typing_reasons.key_distinct program d ⦃ b => b = true ↔
      ((program.definitions.val[d.val]).key.val.map (·.val)).Nodup ⦄ := by
  unfold plan.typing_reasons.key_distinct
  rw [vindex_eq _ _ hd]
  simp only [Aeneas.Std.bind_ok]
  unfold plan.typing_reasons.key_distinct_loop0
  set key := (program.definitions.val[d.val]).key with hkey
  have hn : key.val.length ≤ Usize.max := key.property
  have h := scan_pairs0_spec (n := key.val.length) hn
    (fun fl i => plan.typing_reasons.key_distinct_loop0.body key fl i)
    (fun i j => plan.typing_reasons.key_distinct_loop0_loop0 key true i j)
    (Q := fun i k => (key.val.map (·.val))[i]? ≠ (key.val.map (·.val))[k]?)
    ?_ ?_ true
  · refine spec_mono h ?_
    intro r hr
    rw [hr, List.nodup_iff_getElem?_ne_getElem?]
    simp
  · intro fl i hi
    unfold plan.typing_reasons.key_distinct_loop0.body
    cases fl
    · simp
    · by_cases hlt : i.val < key.val.length
      · have hlt' : i < alloc.vec.Vec.len key := by simpa [UScalar.lt_equiv] using hlt
        simp [hlt, hlt']
      · have hlt' : ¬ i < alloc.vec.Vec.len key := by simpa [UScalar.lt_equiv] using hlt
        simp [hlt, hlt']
  · intro i j hi hj
    unfold plan.typing_reasons.key_distinct_loop0_loop0
    have hi' : i.val < key.val.length := hi
    have h2 := scan_all_spec hn
      (fun fl k => plan.typing_reasons.key_distinct_loop0_loop0.body key i fl k)
      (fun k => do
        let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) key i
        let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) key k
        ok (i2 != i3))
      (P := fun k => (key.val.map (·.val))[i.val]? ≠ (key.val.map (·.val))[k]?)
      ?_ ?_ true j (by omega)
    · refine spec_mono h2 ?_
      intro r hr
      rw [hr]
      simp
    · intro fl k hk
      unfold plan.typing_reasons.key_distinct_loop0_loop0.body
      cases fl
      · simp
      · by_cases hlt : k.val < key.val.length
        · have hlt' : k < alloc.vec.Vec.len key := by simpa [UScalar.lt_equiv] using hlt
          simp [hlt, hlt']
        · have hlt' : ¬ k < alloc.vec.Vec.len key := by simpa [UScalar.lt_equiv] using hlt
          simp [hlt, hlt']
    · intro k hk
      rw [vindex_eq _ _ hi', vindex_eq _ _ hk]
      simp only [Aeneas.Std.bind_ok, spec_ok]
      rw [usize_bne]
      simp [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hk]

theorem key_members_exist_spec {nodes : List ir.program.Node} {dr : ir.program.Definition}
    {D : Definition} (hD : DefRep nodes dr D) :
    plan.typing_reasons.key_members_exist_loop dr true 0#usize ⦃ b => b = true ↔
      ∀ k ∈ D.key, (D.member k).isSome = true ⦄ := by
  unfold plan.typing_reasons.key_members_exist_loop
  have hkey : List.Forall₂ NatRep dr.key.val D.key := hD.2.1
  have hlen : dr.key.val.length = D.key.length := hkey.length_eq
  have hmax : dr.key.val.length ≤ Usize.max := dr.key.property
  have h := scan_all_spec (n := dr.key.val.length) hmax
    (fun fl i => plan.typing_reasons.key_members_exist_loop.body dr fl i)
    (fun i => do
      let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) dr.key i
      let o ← plan.measures.find_member dr i2
      ok (core.option.Option.is_some o))
    (P := fun i => ∀ x, D.key[i]? = some x → (D.member x).isSome = true) ?_ ?_ true 0#usize
    (by simp)
  · refine spec_mono h ?_
    intro r hr
    rw [hr]
    constructor
    · rintro ⟨-, h⟩ k hk
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
      exact h i (Nat.zero_le _) (by omega) _ (List.getElem?_eq_getElem hi)
    · intro h
      exact ⟨rfl, fun j _ _ x hx => h x (List.mem_of_getElem? hx)⟩
  · intro fl i hi
    unfold plan.typing_reasons.key_members_exist_loop.body
    cases fl
    · simp
    · by_cases hlt : i.val < dr.key.val.length
      · have hlt' : i < alloc.vec.Vec.len dr.key := by simpa [UScalar.lt_equiv] using hlt
        simp [hlt, hlt']
      · have hlt' : ¬ i < alloc.vec.Vec.len dr.key := by simpa [UScalar.lt_equiv] using hlt
        simp [hlt, hlt']
  · intro i hi
    have hlt : i.val < dr.key.val.length := hi
    step as ⟨i2, hi2⟩
    obtain ⟨b, hb, hbR⟩ := meas_forall₂_getElem?' hkey i.val i2
      (by rw [List.getElem?_eq_getElem hlt, hi2])
    have hi2v : i2.val = b := hbR.1
    step with (find_member_rep hD i2) as ⟨o, ho⟩
    have hs : (core.option.Option.is_some o = true) ↔ (D.member b).isSome = true := by
      cases o with
      | none =>
        rw [hi2v] at ho
        simp [core.option.Option.is_some, ho]
      | some k =>
        obtain ⟨mr, md, -, h2, -⟩ := ho
        rw [hi2v] at h2
        simp [core.option.Option.is_some, h2]
    have hs2 : o.isSome = true ↔ (D.member b).isSome = true := hs
    refine Iff.trans hs2 ?_
    constructor
    · intro h x hx
      rw [hb] at hx
      cases hx
      exact h
    · intro h
      exact h b hb

end Lemma.Link.Meas
