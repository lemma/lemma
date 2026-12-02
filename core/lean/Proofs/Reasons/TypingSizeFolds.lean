module
public import Proofs.Reasons.TypingSizeRows

/-! The access to the rows of the spot by the index pairs, and the loops over them. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

/-- The row of the pair at the index `k` of the rows, in the Lean and in the Rust. -/
theorem row_get {rp : ir.program.Program} {rd : ir.program.Definition} {D : Definition}
    {rows : Slice (Usize × Usize)} {ml ul : Nat} (hdr : DefRep rp.exprs.nodes.val rd D)
    (hrows : rows.val.map (fun p => (p.1.val, p.2.val)) = rowPairsIn D ml ul) {k : Nat}
    (hk : k < rows.val.length) :
    ∃ (i1 i2 : Usize) (t : Table) (r : UnitRow) (rt : ir.program.Table) (rr : ir.program.UnitRow),
      rows.val[k]? = some (i1, i2) ∧ D.tables[i1.val]? = some t ∧ t.rows[i2.val]? = some r ∧
      t.measure = ml ∧ r.name = ul ∧ rd.tables.val[i1.val]? = some rt ∧
      rt.rows.val[i2.val]? = some rr ∧ TableRep rp.exprs.nodes.val rt t ∧
      UnitRowRep rp.exprs.nodes.val rr r := by
  obtain ⟨p, hp⟩ : ∃ p, rows.val[k]? = some p := ⟨rows.val[k], List.getElem?_eq_getElem hk⟩
  have hmem : (p.1.val, p.2.val) ∈ rowPairsIn D ml ul := by
    rw [← hrows]
    exact List.mem_map.mpr ⟨p, List.mem_of_getElem? hp, rfl⟩
  obtain ⟨t, r, ht, hm, hr, hn⟩ := (mem_rowPairsIn D ml ul p.1.val p.2.val).mp hmem
  obtain ⟨rt, hrt, htr⟩ := PremTable_of_rep hdr ht
  obtain ⟨rr, hrr, hrrp⟩ := PremRow_of_rep htr hr
  exact ⟨p.1, p.2, t, r, rt, rr, hp, ht, hr, hm, hn, hrt, hrr, htr, hrrp⟩

/-- Some row of the spot has a property: some index of the rows of the Rust does. -/
theorem rows_exists_iff {D : Definition} {rows : Slice (Usize × Usize)} {ml ul : Nat}
    (hrows : rows.val.map (fun p => (p.1.val, p.2.val)) = rowPairsIn D ml ul)
    (Φ : Table → UnitRow → Prop) :
    (∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧ Φ t r) ↔
      ∃ k, k < rows.val.length ∧ ∃ (i1 i2 : Usize) (t : Table) (r : UnitRow),
        rows.val[k]? = some (i1, i2) ∧ D.tables[i1.val]? = some t ∧ t.rows[i2.val]? = some r ∧
        Φ t r := by
  constructor
  · rintro ⟨t, ht, hm, r, hr, hn, hΦ⟩
    obtain ⟨ti, hti⟩ := List.mem_iff_getElem?.mp ht
    obtain ⟨ri, hri⟩ := List.mem_iff_getElem?.mp hr
    have hmem : (ti, ri) ∈ rowPairsIn D ml ul := (mem_rowPairsIn D ml ul ti ri).mpr
      ⟨t, r, hti, hm, hri, hn⟩
    rw [← hrows] at hmem
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    simp only [Prod.mk.injEq] at hpe
    refine ⟨k, (List.getElem?_eq_some_iff.mp hk).1, p.1, p.2, t, r, hk, ?_, ?_, hΦ⟩
    · rw [hpe.1]; exact hti
    · rw [hpe.2]; exact hri
  · rintro ⟨k, hk, i1, i2, t, r, hkr, ht, hr, hΦ⟩
    have hmem : (i1.val, i2.val) ∈ rowPairsIn D ml ul := by
      rw [← hrows]
      exact List.mem_map.mpr ⟨(i1, i2), List.mem_of_getElem? hkr, rfl⟩
    obtain ⟨t', r', ht', hm', hr', hn'⟩ := (mem_rowPairsIn D ml ul i1.val i2.val).mp hmem
    rw [ht] at ht'
    cases ht'
    rw [hr] at hr'
    cases hr'
    exact ⟨t, List.mem_of_getElem? ht, hm', r, List.mem_of_getElem? hr, hn', hΦ⟩

/-- A loop over the rows that decides each row by a function of the row. -/
theorem rows_fold_or {rp : ir.program.Program} {rd : ir.program.Definition} {D : Definition}
    {rows : Slice (Usize × Usize)} {ml ul : Nat} (hdr : DefRep rp.exprs.nodes.val rd D)
    (hrows : rows.val.map (fun p => (p.1.val, p.2.val)) = rowPairsIn D ml ul)
    (body : Bool → Usize → Result (ControlFlow (Bool × Usize) Bool))
    (Φ : Table → UnitRow → Prop)
    (hdone : ∀ (acc : Bool) (k : Usize), ¬ k.val < rows.val.length → body acc k = ok (done acc))
    (hstep : ∀ (acc : Bool) (k : Usize), k.val < rows.val.length →
      ∀ (i1 i2 : Usize) (t : Table) (r : UnitRow) (rt : ir.program.Table) (rr : ir.program.UnitRow),
        rows.val[k.val]? = some (i1, i2) → D.tables[i1.val]? = some t → t.rows[i2.val]? = some r →
        rd.tables.val[i1.val]? = some rt → rt.rows.val[i2.val]? = some rr →
        TableRep rp.exprs.nodes.val rt t → UnitRowRep rp.exprs.nodes.val rr r →
        t.measure = ml → r.name = ul →
        ∃ acc' k1, body acc k = ok (cont (acc', k1)) ∧ k1.val = k.val + 1 ∧
          (acc' = true ↔ acc = true ∨ Φ t r))
    (acc0 : Bool) :
    loop (fun (q : Bool × Usize) => body q.1 q.2) (acc0, 0#usize) ⦃ r =>
      r = true ↔ acc0 = true ∨ ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
        Φ t r ⦄ := by
  have h := or_loop rows.val.length body
    (fun k => ∃ (i1 i2 : Usize) (t : Table) (r : UnitRow),
      rows.val[k]? = some (i1, i2) ∧ D.tables[i1.val]? = some t ∧ t.rows[i2.val]? = some r ∧
        Φ t r)
    (by
      intro acc k hk
      obtain ⟨i1, i2, t, r, rt, rr, hkr, ht, hr, hm, hn, hrt, hrr, htr, hrrp⟩ := row_get hdr hrows hk
      obtain ⟨acc', k1, hb, hk1, hq⟩ := hstep acc k hk i1 i2 t r rt rr hkr ht hr hrt hrr htr hrrp hm hn
      refine ⟨acc', k1, hb, hk1, ?_⟩
      rw [hq]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨i1, i2, t, r, hkr, ht, hr, h⟩
      · rintro (h | ⟨j1, j2, t', r', hkr', ht', hr', h⟩)
        · exact Or.inl h
        · rw [hkr] at hkr'
          cases hkr'
          rw [ht] at ht'
          cases ht'
          rw [hr] at hr'
          cases hr'
          exact Or.inr h)
    hdone acc0
  refine spec_mono h ?_
  intro r hr
  rw [hr]
  rw [rows_exists_iff hrows Φ]

end Lemma.Link
