module
public import Proofs.Reasons.ScopeExpr
public import Proofs.Reasons.ScopeCount
public import Proofs.Plan.AnnotationRoots
public import Proofs.Plan.ScopeShape

/-! The rows of the tables of a spot of a size: `sizes_fit` and `size_reasons_of` of
`engine/src/core/plan/scope_reasons.rs`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.SC

open Classical

theorem hasExpr_row {P : Program} {D : Definition} (hD : D ∈ P.definitions) {t : Table}
    (ht : t ∈ D.tables) {r : UnitRow} (hr : r ∈ t.rows) : P.HasExpr r.size :=
  ⟨D, hD, Or.inr ⟨t, ht, r, hr, Or.inl Relation.ReflTransGen.refl⟩⟩

/-- The loop over the rows of one table of `sizes_fit`. -/
theorem sizes_fit_rows_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A) (d u t : Usize) (ul : Nat)
    (hu : NatRep u ul) (rd : ir.program.Definition) (hrd : rp.definitions.val[d.val]? = some rd)
    (D : Definition) (hD : D ∈ P.definitions)
    (tb : Table) (htb : tb ∈ D.tables) (rt : ir.program.Table)
    (hrt : rd.tables.val[t.val]? = some rt) (hrep : TableRep rp.exprs.nodes.val rt tb)
    {dl ml : Nat} {sh : plan.Shared} (indexes : ReportIndexes rp ra P A sh)
    (hd : NatRep d dl) (hDl : P.definitions[dl]? = some D) (hdr : DefRep rp.exprs.nodes.val rd D)
    (ht : D.tables[t.val]? = some tb) (hmt : tb.measure = ml)
    (ok1 : Bool) (r0 : Usize) (hr0 : r0.val ≤ tb.rows.length) :
    plan.scope_reasons.sizes_fit_loop0_loop0 rp.exprs rp.definitions rp.measures rp.root ra sh d u
      ok1 t r0 ⦃ r =>
      r.1 = sh ∧ (r.2 = true ↔ ok1 = true ∧ ∀ j, r0.val ≤ j → ∀ rw, tb.rows[j]? = some rw → rw.name = ul →
        Ann.Fits (A.size dl ml ul) rw.size) ⦄ := by
  unfold plan.scope_reasons.sizes_fit_loop0_loop0
  have hlen : rt.rows.val.length = tb.rows.length := hrep.2.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : plan.Shared × Bool × Usize) => tb.rows.length - q.2.2.val)
    (inv := fun q => q.1 = sh ∧ r0.val ≤ q.2.2.val ∧ q.2.2.val ≤ tb.rows.length ∧
      (q.2.1 = true ↔ ok1 = true ∧ ∀ j, r0.val ≤ j → j < q.2.2.val → ∀ rw, tb.rows[j]? = some rw →
        rw.name = ul → Ann.Fits (A.size dl ml ul) rw.size))
  · rintro ⟨sh1,okq, r⟩ ⟨rfl,hr1, hr2, hiff⟩
    simp only at hr1 hr2 hiff ⊢
    unfold plan.scope_reasons.sizes_fit_loop0_loop0.body
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    rw [vec_idx t hrt]
    simp only [bind_ok]
    by_cases hlt : r.val < tb.rows.length
    · have hlt' : r < alloc.vec.Vec.len rt.rows := (vec_len_lt rt.rows r).mpr (by omega)
      simp only [hlt', ↓reduceIte]
      obtain ⟨rw, hrw⟩ : ∃ rw, tb.rows[r.val]? = some rw := ⟨tb.rows[r.val], List.getElem?_eq_getElem hlt⟩
      obtain ⟨rr, hrr, hrow⟩ := PremRow_of_rep hrep hrw
      rw [vec_idx r hrr]
      simp only [bind_ok]
      have hrmem : rw ∈ tb.rows := List.mem_of_getElem? hrw
      have hHE := hasExpr_row hD htb hrmem
      have hnm : rr.name = u ↔ rw.name = ul := by
        constructor
        · intro h; have := hrow.1.1; have := hu.1; rw [h] at *; omega
        · intro h; apply UScalar.eq_of_val_eq; have := hrow.1.1; have := hu.1; omega
      refine spec_bind (Pₘ := fun ok2 : plan.Shared × Bool =>
        ok2.1 = sh1 ∧ (ok2.2 = true ↔ okq = true ∧ (rr.name = u → Ann.Fits (A.size dl ml ul) rw.size))) ?_ ?_
      · by_cases hname : rr.name = u
        · simp only [hname, ↓reduceIte]
          obtain ⟨walk,get,rep⟩ := definitionWalk_at indexes.walks hd hDl
          obtain ⟨occs,read,rows⟩ := rep.row hdr t r ht hrw
          rw [hmt,hnm.mp hname] at rows
          obtain ⟨b,hb,hbiff⟩ := occurrences_fit_spec hin hHE occs rows
          rw [vec_idx d get]
          simp only [bind_ok,read]
          cases okq <;> simp [hb,hbiff]
        · simp only [hname, ↓reduceIte, spec_ok]
          simp
      · rintro ⟨sh1,ok2⟩ ⟨rfl,hok2⟩
        simp only at *
        step as ⟨r1, hr1'⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [hok2, hiff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨h1, fun j hj1 hj2 rw' hrw' hnm' => ?_⟩
          by_cases hjr : j = r.val
          · subst hjr
            rw [hrw] at hrw'
            cases hrw'
            exact h3 (hnm.mpr hnm')
          · exact h2 j hj1 (by omega) rw' hrw' hnm'
        · rintro ⟨h1, h2⟩
          refine ⟨⟨h1, fun j hj1 hj2 rw' hrw' hnm' => h2 j hj1 (by omega) rw' hrw' hnm'⟩, ?_⟩
          intro hn
          exact h2 r.val hr1 (by omega) rw hrw (hnm.mp hn)
    · have hlt' : ¬ r < alloc.vec.Vec.len rt.rows := fun h => hlt (by
        have := (vec_len_lt rt.rows r).mp h; omega)
      simp only [hlt', ↓reduceIte, spec_ok, true_and]
      rw [hiff]
      have hrl : r.val = tb.rows.length := by omega
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun j hj1 rw' hrw' hnm' => h2 j hj1 ?_ rw' hrw' hnm'⟩
        rw [hrl]; exact (List.getElem?_eq_some_iff.mp hrw').1
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun j hj1 hj2 rw' hrw' hnm' => h2 j hj1 rw' hrw' hnm'⟩
  · refine ⟨rfl,le_refl _, hr0, ?_⟩
    simp only
    constructor
    · intro h; exact ⟨h, fun j hj1 hj2 => absurd hj2 (by omega)⟩
    · rintro ⟨h, -⟩; exact h


/-- The loop over the tables of `sizes_fit`. -/
theorem sizes_fit_tables_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A) (d m u : Usize) (ml ul : Nat)
    (hm : NatRep m ml) (hu : NatRep u ul) (rd : ir.program.Definition)
    (hrd : rp.definitions.val[d.val]? = some rd) (D : Definition) (hD : D ∈ P.definitions)
    (hdr : DefRep rp.exprs.nodes.val rd D) {dl : Nat} {sh : plan.Shared}
    (indexes : ReportIndexes rp ra P A sh) (hd : NatRep d dl) (hDl : P.definitions[dl]? = some D)
    (ok1 : Bool) (t0 : Usize) (ht0 : t0.val ≤ D.tables.length) :
    plan.scope_reasons.sizes_fit_loop0 rp ra sh d m u ok1 t0 ⦃ r =>
      r = true ↔ ok1 = true ∧ ∀ i, t0.val ≤ i → ∀ tb, D.tables[i]? = some tb → tb.measure = ml →
        ∀ rw ∈ tb.rows, rw.name = ul → Ann.Fits (A.size dl ml ul) rw.size ⦄ := by
  unfold plan.scope_reasons.sizes_fit_loop0
  have hlen : rd.tables.val.length = D.tables.length := hdr.2.2.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : plan.Shared × Bool × Usize) => D.tables.length - q.2.2.val)
    (inv := fun q => q.1 = sh ∧ t0.val ≤ q.2.2.val ∧ q.2.2.val ≤ D.tables.length ∧
      (q.2.1 = true ↔ ok1 = true ∧ ∀ i, t0.val ≤ i → i < q.2.2.val → ∀ tb, D.tables[i]? = some tb →
        tb.measure = ml → ∀ rw ∈ tb.rows, rw.name = ul → Ann.Fits (A.size dl ml ul) rw.size))
  · rintro ⟨sh1,okq, t⟩ ⟨rfl,ht1, ht2, hiff⟩
    simp only at ht1 ht2 hiff ⊢
    unfold plan.scope_reasons.sizes_fit_loop0.body
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    by_cases hlt : t.val < D.tables.length
    · have hlt' : t < alloc.vec.Vec.len rd.tables := (vec_len_lt rd.tables t).mpr (by omega)
      simp only [hlt', ↓reduceIte]
      obtain ⟨tb, htb⟩ : ∃ tb, D.tables[t.val]? = some tb :=
        ⟨D.tables[t.val], List.getElem?_eq_getElem hlt⟩
      obtain ⟨rt, hrt, hrep⟩ := PremTable_of_rep hdr htb
      rw [vec_idx t hrt]
      simp only [bind_ok]
      have htmem : tb ∈ D.tables := List.mem_of_getElem? htb
      have hmeq : rt.measure = m ↔ tb.measure = ml := by
        constructor
        · intro h; have := hrep.1.1; have := hm.1; rw [h] at *; omega
        · intro h; apply UScalar.eq_of_val_eq; have := hrep.1.1; have := hm.1; omega
      by_cases hmm : rt.measure = m
      · simp only [hmm, ↓reduceIte]
        step with sizes_fit_rows_spec hin d u t ul hu rd hrd D hD tb htmem rt hrt hrep
          indexes hd hDl hdr htb (hmeq.mp hmm) okq 0#usize (by simp) as ⟨current, ok2, heq, hok2⟩
        subst current
        step as ⟨t1, ht1'⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [hok2, hiff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨h1, fun i hi1 hi2 tb' htb' hm' rw' hrw' hn' => ?_⟩
          by_cases hit : i = t.val
          · subst hit
            rw [htb] at htb'
            cases htb'
            obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hrw'
            exact h3 j (by simp) rw' hj hn'
          · exact h2 i hi1 (by omega) tb' htb' hm' rw' hrw' hn'
        · rintro ⟨h1, h2⟩
          refine ⟨⟨h1, fun i hi1 hi2 tb' htb' hm' rw' hrw' hn' =>
            h2 i hi1 (by omega) tb' htb' hm' rw' hrw' hn'⟩, ?_⟩
          intro j _ rw' hrw' hn'
          exact h2 t.val ht1 (by omega) tb htb (hmeq.mp hmm) rw' (List.mem_of_getElem? hrw') hn'
      · simp only [hmm, ↓reduceIte]
        step as ⟨t1, ht1'⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [hiff]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun i hi1 hi2 tb' htb' hm' rw' hrw' hn' => ?_⟩
          by_cases hit : i = t.val
          · subst hit
            rw [htb] at htb'
            cases htb'
            exact absurd (hmeq.mpr hm') hmm
          · exact h2 i hi1 (by omega) tb' htb' hm' rw' hrw' hn'
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun i hi1 hi2 tb' htb' hm' rw' hrw' hn' => h2 i hi1 (by omega) tb' htb' hm' rw' hrw' hn'⟩
    · have hlt' : ¬ t < alloc.vec.Vec.len rd.tables := fun h => hlt (by
        have := (vec_len_lt rd.tables t).mp h; omega)
      simp only [hlt', ↓reduceIte, spec_ok]
      rw [hiff]
      have htl : t.val = D.tables.length := by omega
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun i hi1 tb' htb' hm' rw' hrw' hn' => h2 i hi1 ?_ tb' htb' hm' rw' hrw' hn'⟩
        rw [htl]; exact (List.getElem?_eq_some_iff.mp htb').1
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun i hi1 hi2 tb' htb' hm' rw' hrw' hn' => h2 i hi1 tb' htb' hm' rw' hrw' hn'⟩
  · refine ⟨rfl,le_refl _, ht0, ?_⟩
    constructor
    · intro h; exact ⟨h, fun i hi1 hi2 => absurd hi2 (by simp only at hi2; omega)⟩
    · rintro ⟨h, -⟩; exact h


/-- `size_ann`, at a spot that has a row. -/
theorem size_evidence {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : PlanInputs rp ra P A) (d m u : Usize) (dl ml ul : Nat)
    (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul) (D : Definition)
    (hDl : P.definitions[dl]? = some D) :
    plan.size_ann ra d m u ⦃ ann => (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows,
      rw.name = ul) → AnnRefRep ra ann (A.size dl ml ul) ⦄ := by
  by_cases hex : ∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul
  · obtain ⟨tb, htb, hmt, rw', hrw', hn⟩ := hex
    refine spec_mono (Lemma.Link.size_ann_rep hin.2.2.1 hin.2.2.2.2.2.1 hDl htb hrw' d m u hd.1 (by rw [hm.1, hmt])
      (by rw [hu.1, hn])) ?_
    intro ann hann _
    rw [hmt, hn] at hann
    exact hann
  · exact spec_mono (PremSizeAnn_spec ra d m u) (fun r _ h => absurd h hex)

theorem sizes_fit_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : PlanInputs rp ra P A) (d m u : Usize) (dl ml ul : Nat)
    (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul) (D : Definition)
    (hDl : P.definitions[dl]? = some D) {sh : plan.Shared} (indexes : ReportIndexes rp ra P A sh) :
    plan.scope_reasons.sizes_fit rp ra (d, m, u) sh ⦃ r =>
      r = true ↔ ∀ tb ∈ D.tables, tb.measure = ml → ∀ rw ∈ tb.rows, rw.name = ul →
        Ann.Fits (A.size dl ml ul) rw.size ⦄ := by
  unfold plan.scope_reasons.sizes_fit
  obtain ⟨rd, hrd, hdr⟩ := forall₂_getElem?' hin.1.1 hDl
  have hrd' : rp.definitions.val[d.val]? = some rd := by rw [hd.1]; exact hrd
  have hDmem : D ∈ P.definitions := List.mem_of_getElem? hDl
  refine spec_mono (sizes_fit_tables_spec hin d m u ml ul hm hu rd hrd' D hDmem hdr indexes hd hDl
    true 0#usize (by simp)) ?_
  intro r hr
  rw [hr]
  constructor
  · rintro ⟨-, h⟩ tb htb hmt rw' hrw' hn
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp htb
    exact h i (by simp) tb hi hmt rw' hrw' hn
  · intro h
    exact ⟨rfl, fun i _ tb hi hmt rw' hrw' hn => h tb (List.mem_of_getElem? hi) hmt rw' hrw' hn⟩

end Lemma.Link.SC
