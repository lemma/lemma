module
public import Proofs.Reasons.ScopeExpr
public import Proofs.Reasons.ScopeCount
public import Proofs.Plan.PremisesBasic
public import Proofs.Reasons.SizeBound

/-! The rows of the tables of a spot of a size: `sizes_fit` and `size_reasons_of` of
`engine/src/core/plan/scope_reasons.rs`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.SC

open Classical

/-- The annotation of a member that `member_ann` finds stands for that of the Lean, at a member of the
program. -/
theorem member_ann_rep {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : PlanInputs rp ra P A) {dl : Nat} {D : Definition}
    (hD : P.definitions[dl]? = some D) {m : MemberDecl} (hm : m ∈ D.members) (d l : Usize)
    (hd : d.val = dl) (hl : l.val = m.label) :
    plan.member_ann ra d l ⦃ r => AnnRefRep ra r (A.member dl m.label) ⦄ := by
  have h1 := (hin.2.2.1 dl D hD).1 m hm
  refine spec_mono (PremMemberAnn_spec ra d l) ?_
  intro r hr
  unfold TreeRep at h1
  revert hr
  rw [hd, hl]
  rcases hroot : memberRoot ra dl m.label with _ | u
  · rw [hroot] at h1
    intro hr; subst hr; exact h1
  · rw [hroot] at h1
    intro hr; subst hr; exact h1

/-- The annotation of the size of a unit that `size_ann` finds stands for that of the Lean, at a unit
of the program. -/
theorem size_ann_rep {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : PlanInputs rp ra P A) {dl : Nat} {D : Definition}
    (hD : P.definitions[dl]? = some D) {t : Table} (ht : t ∈ D.tables) {r : UnitRow}
    (hr : r ∈ t.rows) (d m u : Usize) (hd : d.val = dl) (hm : m.val = t.measure)
    (hu : u.val = r.name) :
    plan.size_ann ra d m u ⦃ x => AnnRefRep ra x (A.size dl t.measure r.name) ⦄ := by
  have h1 := ((hin.2.2.1 dl D hD).2 t ht r hr).1
  refine spec_mono (PremSizeAnn_spec ra d m u) ?_
  intro x hx
  unfold TreeRep at h1
  revert hx
  rw [hd, hm, hu]
  rcases hroot : sizeRoot ra dl t.measure r.name with _ | v
  · rw [hroot] at h1
    intro hx; subst hx; exact h1
  · rw [hroot] at h1
    intro hx; subst hx; exact h1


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
    (ann : plan.AnnRef) (a0 : Ann) (hA : (∃ rw ∈ tb.rows, rw.name = ul) → AnnRefRep ra ann a0)
    (ok1 : Bool) (r0 : Usize) (hr0 : r0.val ≤ tb.rows.length) :
    plan.scope_reasons.sizes_fit_loop0_loop0 rp.exprs rp.definitions rp.measures rp.root ra d u ann
      ok1 t r0 ⦃ r =>
      r = true ↔ ok1 = true ∧ ∀ j, r0.val ≤ j → ∀ rw, tb.rows[j]? = some rw → rw.name = ul →
        Ann.Fits a0 rw.size ⦄ := by
  unfold plan.scope_reasons.sizes_fit_loop0_loop0
  have hlen : rt.rows.val.length = tb.rows.length := hrep.2.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => tb.rows.length - q.2.val)
    (inv := fun q => r0.val ≤ q.2.val ∧ q.2.val ≤ tb.rows.length ∧
      (q.1 = true ↔ ok1 = true ∧ ∀ j, r0.val ≤ j → j < q.2.val → ∀ rw, tb.rows[j]? = some rw →
        rw.name = ul → Ann.Fits a0 rw.size))
  · rintro ⟨okq, r⟩ ⟨hr1, hr2, hiff⟩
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
      refine spec_bind (Pₘ := fun ok2 : Bool =>
        ok2 = true ↔ okq = true ∧ (rr.name = u → Ann.Fits a0 rw.size)) ?_ ?_
      · by_cases hname : rr.name = u
        · simp only [hname, ↓reduceIte]
          obtain ⟨b, hb, hbiff⟩ := Decide.fits_proof rp ra P A rr.size ann rw.size a0 hin hHE
            hrow.2 (hA ⟨rw, hrmem, hnm.mp hname⟩)
          have hb' : plan.scope.fits { exprs := rp.exprs, definitions := rp.definitions, measures := rp.measures, root := rp.root } ra rr.size ann = ok b := hb
          rw [hb']
          simp only [bind_ok]
          cases hbb : b
          · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
            have hnf : ¬ Ann.Fits a0 rw.size := fun h => by simpa [hbb] using hbiff.mpr h
            simp [hnf]
          · simp only [↓reduceIte, spec_ok]
            have hf : Ann.Fits a0 rw.size := hbiff.mp (by rw [hbb])
            simp [hf]
        · simp only [hname, ↓reduceIte, spec_ok]
          simp
      · intro ok2 hok2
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
      simp only [hlt', ↓reduceIte, spec_ok]
      rw [hiff]
      have hrl : r.val = tb.rows.length := by omega
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun j hj1 rw' hrw' hnm' => h2 j hj1 ?_ rw' hrw' hnm'⟩
        rw [hrl]; exact (List.getElem?_eq_some_iff.mp hrw').1
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun j hj1 hj2 rw' hrw' hnm' => h2 j hj1 rw' hrw' hnm'⟩
  · refine ⟨le_refl _, hr0, ?_⟩
    simp only
    constructor
    · intro h; exact ⟨h, fun j hj1 hj2 => absurd hj2 (by omega)⟩
    · rintro ⟨h, -⟩; exact h


/-- The loop over the tables of `sizes_fit`. -/
theorem sizes_fit_tables_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A) (d m u : Usize) (ml ul : Nat)
    (hm : NatRep m ml) (hu : NatRep u ul) (rd : ir.program.Definition)
    (hrd : rp.definitions.val[d.val]? = some rd) (D : Definition) (hD : D ∈ P.definitions)
    (hdr : DefRep rp.exprs.nodes.val rd D) (ann : plan.AnnRef) (a0 : Ann)
    (hA : (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul) → AnnRefRep ra ann a0)
    (ok1 : Bool) (t0 : Usize) (ht0 : t0.val ≤ D.tables.length) :
    plan.scope_reasons.sizes_fit_loop0 rp ra d m u ann ok1 t0 ⦃ r =>
      r = true ↔ ok1 = true ∧ ∀ i, t0.val ≤ i → ∀ tb, D.tables[i]? = some tb → tb.measure = ml →
        ∀ rw ∈ tb.rows, rw.name = ul → Ann.Fits a0 rw.size ⦄ := by
  unfold plan.scope_reasons.sizes_fit_loop0
  have hlen : rd.tables.val.length = D.tables.length := hdr.2.2.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => D.tables.length - q.2.val)
    (inv := fun q => t0.val ≤ q.2.val ∧ q.2.val ≤ D.tables.length ∧
      (q.1 = true ↔ ok1 = true ∧ ∀ i, t0.val ≤ i → i < q.2.val → ∀ tb, D.tables[i]? = some tb →
        tb.measure = ml → ∀ rw ∈ tb.rows, rw.name = ul → Ann.Fits a0 rw.size))
  · rintro ⟨okq, t⟩ ⟨ht1, ht2, hiff⟩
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
        step with sizes_fit_rows_spec hin d u t ul hu rd hrd D hD tb htmem rt hrt hrep ann a0
          (fun h => hA ⟨tb, htmem, hmeq.mp hmm, h⟩) okq 0#usize (by simp) as ⟨ok2, hok2⟩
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
  · refine ⟨le_refl _, ht0, ?_⟩
    constructor
    · intro h; exact ⟨h, fun i hi1 hi2 => absurd hi2 (by simp only at hi2; omega)⟩
    · rintro ⟨h, -⟩; exact h


theorem sizes_fit_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : PlanInputs rp ra P A) (d m u : Usize) (dl ml ul : Nat)
    (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul) (D : Definition)
    (hDl : P.definitions[dl]? = some D) :
    plan.scope_reasons.sizes_fit rp ra (d, m, u) ⦃ r =>
      r = true ↔ ∀ tb ∈ D.tables, tb.measure = ml → ∀ rw ∈ tb.rows, rw.name = ul →
        Ann.Fits (A.size dl ml ul) rw.size ⦄ := by
  unfold plan.scope_reasons.sizes_fit
  obtain ⟨rd, hrd, hdr⟩ := forall₂_getElem?' hin.1.1 hDl
  have hrd' : rp.definitions.val[d.val]? = some rd := by rw [hd.1]; exact hrd
  have hDmem : D ∈ P.definitions := List.mem_of_getElem? hDl
  have hmain : ∀ ann : plan.AnnRef,
      ((∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul) →
        AnnRefRep ra ann (A.size dl ml ul)) →
      plan.scope_reasons.sizes_fit_loop0 rp ra d m u ann true 0#usize ⦃ r =>
        r = true ↔ ∀ tb ∈ D.tables, tb.measure = ml → ∀ rw ∈ tb.rows, rw.name = ul →
          Ann.Fits (A.size dl ml ul) rw.size ⦄ := by
    intro ann hA
    refine spec_mono (sizes_fit_tables_spec hin d m u ml ul hm hu rd hrd' D hDmem hdr ann
      (A.size dl ml ul) hA true 0#usize (by simp)) ?_
    intro r hr
    rw [hr]
    constructor
    · rintro ⟨-, h⟩ tb htb hmt rw' hrw' hn
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp htb
      exact h i (by simp) tb hi hmt rw' hrw' hn
    · intro h
      exact ⟨rfl, fun i _ tb hi hmt rw' hrw' hn => h tb (List.mem_of_getElem? hi) hmt rw' hrw' hn⟩
  by_cases hex : ∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul
  · obtain ⟨tb, htb, hmt, rw', hrw', hn⟩ := hex
    step with size_ann_rep hin hDl htb hrw' d m u hd.1 (by rw [hm.1, hmt]) (by rw [hu.1, hn])
      as ⟨ann, hann⟩
    rw [hmt, hn] at hann
    exact hmain ann (fun _ => hann)
  · step with PremSizeAnn_spec ra d m u as ⟨ann, hann⟩
    exact hmain ann (fun h => absurd h hex)

end Lemma.Link.SC
