module
public import Proofs.Reasons.TypingSizeOuter
public import Proofs.Plan.PremisesFactor
public import Proofs.Plan.PremisesSizeTy
public import Proofs.Reasons.ScopeRows

/-! The loops of the size spot over the rows: `rows_fit`, `size_mismatch`, `size_not_factor_form`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

theorem rows_forall_iff {D : Definition} {rows : Slice (Usize × Usize)} {ml ul : Nat}
    (hrows : rows.val.map (fun p => (p.1.val, p.2.val)) = rowPairsIn D ml ul)
    (Φ : Table → UnitRow → Prop) :
    (∀ t ∈ D.tables, t.measure = ml → ∀ r ∈ t.rows, r.name = ul → Φ t r) ↔
      ∀ k, k < rows.val.length → ∀ (i1 i2 : Usize) (t : Table) (r : UnitRow),
        rows.val[k]? = some (i1, i2) → D.tables[i1.val]? = some t → t.rows[i2.val]? = some r →
        Φ t r := by
  have h := rows_exists_iff hrows (fun t r => ¬ Φ t r)
  constructor
  · intro hall k hk i1 i2 t r hkr ht hr
    by_contra hn
    obtain ⟨-, hm, hn'⟩ : True ∧ t.measure = ml ∧ r.name = ul := by
      have hmem : (i1.val, i2.val) ∈ rowPairsIn D ml ul := by
        rw [← hrows]
        exact List.mem_map.mpr ⟨(i1, i2), List.mem_of_getElem? hkr, rfl⟩
      obtain ⟨t', r', ht', hm', hr', hn''⟩ := (mem_rowPairsIn D ml ul i1.val i2.val).mp hmem
      rw [ht] at ht'; cases ht'
      rw [hr] at hr'; cases hr'
      exact ⟨trivial, hm', hn''⟩
    exact hn (hall t (List.mem_of_getElem? ht) hm r (List.mem_of_getElem? hr) hn')
  · intro hall t ht hm r hr hn
    by_contra hnot
    obtain ⟨k, hk, i1, i2, t', r', h1, h2, h3, h4⟩ := h.mp ⟨t, ht, hm, r, hr, hn, hnot⟩
    exact h4 (hall k hk i1 i2 t' r' h1 h2 h3)

/-- Every row has a property. -/
theorem rows_fold_and {rp : ir.program.Program} {rd : ir.program.Definition} {D : Definition}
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
          (acc' = true ↔ acc = true ∧ Φ t r))
    (acc0 : Bool) :
    loop (fun (q : Bool × Usize) => body q.1 q.2) (acc0, 0#usize) ⦃ r =>
      r = true ↔ acc0 = true ∧ ∀ t ∈ D.tables, t.measure = ml → ∀ r ∈ t.rows, r.name = ul →
        Φ t r ⦄ := by
  have h := and_loop rows.val.length body
    (fun k => ∀ (i1 i2 : Usize) (t : Table) (r : UnitRow),
      rows.val[k]? = some (i1, i2) → D.tables[i1.val]? = some t → t.rows[i2.val]? = some r →
        Φ t r)
    (by
      intro acc k hk
      obtain ⟨i1, i2, t, r, rt, rr, hkr, ht, hr, hm, hn, hrt, hrr, htr, hrrp⟩ := row_get hdr hrows hk
      obtain ⟨acc', k1, hb, hk1, hq⟩ := hstep acc k hk i1 i2 t r rt rr hkr ht hr hrt hrr htr hrrp hm hn
      refine ⟨acc', k1, hb, hk1, ?_⟩
      rw [hq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun j1 j2 t' r' hkr' ht' hr' => ?_⟩
        rw [hkr] at hkr'
        cases hkr'
        rw [ht] at ht'
        cases ht'
        rw [hr] at hr'
        cases hr'
        exact h2
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2 i1 i2 t r hkr ht hr⟩)
    hdone acc0
  refine spec_mono h ?_
  intro r hr
  rw [hr, rows_forall_iff hrows Φ]

/-- The evidence of the spot fits every row of its unit. -/
theorem rows_fit_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hI : PlanInputs rp ra P A) (d m u : Usize) (dl ml ul : Nat)
    (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul) {rd : ir.program.Definition}
    {D : Definition} (hD : P.definitions[dl]? = some D)
    (hrd : rp.definitions.val[d.val]? = some rd) (hdr : DefRep rp.exprs.nodes.val rd D)
    (rows : Slice (Usize × Usize))
    (hrows : rows.val.map (fun p => (p.1.val, p.2.val)) = rowPairsIn D ml ul) :
    plan.typing_reasons.rows_fit rp ra d m u rows ⦃ b =>
      b = true ↔ ∀ t ∈ D.tables, t.measure = ml → ∀ r ∈ t.rows, r.name = ul →
        Ann.Fits (A.size dl ml ul) r.size ⦄ := by
  unfold plan.typing_reasons.rows_fit plan.typing_reasons.rows_fit_loop
  have h := rows_fold_and hdr hrows
    (fun ok1 k => plan.typing_reasons.rows_fit_loop.body rp ra d m u rows ok1 k)
    (fun t r => Ann.Fits (A.size dl ml ul) r.size)
    (by
      intro acc k hk
      unfold plan.typing_reasons.rows_fit_loop.body
      have : ¬ k < Slice.len rows := fun h => hk ((slice_len_lt rows k).mp h)
      simp [this])
    (by
      intro acc k hk i1 i2 t r rt rr hkr ht hr hrt hrr htr hrrp hmm hn
      unfold plan.typing_reasons.rows_fit_loop.body
      have hlt : k < Slice.len rows := (slice_len_lt rows k).mpr hk
      simp only [hlt, ↓reduceIte, alloc.vec.Vec.index_slice_index, vec_idx d hrd, slice_at k hkr,
        bind_ok, uncurry_apply_pair, vec_idx i1 hrt, vec_idx i2 hrr]
      obtain ⟨k1, hk1, hk1v⟩ := usize_succ k rows.val.length hk (by
        have := rows.property; omega)
      rw [hk1]
      by_cases hacc : acc = true
      · simp only [hacc, ↓reduceIte]
        have hmem1 : t ∈ D.tables := List.mem_of_getElem? ht
        have hmem2 : r ∈ t.rows := List.mem_of_getElem? hr
        obtain ⟨ar, har1, har⟩ := spec_imp_exists (PremSizeAnn_rep hI.2.2.1 d m u dl D t r hd hD
          hmem1 hmem2 (by rw [hmm]; exact hm) (by rw [hn]; exact hu))
        rw [har1]
        simp only [bind_ok]
        obtain ⟨fit, hfitc, hfiti⟩ := Decide.fits_proof rp ra P A rr.size ar r.size
          (A.size dl t.measure r.name) hI (SC.hasExpr_row (List.mem_of_getElem? hD) hmem1 hmem2)
          hrrp.2 har
        rw [hfitc]
        simp only [bind_ok]
        refine ⟨fit, k1, rfl, hk1v, ?_⟩
        rw [hmm, hn] at hfiti
        simp [hfiti]
      · have hacF : acc = false := Bool.eq_false_iff.mpr hacc
        simp only [hacF, Bool.false_eq_true, ↓reduceIte, bind_ok]
        exact ⟨false, k1, rfl, hk1v, by simp⟩)
    true
  refine spec_mono h ?_
  intro r hr
  rw [hr]
  simp

/-- Some row has a size that has a type, and not the type of the sizes of the measure. -/
theorem size_mismatch_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A) (d : Usize) (dl ml ul : Nat)
    (hd : NatRep d dl) {rd : ir.program.Definition} {D : Definition}
    (hD : P.definitions[dl]? = some D) (hrd : rp.definitions.val[d.val]? = some rd)
    (hdr : DefRep rp.exprs.nodes.val rd D) (rows : Slice (Usize × Usize))
    (hrows : rows.val.map (fun p => (p.1.val, p.2.val)) = rowPairsIn D ml ul)
    (hfit : ∀ t ∈ D.tables, t.measure = ml → ∀ r ∈ t.rows, r.name = ul →
      Ann.Fits (A.size dl ml ul) r.size)
    (want : ir.syntax.Ty) (hwant : TyRep want (P.sizeTy ml)) :
    plan.typing_reasons.size_mismatch rp d want rows ⦃ b =>
      b = true ↔ ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
        (Typed.Has P ⟨dl, []⟩ r.size ∧ ¬ Typed P ⟨dl, []⟩ r.size (P.sizeTy ml)) ⦄ := by
  have hp64 : Platform64 := hI.2.2.2.2.1.1
  have hNd := tyDec_tmNeeds hp64
  have hA : Annotations.Representable P A := hI.2.2.2.2.2
  obtain ⟨typer, hnew, hdef, -, -, -⟩ := tm_new rp d
  have htyp : NatRep typer.definition dl := by rw [hdef]; exact hd
  unfold plan.typing_reasons.size_mismatch
  rw [hnew]
  simp only [bind_ok]
  unfold plan.typing_reasons.size_mismatch_loop
  have hwf0 : Scope.WF P ⟨dl, []⟩ := fun T hT => nomatch hT
  have hs0 : ScopeRep { definition := d, binders := alloc.vec.Vec.new ir.syntax.Ty } ⟨dl, []⟩ :=
    ⟨hd, by simp [alloc.vec.Vec.new]⟩
  have h := rows_fold_or hdr hrows
    (fun found k => plan.typing_reasons.size_mismatch_loop.body rp d want rows typer d
      (alloc.vec.Vec.new ir.syntax.Ty) found k)
    (fun _ r => Typed.Has P ⟨dl, []⟩ r.size ∧ ¬ Typed P ⟨dl, []⟩ r.size (P.sizeTy ml))
    (by
      intro acc k hk
      unfold plan.typing_reasons.size_mismatch_loop.body
      have : ¬ k < Slice.len rows := fun h => hk ((slice_len_lt rows k).mp h)
      simp [this])
    (by
      intro acc k hk i1 i2 t r rt rr hkr ht hr hrt hrr htr hrrp hmm hn
      unfold plan.typing_reasons.size_mismatch_loop.body
      have hlt : k < Slice.len rows := (slice_len_lt rows k).mpr hk
      simp only [hlt, ↓reduceIte, alloc.vec.Vec.index_slice_index, vec_idx d hrd, slice_at k hkr,
        bind_ok, uncurry_apply_pair, vec_idx i1 hrt, vec_idx i2 hrr]
      obtain ⟨k1, hk1, hk1v⟩ := usize_succ k rows.val.length hk (by
        have := rows.property; omega)
      have hmem1 : t ∈ D.tables := List.mem_of_getElem? ht
      have hmem2 : r ∈ t.rows := List.mem_of_getElem? hr
      have hfitr := hfit t hmem1 hmm r hmem2 hn
      have hszr : (A.size dl ml ul).size < nameLimit := by
        have := size_tree_lt hA hD hmem1 hmem2
        rw [hmm, hn] at this; exact this
      have hE : ExprRep rp.exprs.nodes.val rr.size.val r.size := hrrp.2
      obtain ⟨o, ho, hnone, hsome⟩ := least_type_none hI _ _ hwf0 hs0 hE ⟨_, hfitr, hszr⟩
        (by unfold nameLimit; simp)
      rw [ho]
      simp only [bind_ok]
      rw [hmm] at *
      cases o with
      | none =>
        have hnot : ¬ Typed.Has P ⟨dl, []⟩ r.size := hnone.mp (by simp [core.option.Option.is_none])
        simp only [bind_ok]
        rw [hk1]
        simp only [bind_ok]
        refine ⟨acc, k1, rfl, hk1v, ?_⟩
        constructor
        · intro h; exact Or.inl h
        · rintro (h | h)
          · exact h
          · exact absurd h.1 hnot
      | some have' =>
        obtain ⟨T, hTr, hLeast⟩ := hsome have' rfl
        obtain ⟨b1, hb1, hb1i⟩ := hNd.check rp ra P A typer have' want T (P.sizeTy ml) dl hI htyp
          hTr hwant
        dsimp only
        rw [hb1]
        simp only [bind_ok]
        rw [hk1]
        have hcheck : Typing.check P dl T (P.sizeTy ml) ↔ Typed P ⟨dl, []⟩ r.size (P.sizeTy ml) :=
          (Typing.typed_iff_check hwf0 hLeast).symm
        by_cases hb : b1 = true
        · simp only [hb, ↓reduceIte, bind_ok]
          refine ⟨acc, k1, rfl, hk1v, ?_⟩
          constructor
          · intro h; exact Or.inl h
          · rintro (h | ⟨-, h⟩)
            · exact h
            · exact absurd (hcheck.mp (hb1i.mp hb)) h
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, bind_ok]
          refine ⟨true, k1, rfl, hk1v, ?_⟩
          constructor
          · intro _; exact Or.inr ⟨⟨T, hLeast.1⟩, fun h => hb (hb1i.mpr (hcheck.mpr h))⟩
          · intro _; rfl)
    false
  refine spec_mono h ?_
  intro r hr
  rw [hr]
  simp

/-- Some row has a size that is not a combination of the units of the factors `fs`. -/
theorem size_not_combination_spec {rp : ir.program.Program} (hW : WfProgram rp) (d : Usize)
    {rd : ir.program.Definition} {D : Definition} (hrd : rp.definitions.val[d.val]? = some rd)
    (hdr : DefRep rp.exprs.nodes.val rd D) (fsR : Slice (Usize × I64)) (fsL : List (Nat × Int))
    (hfs : List.Forall₂ (fun (p : Usize × I64) (q : Nat × Int) => NatRep p.1 q.1 ∧ IntRep p.2 q.2)
      fsR.val fsL)
    (rows : Slice (Usize × Usize)) {ml ul : Nat}
    (hrows : rows.val.map (fun p => (p.1.val, p.2.val)) = rowPairsIn D ml ul) :
    plan.typing_reasons.size_not_combination rp d fsR rows ⦃ b =>
      b = true ↔ ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
        ¬ Program.FactorSize fsL r.size ⦄ := by
  unfold plan.typing_reasons.size_not_combination plan.typing_reasons.size_not_combination_loop
  have h := rows_fold_or hdr hrows
    (fun found k => plan.typing_reasons.size_not_combination_loop.body rp d fsR rows found k)
    (fun _ r => ¬ Program.FactorSize fsL r.size)
    (by
      intro acc k hk
      unfold plan.typing_reasons.size_not_combination_loop.body
      have : ¬ k < Slice.len rows := fun h => hk ((slice_len_lt rows k).mp h)
      simp [this])
    (by
      intro acc k hk i1 i2 t r rt rr hkr ht hr hrt hrr htr hrrp hmm hn
      unfold plan.typing_reasons.size_not_combination_loop.body
      have hlt : k < Slice.len rows := (slice_len_lt rows k).mpr hk
      simp only [hlt, ↓reduceIte, alloc.vec.Vec.index_slice_index, vec_idx d hrd, slice_at k hkr,
        bind_ok, uncurry_apply_pair, vec_idx i1 hrt, vec_idx i2 hrr]
      obtain ⟨b, hb, hbi⟩ := PremSpec_ok (PremFactorSize_spec rp hW.1.1 fsR rr.size
        (PremNode_of_rep hrrp.2))
      rw [hb]
      simp only [bind_ok]
      have hl := PremFactorSize_lean fsR fsL hfs hrrp.2
      exact or_tail rows.val.length b acc k hk rows.property _ (by
        rw [hbi, hl]; exact not_not.symm))
    false
  refine spec_mono h ?_
  intro r hr
  rw [hr]
  simp

/-- `size_not_factor_form`. -/
theorem size_not_factor_form_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A) (d m : Usize) (ml : Nat)
    (hm : NatRep m ml) {rd : ir.program.Definition} {D : Definition}
    (hrd : rp.definitions.val[d.val]? = some rd) (hdr : DefRep rp.exprs.nodes.val rd D)
    (rows : Slice (Usize × Usize)) {ul : Nat}
    (hrows : rows.val.map (fun p => (p.1.val, p.2.val)) = rowPairsIn D ml ul) :
    plan.typing_reasons.size_not_factor_form rp d m rows ⦃ b =>
      b = true ↔ ∃ fs, P.measures[ml]? = some (.derived fs) ∧ ∃ t ∈ D.tables, t.measure = ml ∧
        ∃ r ∈ t.rows, r.name = ul ∧ ¬ Program.FactorSize fs r.size ⦄ := by
  have hlen : rp.measures.val.length = P.measures.length := hI.1.2.1.length_eq
  unfold plan.typing_reasons.size_not_factor_form
  by_cases hlt : m < alloc.vec.Vec.len rp.measures
  · simp only [hlt, ↓reduceIte]
    have hlt' : m.val < rp.measures.val.length := (vec_len_lt _ m).mp hlt
    have hget : rp.measures.val[m.val]? = some rp.measures.val[m.val] := List.getElem?_eq_getElem hlt'
    obtain ⟨md, hmd, hmdr⟩ := forall₂_getElem? hI.1.2.1 hget
    rw [hm.1] at hmd
    rw [vecIndexOk _ _ hget]
    simp only [bind_ok]
    cases hmdv : rp.measures.val[m.val] with
    | Own =>
      rw [hmdv] at hmdr
      cases md with
      | own =>
        refine (spec_ok false).mpr ?_
        simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        intro fs hfs
        rw [hmd] at hfs; simp at hfs
      | derived _ => simp [MeasureDeclRep] at hmdr
    | Derived fs =>
      rw [hmdv] at hmdr
      cases md with
      | own => simp [MeasureDeclRep] at hmdr
      | derived fl =>
        refine spec_mono (size_not_combination_spec hI.2.1 d hrd hdr (alloc.vec.Vec.deref fs) fl
          (by rw [deref_val]; exact hmdr) rows hrows) ?_
        intro b hb
        rw [hb]
        constructor
        · intro h; exact ⟨fl, hmd, h⟩
        · rintro ⟨fs', hfs', h⟩
          rw [hmd] at hfs'
          have := Option.some.inj hfs'
          injection this with h1
          subst h1
          exact h
  · simp only [hlt, ↓reduceIte]
    have hlt' : ¬ m.val < rp.measures.val.length := fun h => hlt ((vec_len_lt _ m).mpr h)
    have hno : P.measures[ml]? = none := by
      apply List.getElem?_eq_none
      rw [hm.1] at hlt'; omega
    refine (spec_ok false).mpr ?_
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro fs hfs
    rw [hno] at hfs; simp at hfs

end Lemma.Link
