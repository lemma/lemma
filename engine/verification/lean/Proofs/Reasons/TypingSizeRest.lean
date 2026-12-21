module
public import Proofs.Reasons.TypingSizeOuter
public import Proofs.Plan.PremisesFactor
public import Proofs.Plan.PremisesSizeTy
public import Proofs.Reasons.ScopeRows

/-! The loops of the size spot over the rows: `size_mismatch`, `size_not_factor_form`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

/-- Some row has a size that has a type, and not the type of the sizes of the measure. -/
theorem size_mismatch_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A)
    {members : eval.table.KeyTable} (hidx : KeyTableRep members (onTwo (memberAt rp))) (d : Usize) (dl ml ul : Nat)
    (hd : NatRep d dl) {rd : ir.program.Definition} {D : Definition}
    (hD : P.definitions[dl]? = some D) (hrd : rp.definitions.val[d.val]? = some rd)
    (hdr : DefRep rp.exprs.nodes.val rd D) (rows : Slice (Usize × Usize))
    (hrows : rows.val.map (fun p => (p.1.val, p.2.val)) = rowPairsIn D ml ul)
    {key : RowCursor} (scan : RowsRead rp d key D ml ul)
    (hfit : ∀ t ∈ D.tables, t.measure = ml → ∀ r ∈ t.rows, r.name = ul →
      Ann.Fits (A.size dl ml ul) r.size)
    (want : ir.syntax.Ty) (hwant : TyRep want (P.sizeTy ml)) :
    plan.typing_reasons.size_mismatch SC.directReports () members rp d want key ⦃ result =>
      ∃ b, result = (.Ok b,()) ∧ (
      b = true ↔ ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
        (Typed.Has P ⟨dl, []⟩ r.size ∧ ¬ Typed P ⟨dl, []⟩ r.size (P.sizeTy ml))) ⦄ := by
  have hNd := tyDec_tmNeeds
  have hA : Annotations.Fits P A := hI.2.2.2.2.2.1
  unfold plan.typing_reasons.size_mismatch
  unfold plan.typing_reasons.size_mismatch_loop
  have hwf0 : Scope.WF P ⟨dl, []⟩ := fun T hT => nomatch hT
  have hs0 : ScopeRep { definition := d, binders := alloc.vec.Vec.new ir.syntax.Ty } ⟨dl, []⟩ :=
    ⟨hd, by simp [alloc.vec.Vec.new]⟩
  let pos := rowIndex D ml ul
  let mismatch := fun (_ : Table) (r : UnitRow) =>
    Typed.Has P ⟨dl, []⟩ r.size ∧ ¬ Typed P ⟨dl, []⟩ r.size (P.sizeTy ml)
  apply loop.spec_decr_nat (measure := fun (q : Unit × Bool × RowCursor) =>
      rows.val.length - pos q.2.2)
    (inv := fun q => RowCursorAt D ml ul q.2.2 (pos q.2.2) ∧ pos q.2.2 ≤ rows.val.length ∧
      (q.2.1 = true ↔ RowsEx D rows (pos q.2.2) mismatch))
  · rintro ⟨⟨⟩,acc,k⟩ ⟨valid,hk,seen⟩
    simp only at hk seen ⊢
    obtain ⟨result,call,post⟩ := scan k _ valid
    unfold plan.typing_reasons.size_mismatch_loop.body
    by_cases hc : pos k < rows.val.length
    · obtain ⟨i1,i2,t,r,rt,rr,hkr,ht,hr,hmm,hn,hrt,hrr,htr,hrrp⟩ := row_get hdr hrows hc
      obtain ⟨rfl,next,hk1,after⟩ := post.next hrows hkr
      have advance : pos (i1,next) = pos k + 1 := after.2.2
      have nextInv (flag : Bool) (eq : flag = true ↔ acc = true ∨ mismatch t r) :
          (RowCursorAt D ml ul (i1,next) (pos (i1,next)) ∧ pos (i1,next) ≤ rows.val.length ∧
            (flag = true ↔ RowsEx D rows (pos (i1,next)) mismatch)) ∧
          rows.val.length - pos (i1,next) < rows.val.length - pos k := by
        rw [advance,rowsEx_succ hkr ht hr,← seen]
        exact ⟨⟨after, by omega,eq⟩,by omega⟩
      simp only [call,uncurry_apply_pair,vecIndexOk _ _ hrd,bind_ok,vecIndexOk _ _ hrt,
        vecIndexOk _ _ hrr]
      have hmem1 : t ∈ D.tables := List.mem_of_getElem? ht
      have hmem2 : r ∈ t.rows := List.mem_of_getElem? hr
      have hfitr := hfit t hmem1 hmm r hmem2 hn
      have hszr : (A.size dl ml ul).size < nodeLimit := by
        have := size_tree_lt hA hD hmem1 hmem2
        rw [hmm, hn] at this; exact this
      have hE : ExprRep rp.exprs.nodes.val rr.size.val r.size := hrrp.2
      obtain ⟨o, ho, hnone, hsome⟩ := least_type_none hI (index := some members) (by rintro t ht; cases ht; exact hidx) _ _ hwf0 hs0 hE ⟨_, hfitr, hszr⟩
        (by have hnl := nodeLimit_large; simp; omega)
      change plan.typing.least_in (some members) rp _ none rr.size = ok o at ho
      simp only [uncurry,plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.infer,
        ho,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      cases o with
      | none =>
        have missing := hnone.mp (by simp [core.option.Option.is_none])
        simp only [hk1,bind_ok,uncurry_apply_pair,spec_ok]
        apply nextInv
        simp [mismatch,missing]
      | some ty =>
        obtain ⟨T,rep,least⟩ := hsome ty rfl
        obtain ⟨b,checked,exactCheck⟩ := check_type_proof hNd.types d ty want hI hd rep hwant
        have typed := exactCheck.trans (Typing.typed_iff_check hwf0 least).symm
        have has : Typed.Has P ⟨dl, []⟩ r.size := ⟨T,least.1⟩
        cases b <;> simp only [checked,bind_ok,Bool.false_eq_true,↓reduceIte,hk1,uncurry_apply_pair,spec_ok]
        · simpa only [eq_self] using nextInv true (by simp [mismatch,has,← typed])
        · apply nextInv; simp [mismatch,has,← typed]
    · have endAt : pos k = rows.val.length := by omega
      rw [post.finished hrows endAt] at call
      simp only [call,bind_ok,spec_ok]
      rw [endAt] at seen
      exact ⟨acc,rfl,seen.trans (rows_exists_iff hrows mismatch).symm⟩
  · have z := RowCursorAt.start D ml ul
    have zero : pos (0#usize,0#usize) = 0 := z.2.2
    exact ⟨⟨z.1,z.2.1,rfl⟩,by simp [zero],by simp [zero,RowsEx]⟩

/-- Some row has a size that is not a combination of the units of the factors `fs`. -/
theorem size_not_combination_spec {rp : ir.program.Program} (hW : WfProgram rp) (d : Usize)
    {rd : ir.program.Definition} {D : Definition} (hrd : rp.definitions.val[d.val]? = some rd)
    (hdr : DefRep rp.exprs.nodes.val rd D) (fsR : Slice (Usize × I64)) (fsL : List (Nat × Int))
    (hfs : List.Forall₂ (fun (p : Usize × I64) (q : Nat × Int) => NatRep p.1 q.1 ∧ IntRep p.2 q.2)
      fsR.val fsL)
    (rows : Slice (Usize × Usize)) {ml ul : Nat}
    (hrows : rows.val.map (fun p => (p.1.val, p.2.val)) = rowPairsIn D ml ul)
    {key : RowCursor} (scan : RowsRead rp d key D ml ul) :
    plan.typing_reasons.size_not_combination rp d fsR key ⦃ b =>
      b = true ↔ ∃ t ∈ D.tables, t.measure = ml ∧ ∃ r ∈ t.rows, r.name = ul ∧
        ¬ Program.FactorSize fsL r.size ⦄ := by
  unfold plan.typing_reasons.size_not_combination plan.typing_reasons.size_not_combination_loop
  have h := rows_fold_or hdr hrows scan
    (fun found k => plan.typing_reasons.size_not_combination_loop.body rp d fsR key found k.1 k.2)
    (fun _ r => ¬ Program.FactorSize fsL r.size)
    (by
      intro acc k hk
      unfold plan.typing_reasons.size_not_combination_loop.body
      simp [hk])
    (by
      intro acc k i1 i2 next t r rt rr found hk1 ht hr hrt hrr htr hrrp hmm hn
      unfold plan.typing_reasons.size_not_combination_loop.body
      simp only [found, alloc.vec.Vec.index_slice_index, vec_idx d hrd,
        bind_ok, uncurry_apply_pair, vec_idx i1 hrt, vec_idx i2 hrr]
      obtain ⟨b, hb, hbi⟩ := Lemma.Proofs.spec_imp_exists (PremFactorSize_spec rp hW.1.1 fsR rr.size
        (Lemma.Link.ExprRep.node hrrp.2))
      rw [hb]
      simp only [bind_ok]
      have hl := PremFactorSize_lean fsR fsL hfs hrrp.2
      exact or_tail b acc i1 i2 next hk1 _ (by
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
    (hrows : rows.val.map (fun p => (p.1.val, p.2.val)) = rowPairsIn D ml ul)
    {key : RowCursor} (scan : RowsRead rp d key D ml ul) :
    plan.typing_reasons.size_not_factor_form rp d m key ⦃ b =>
      b = true ↔ ∃ fs, P.measures[ml]? = some (.derived fs) ∧ ∃ t ∈ D.tables, t.measure = ml ∧
        ∃ r ∈ t.rows, r.name = ul ∧ ¬ Program.FactorSize fs r.size ⦄ := by
  have hlen : rp.measures.val.length = P.measures.length := hI.1.2.1.length_eq
  unfold plan.typing_reasons.size_not_factor_form
  by_cases hlt : m < alloc.vec.Vec.len rp.measures
  · simp only [hlt, ↓reduceIte]
    have hlt' : m.val < rp.measures.val.length := (vec_len_lt _ m).mp hlt
    have hget : rp.measures.val[m.val]? = some rp.measures.val[m.val] := List.getElem?_eq_getElem hlt'
    obtain ⟨md, hmd, hmdr⟩ := Lemma.Ir.forall₂_getElem? hI.1.2.1 hget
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
          (by rw [Lemma.Proofs.deref_val]; exact hmdr) rows hrows scan) ?_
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
