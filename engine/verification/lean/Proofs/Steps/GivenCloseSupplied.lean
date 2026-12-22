module
public import Proofs.F1.UnitOut
public import Proofs.Steps.GivenReadsPure

/-! `try_supplied_product` and `supplied_out` of `engine/src/core/eval/units.rs`
(`Ir.suppliedProduct`, `Ir.suppliedOut`), like `unit_out` of F1. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1

open Lemma.Ir.Execution

open Classical in
theorem supplied_product_checked (n : math.rationals.Rational) (sizes : Slice math.rationals.Rational)
    (exps : Slice I64) (qs : List ℚ) (ks : List Int) (hn : Rational.Valid n)
    (hs : List.Forall₂ (fun (r : math.rationals.Rational) (q : ℚ) =>
      Rational.Valid r ∧ Rational.toQ r = q ∧ q ≠ 0) sizes.val qs)
    (he : exps.val.map (·.val) = ks) (hlen : qs.length = ks.length) :
    ∃ r events, ProductRep (suppliedProduct (Rational.toQ n) (qs.zip ks)) r ∧
      SuppliedProductWrites ks events ∧
      LimbResult (fun slot s => eval.units.try_supplied_product slot s n sizes exps) r events := by
  obtain ⟨one,init,valid,value⟩ := rationals_one_ok
  obtain ⟨r,left,result,wl,first⟩ := unit_product_checked sizes exps qs ks hs he hlen one valid
  rw [value] at result
  cases r with
  | Fails op =>
    refine ⟨.Fails op,left,?_,.failed wl,?_⟩
    · simp only [ProductRep] at result ⊢
      rw [suppliedProduct,result]
    apply LimbResult.map first
    · intro M slot u v call
      simp [eval.units.try_supplied_product,init,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro M slot u v reason stop
      simp [eval.units.try_supplied_product,init,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  | Done p =>
    obtain ⟨hp,eq⟩ := result
    obtain ⟨x,right,exactMul,wr,second⟩ := product_checked hn hp false (by simp)
    have mul : Exact.Is (Rational.toQ n * Rational.toQ p) x := exactly_is exactMul
    let out := match x with
      | .TooLarge => eval.units.Product.Fails .Mul
      | .Value v => eval.units.Product.Done v
    refine ⟨out,left ++ right,?_,.scale wl wr,?_⟩
    · rw [suppliedProduct,eq]
      cases x with
      | TooLarge =>
        have fail : ¬ Fits (Rational.toQ n * Rational.toQ p) := mul
        simp [out,ProductRep,fail,opIr]
      | Value v =>
        obtain ⟨hv,hq,fit⟩ := mul
        simp only [out,ProductRep,fit,ite_true]
        exact ⟨hv,by rw [hq]⟩
    intro M trace slot state prior fresh live
    rw [← List.append_assoc]
    apply (first fresh live).thenCall
    · intro mid call here
      simp only [eval.units.try_supplied_product,init,call,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
      apply (second fresh here).map
      · intro t success
        cases x <;> simp [success,uncurry,out]
      · intro t reason stop
        simp [stop,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    · intro t reason stop
      simp [eval.units.try_supplied_product,init,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem suppliedOut_eq (c : Ctx) (Φ : Frame) (names : List (Nat × Nat)) (n : ℚ) (es : List Int)
    (d : Dimension) (xs : List Value) :
    suppliedOut c Φ names n es d xs = (qsOf xs names.length).bind fun qs =>
      match suppliedProduct n (qs.zip es) with
      | .ok p => some (.val (.amt p (if es = [] then .ratio else .dimension d)))
      | .error e => some (c.raise Φ (e.2.requirement e.1 xs)) := by
  unfold suppliedOut qsOf
  cases hm : xs.mapM numOf with
  | none => rfl
  | some qs =>
    simp only [Option.bind_some]
    split_ifs <;> rfl

theorem gvc_supplied_out_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {frame : Usize} {Φ : Frame} {n : math.rationals.Rational} {nq : ℚ} {exps : Slice I64}
    {dim : Slice (Usize × I64)} {vs : Slice Usize} {xs : List Value} {es : List Int}
    {d : Dimension} (hp : GvPure ctx heap c)
    (hfr : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hn : Rational.Valid n) (hq : Rational.toQ n = nq) (hexps : exps.val.map (·.val) = es)
    (hdim : DimListRep dim.val d)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    (hroom : heap.cells.val.length + 8 < Usize.max) (names : List (Nat × Nat))
    (hnames : names.length = es.length) :
    eval.units.supplied_out ctx heap frame n exps dim vs ⦃ r =>
      HeapExtends heap r.2 ∧ r.2.cells.val.length ≤ heap.cells.val.length + 8 ∧
        CellsSmall r.2 ∧ WfHeap ctx.program.exprs.nodes.val r.2 ∧
        OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1
          (Ir.suppliedOut c Φ names nq es d xs) ⦄ := by
  obtain ⟨hP, hW, hwf, hδ, hsm, hT⟩ := hp
  have hel : exps.val.length = es.length := by simpa using congrArg List.length hexps
  unfold eval.units.supplied_out
  rw [suppliedOut_eq]
  have hl := Slice.len_val exps
  obtain ⟨o,read,ho⟩ := sizes_of_spec hvs (Slice.len exps)
  simp only [eval.units.try_convert,eval.units.try_calculate,
    read, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  unfold SizesRep at ho
  have hcount : (Slice.len exps).val = names.length := by
    have := Slice.len_val exps
    have hsl : exps.length = exps.val.length := rfl
    simp only [hnames]; omega
  rw [hcount] at ho
  cases hq' : qsOf xs names.length with
  | none =>
    rw [hq'] at ho
    cases o with
    | none =>
      simp only [eval.units.direct_conversion,bind_ok,uncurry,spec_ok]
      exact ⟨HeapSpec.heapExtends_refl _, by omega, hsm, hwf, trivial⟩
    | some _ => exact ho.elim
  | some qs =>
    rw [hq'] at ho
    cases o with
    | none => exact ho.elim
    | some sizes =>
      simp only [Option.bind_some]
      obtain ⟨hqf, hql⟩ := qsOf_eq_some.mp hq'
      have hsz : List.Forall₂ (fun (r : math.rationals.Rational) (q : ℚ) =>
          Rational.Valid r ∧ Rational.toQ r = q ∧ q ≠ 0) (alloc.vec.Vec.deref sizes).val qs := by
        rw [Lemma.Proofs.deref_val]
        exact ho.imp (fun r q h => ⟨h.1, h.2.1, ne_of_gt h.2.2⟩)
      have hqe : qs.length = es.length := by omega
      obtain ⟨pr,events,hpr,_,run⟩ :=
        supplied_product_checked n (alloc.vec.Vec.deref sizes) exps qs es hn hsz hexps hqe
      have product := run.direct
      simp only [product,bind_ok,uncurry]
      cases pr with
      | Done p1 =>
        simp only [core.option.Option.is_some, Option.isSome, ↓reduceIte,
          plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer.amount, Std.bind_assoc]
        obtain ⟨hp1v, hp1e⟩ := hpr
        rw [hq] at hp1e
        rw [hp1e]
        by_cases hes : es = []
        · have hemp : exps.val = [] := by
            apply List.eq_nil_of_length_eq_zero
            have : es.length = 0 := by rw [hes]; rfl
            omega
          have hb : core.slice.Slice.is_empty exps = ok true := by
            simp [core.slice.Slice.is_empty, hemp]
          rw [hb]
          simp only [bind_ok, ↓reduceIte, hes]
          rw [HeapSpec.number_draft_eq]
          simp only [bind_ok, uncurry]
          obtain ⟨⟨i, heap1⟩, hint, hg, hrv⟩ := s1_spec_exists (Lists.amount_spec heap p1
            eval.heap.MeasDraft.Ratio _ .ratio hwf (by omega) hp1v rfl trivial)
          simp only at hg hrv
          simp only [hint,bind_ok,uncurry,
            eval.units.direct_conversion]
          refine (spec_ok _).2 ?_
          exact ⟨hg.1, by have := hg.2.2.1; simp only at this ⊢; omega, hg.2.2.2 hsm, hg.2.1, OutcomeRep.val hrv⟩
        · have hne : ¬ exps.val = [] := by
            intro h; apply hes
            apply List.eq_nil_of_length_eq_zero
            have : exps.val.length = 0 := by rw [h]; rfl
            omega
          have hb : core.slice.Slice.is_empty exps = ok false := by
            simp [core.slice.Slice.is_empty, hne]
          rw [hb]
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hes]
          have hmeas : HeapSpec.MeasDraftRep (.Dimension dim) (.dimension d) := hdim
          rw [HeapSpec.number_draft_eq]
          simp only [bind_ok, uncurry]
          obtain ⟨⟨i, heap1⟩, hint, hg, hrv⟩ := s1_spec_exists (Lists.amount_spec heap p1
            (eval.heap.MeasDraft.Dimension dim) _ (.dimension d) hwf (by omega)
            hp1v rfl hmeas)
          simp only at hg hrv
          simp only [hint,bind_ok,uncurry,
            eval.units.direct_conversion]
          refine (spec_ok _).2 ?_
          exact ⟨hg.1, by have := hg.2.2.1; simp only at this ⊢; omega, hg.2.2.2 hsm, hg.2.1, OutcomeRep.val hrv⟩
      | Fails op =>
        rw [hq] at hpr
        rw [hpr]
        simp only [plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer.limit,Std.bind_assoc]
        have hreq : Lists.RequirementRep ctx.program.exprs.nodes.val heap
            (eval.heap.Requirement.WithinExactLimit op) (Cause.beyondExact.requirement (opIr op) xs) := rfl
        step with s1_raise hP hT rfl hwf hW.1 (by omega) hsm hfr hreq
          (by simp [Cause.requirement, HeapSpec.ReqSmall, HeapSpec.reqValueLens])
          as ⟨o2, h1, h2, h3, h4, h5⟩
        simp only [bind_ok,uncurry,
          eval.units.direct_conversion,spec_ok]
        exact ⟨h1, by omega, h4, h2, h5⟩

theorem gvSuppliedOut_proof : GvSuppliedOut := by
  intro ctx heap c frame Φ n nq exps dim vs xs es d hp hfr hn hq hexps hdim hvs hroom names hnames
  obtain ⟨⟨r, heap'⟩, hr, hg⟩ := s1_spec_exists
    (gvc_supplied_out_spec hp hfr hn hq hexps hdim hvs hroom names hnames)
  exact ⟨r, heap', hr, hg⟩

end Lemma.Link
