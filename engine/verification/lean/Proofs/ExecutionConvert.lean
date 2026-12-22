module
public import Proofs.ExecutionUnitArithmetic

/-! A conversion starts with the history of the size lookup. The
calculation has no heap effects. Only a value or its first failing
operator reaches the result store. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom F1

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx}
    {c : Ctx} {frame : Usize} {Φ : Frame}

theorem StrictHost.convert (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    (place : FrameRep ctx.program.exprs.nodes.val h frame.val Φ)
    (room : h.cells.val.length + 4 ≤ Usize.max)
    {vs : Slice Usize} {xs : List Value} (values : ValuesRep ctx.program.exprs.nodes.val h vs xs)
    (conv : units.Conversion) (valid : ∀ n ∈ conv.supplied, Rational.Valid n)
    {answer : Option outcome.Outcome}
    (ordinary : Std.bind
      (units.try_convert plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer ctx h frame conv vs ())
      (uncurry fun r => uncurry fun dst _ =>
        Std.bind (units.direct_conversion r) (fun value => ok (value,dst))) = ok (answer,out)) :
    let call := units.try_convert (units.AmountBuffer.Blanket host) ctx h frame conv vs state
    ∃ writes, ConversionCost h.cells.val.length b.rationalSize.val vs.val.length
        conv.dimension.val.length (conv.exponents.val.map (·.val)) writes ∧ ∃ next,
      (call = ok (.Ok answer,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, call = ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  dsimp only
  obtain ⟨sizes,reads,rep,rc,direct,s,⟨read,active,grants⟩ | ⟨reason,denied,stop⟩⟩ :=
    b.read_sizes width here paid values (Slice.len conv.exponents)
  case inr =>
    rw [Slice.len_val] at rc
    refine ⟨_,.readOnly (by rw [List.length_map]; exact rc),s,
      .inr ⟨reason,h,?_,heapExtends_refl _,wf.2.2.1,stop⟩⟩
    simp [units.try_convert,denied,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  have charges : UnitSizeWrites b.rationalSize.val vs.val.length
      (conv.exponents.val.map (·.val)).length reads := by
    rw [List.length_map]; rw [Slice.len_val] at rc; exact rc
  simp only [units.try_convert,
    direct,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
  simp only [units.try_convert,read,bind_ok,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch]
  cases sizes with
  | none =>
    simp only [bind_ok,uncurry,units.direct_conversion] at ordinary
    have eq : (none,h) = (answer,out) := ok_injective ordinary
    cases eq
    exact ⟨_,.readOnly charges,s,.inl ⟨rfl,active,grants⟩⟩
  | some sizes =>
    obtain ⟨result,events,meaning,cost,arithmetic⟩ := conversion_product rep conv.supplied valid
    have product := arithmetic.direct
    obtain ⟨t,⟨made,ready,paid'⟩ | ⟨reason,failed,stop⟩⟩ :=
      b.compute_limbs width active grants arithmetic
    case inr =>
      refine ⟨_,.arithmetic charges cost,t,.inr ⟨reason,h,?_,heapExtends_refl _,wf.2.2.1,?_⟩⟩
      · simp [failed,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      · rw [← List.append_assoc]; exact stop
    simp only [product,bind_ok,uncurry] at ordinary
    simp only [made,bind_ok,uncurry]
    cases result with
    | Fails op =>
      simp only [plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer.limit,
        Std.bind_assoc] at ordinary
      obtain ⟨⟨o,dst⟩,report,last⟩ := (bind_eq_ok ..).mp ordinary
      simp only [bind_ok,uncurry,units.direct_conversion] at last
      have eq : (some o,dst) = (answer,out) := ok_injective last
      cases eq
      obtain ⟨_,fault,u,attempt⟩ :=
        b.raise_single width ready paid' env wf place room (.limit op) report
      refine ⟨_,.violation charges cost fault,u,?_⟩
      simp only [units.AmountBuffer.Blanket.limit,← List.append_assoc]
      rcases attempt with ⟨saved,rest⟩ | ⟨reason,part,halt,rest⟩
      · exact .inl ⟨by simp [saved,uncurry],rest⟩
      · exact .inr ⟨reason,part,by simp [halt,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from],rest⟩
    | Done r =>
      have good : Rational.Valid r := meaning
      have empty : core.slice.Slice.is_empty conv.exponents =
          ok (decide (conv.exponents.val = [])) := by simp [core.slice.Slice.is_empty]
      cases ratio : core.option.Option.is_some conv.supplied <;>
        simp only [ratio,Bool.false_eq_true,↓reduceIte,empty,bind_ok,decide_eq_true_eq] at ordinary ⊢
      case' true =>
        split at ordinary <;> rename_i emptyTest <;>
          first | rw [ite_eq_left emptyTest] | rw [ite_eq_right emptyTest]
      all_goals
        simp only [plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer.amount,
          number_draft_eq,bind_ok,Std.bind_assoc] at ordinary
        obtain ⟨⟨id,dst⟩,intern,last⟩ := (bind_eq_ok ..).mp ordinary
        simp only [bind_ok,uncurry,units.direct_conversion] at last
        have eq : (some (outcome.Outcome.Val id),dst) = (answer,out) := ok_injective last
        cases eq
        obtain ⟨_,stored,u,attempt⟩ := b.converted_value width ready paid' wf.2.2.1
          (by omega) good conv.dimension (by first | exact .inl rfl | exact .inr rfl) intern
        refine ⟨_,.value charges cost stored,u,?_⟩
        simp only [units.AmountBuffer.Blanket.amount,← List.append_assoc]
        rcases attempt with ⟨saved,rest⟩ | ⟨reason,halt,stop⟩
        · exact .inl ⟨by simp [saved,uncurry],rest⟩
        · refine .inr ⟨reason,h,?_,heapExtends_refl _,wf.2.2.1,stop⟩
          simp [halt,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]

end Lemma.Ir.Execution
