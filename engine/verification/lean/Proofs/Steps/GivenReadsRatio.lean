module
public import Proofs.Steps.GivenReadsBase
public import Proofs.F1.PrimPure
public import Proofs.CommonRust

/-! `reads_ratio` (a ratio is supplied as an amount of one of its units). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

open Classical in
/-- The product of two numbers is a number or the violation of the exact limit. -/
theorem gvr_mul_nums (c : Ctx) (Φ : Frame) (a b : ℚ) :
    Ir.primOut c Φ .mul [.num a, .num b] =
      if Fits (a * b) then some (.val (.num (a * b)))
      else some (c.raise Φ (.withinExactLimit .mul)) := by
  unfold Ir.primOut Op.apply
  simp [view, exact, make, Cause.requirement]
  by_cases h : Fits (a * b) <;> simp [h]


/-- `reads_ratio`: the number times the size of the unit, by `mul`, as an amount of the ratio. -/
theorem gvr_ratio (hRU : GvRatioUnitSize)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {s : eval.given.Sup} {Φ : Frame} {I : Instance}
    {l : Nat} {Tm : Ty} {r : math.rationals.Rational} {u : eval.request.RatioUnit} {q : ℚ}
    (hE : StepEnvCore ctx heap c memo es)
    (hS : SupRep ctx.program.exprs.nodes.val heap s Φ I l Tm)
    (hv : Rational.Valid r) (hq : Rational.toQ r = q)
    (hroom : heap.cells.val.length + 24 + 8 < Usize.max) (hcs : CellsSmall heap) :
    ∃ (o : eval.outcome.Outcome) (heap' : eval.heap.Heap) (o0 : Outcome),
      eval.given.reads_ratio ctx heap s r u =
        .ok (.Done (alloc.vec.Vec.new eval.outcome.Place) o, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 11 ∧
      CellsSmall heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
      OutcomeRep ctx.program.exprs.nodes.val heap' o o0 ∧
      ((Ir.primOut c Φ .mul [.num q, .num (ratioUnitIr u).size]).map (fun r => match r with
          | .val (.num q) => .val (.amt q .ratio) | other => other) = some o0) := by
  obtain ⟨hP, hWP, hwf, _, hT⟩ := gvr_env_parts hE
  obtain ⟨size, factor, valid, val⟩ := hRU u
  obtain ⟨out, events, exactness, _, checked⟩ := product_checked hv valid false (by simp)
  have run := checked.direct
  change Exactly (Rational.toQ r * Rational.toQ size) out at exactness
  rw [hq,val] at exactness
  simp only [eval.given.reads_ratio,eval.given.try_supplied_ratio,factor,bind_ok,
    run,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch,gvr_mul_nums]
  cases out with
  | Value value =>
    obtain ⟨good, product⟩ := exactness.operand
    have fits := (inLimit_iff_fits _).mp exactness.2.2
    obtain ⟨⟨i,h⟩,store,grow,rep⟩ := s1_spec_exists
      (Lists.amount_spec heap value eval.heap.MeasDraft.Ratio _ Meas.ratio
        hwf (by omega) good product trivial)
    simp only at grow rep
    refine ⟨.Val i,h,.val (.amt (q * (ratioUnitIr u).size) .ratio),?_,grow.1,
      by have := grow.2.2.1; omega,grow.2.2.2 hcs,grow.2.1,.val rep,?_⟩
    · simp only [plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer.amount,
        HeapSpec.number_draft_eq,bind_ok,store,uncurry]
    · simp [fits]
  | TooLarge =>
    have beyond := mt (inLimit_iff_fits _).mpr exactness
    have req : Lists.RequirementRep ctx.program.exprs.nodes.val heap
        (.WithinExactLimit .Mul) (.withinExactLimit .mul) := rfl
    obtain ⟨⟨o,h⟩,fault,ext,wf,bound,small,rep⟩ := s1_spec_exists
      (s1_raise hP hT rfl hwf hWP.1 (by omega) hcs hS.1 req
        (by simp [HeapSpec.ReqSmall, HeapSpec.reqValueLens]))
    refine ⟨o,h,c.raise Φ (.withinExactLimit .mul),?_,ext,by omega,small,wf,rep,?_⟩
    · simp only [plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer.limit,
        bind_ok,fault,uncurry]
    · simp [beyond,Ctx.raise]

end Lemma.Link
