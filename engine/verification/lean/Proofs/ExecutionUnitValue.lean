module
public import Proofs.ExecutionUnitRead
public import Proofs.Steps.GivenAmountLoops

/-! Only the suffix of value IDs after the instance operands supplies unit
sizes. Borrowing that suffix has the same contents as the ordinary copy. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom F1

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {ctx : context.Ctx} {h out : heap.Heap} {c : Ctx}
    {memo : outcome.Memo} {es : List Entry} {terms : units.UnitTerms} {Φ : Frame}
    {fl : List (Key × Nat × Nat × Int)} {vs : Slice Usize} {xs : List Value}
    {reads : alloc.vec.Vec outcome.Place} {result : outcome.Stepped}

/-- The two direct callers supply different magnitude inputs to one conversion. -/
def unitValue (ctx : context.Ctx) (h : heap.Heap) (terms : units.UnitTerms) (vs : Slice Usize)
    (reads : alloc.vec.Vec outcome.Place) : Result (outcome.Stepped × heap.Heap) := do
  let d ← ctx.factors_dimension_narrow terms.measures
  let sizes ← copies.copy_tail vs terms.names.len
  let converted ← units.try_convert plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer
    ctx h terms.frame ⟨terms.supplied,terms.exponents,d.deref⟩ sizes.deref ()
  let answer ← units.direct_conversion converted.1
  match answer with
  | none => fail .panic
  | some o => ok (.Done reads o,converted.2.1)

structure UnitTermsRep (c : Ctx) (terms : units.UnitTerms) (fl : List (Key × Nat × Nat × Int)) :
    Prop where
  length : terms.exponents.val.length = terms.names.val.length
  valid : ∀ n ∈ terms.supplied, Rational.Valid n
  measures : List.Forall₂ (fun (p : Usize × I64) (f : Key × Nat × Nat × Int) =>
    NatRep p.1 f.2.1 ∧ IntRep p.2 f.2.2.2) terms.measures.val fl
  fits : (c.prog.factorsDim fl).Fits64

private theorem borrowed_sizes {n : Usize} (len : n.val ≤ vs.val.length) :
    ∃ tail, copies.copy_tail vs n = ok tail ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Usize)
        vs {start := n} = ok tail.deref ∧ tail.val = vs.val.drop n.val := by
  obtain ⟨tail,copy,post⟩ := s1_spec_exists (ga_copy_tail vs n len)
  refine ⟨tail,copy,?_,post⟩
  have same : Slice.drop vs n = tail.deref := by
    apply Slice.ext
    rw [deref_val,post]
    simp [Slice.drop]
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  split
  · rw [same]
  · rename_i no
    exact False.elim (no len)

theorem StrictHost.unit_value (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : StepEnvCore ctx h c memo es)
    (place : FrameRep ctx.program.exprs.nodes.val h terms.frame.val Φ)
    (room : h.cells.val.length + 4 ≤ Usize.max)
    (info : UnitTermsRep c terms fl)
    (values : ValuesRep ctx.program.exprs.nodes.val h vs xs)
    (len : terms.names.len.val ≤ vs.val.length)
    (ordinary : unitValue ctx h terms vs reads = ok (result,out))
    {bound : Nat} (small : h.cells.val.length ≤ bound + terms.names.val.length) (paths : Nat) :
    let call := units.finish_values host ctx h terms vs state
    ∃ writes, UnitCost m.bits bound terms.names.val.length paths writes ∧ ∃ next,
      (∃ o, call = ok (.Ok o,out,next) ∧ result = .Done reads o ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, call = ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  dsimp only
  obtain ⟨d,plain,fit,ws,cost,s,⟨dim,active,grants⟩ | ⟨reason,dim,stop⟩⟩ :=
    b.unit_dimension width here paid env info.measures info.fits
  case inr =>
    refine ⟨_,.dimensions cost,s,.inr ⟨reason,h,?_,heapExtends_refl _,env.2.1.2.2.1,stop⟩⟩
    simp [units.finish_values,dim,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  obtain ⟨tail,copy,slice,content⟩ := borrowed_sizes len
  have rep : ValuesRep ctx.program.exprs.nodes.val h tail.deref (xs.drop terms.names.len.val) := by
    unfold ValuesRep
    rw [deref_val,content,List.map_drop]
    exact List.forall₂_drop _ values
  simp only [unitValue,plain,copy,bind_ok] at ordinary
  obtain ⟨⟨r,dst,⟨⟩⟩,convert,after⟩ := (bind_eq_ok ..).mp ordinary
  obtain ⟨o,answered,done⟩ := (bind_eq_ok ..).mp after
  cases o with
  | none => simp at done
  | some x =>
  cases ok_injective done
  obtain ⟨ys,bill,t,call⟩ := b.convert (answer := some x) (out := dst) width active grants env.1 env.2.1
    place room rep ⟨terms.supplied,terms.exponents,d.deref⟩ info.valid
    (by simp only [convert,bind_ok,uncurry,answered])
  have last : UnitCost m.bits bound terms.names.val.length paths ys := .arithmetic
    ⟨_,small,_,b.rationalBytes,_,by rw [List.length_map]; exact info.length,_,_,
      by rw [deref_val]; exact fit,bill⟩
  refine ⟨_,.append (.dimensions cost) last,t,?_⟩
  rw [← List.append_assoc]
  simp only [units.finish_values,dim,slice,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rcases call with ⟨value,live',passed⟩ | ⟨reason,partialHeap,failed,ext,valid,stop⟩
  · exact .inl ⟨x,by simp [value,uncurry],rfl,live',passed⟩
  · refine .inr ⟨reason,partialHeap,?_,ext,valid,stop⟩
    simp [failed,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

end Lemma.Ir.Execution
