module
public import Proofs.ExecutionUnitValue

/-! A strict unit either preserves the merged causes, or supplies the value
suffix to the conversion. No dimension is evaluated in the former case. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom F1

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {ctx : context.Ctx} {h out : heap.Heap} {c : Ctx}
    {memo : outcome.Memo} {es : List Entry} {terms : units.UnitTerms} {Φ : Frame}
    {fl : List (Key × Nat × Nat × Int)} {all : alloc.vec.Vec outcome.Outcome} {os : List Outcome}
    {reads : alloc.vec.Vec outcome.Place} {result : outcome.Stepped}

def unitStrict (ctx : context.Ctx) (h : heap.Heap) (terms : units.UnitTerms)
    (reads : alloc.vec.Vec outcome.Place) (all : alloc.vec.Vec outcome.Outcome) :
    Result (outcome.Stepped × heap.Heap) := do
  let (s,dst) ← outcomes.strict h all.deref
  match s with
  | .Values vs => unitValue ctx dst terms vs.deref reads
  | .Violation o => ok (.Done reads o,dst)

def unitStrictCall (host : storage.Storage M) (ctx : context.Ctx) (h : heap.Heap)
    (terms : units.UnitTerms) (reads : alloc.vec.Vec outcome.Place) (all : alloc.vec.Vec outcome.Outcome)
    (state : M) : Result (core.result.Result outcome.Stepped storage.Stop × heap.Heap × M) := do
  let (r,dst,next) ← outcomes.try_strict host h all.deref state
  let strict ← core.result.Result.Insts.CoreOpsTry.branch r
  match strict with
  | .Continue s =>
    match s with
    | .Values vs =>
      let (o,final,last) ← units.finish_values host ctx dst terms vs.deref next
      let value ← core.result.Result.Insts.CoreOpsTry.branch o
      match value with
      | .Continue x => ok (.Ok (.Done reads x),final,last)
      | .Break e =>
        let reason ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          outcome.Stepped (core.convert.FromSame storage.Stop) e
        ok (reason,final,last)
    | .Violation o => ok (.Ok (.Done reads o),dst,next)
  | .Break e =>
    let reason ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      outcome.Stepped (core.convert.FromSame storage.Stop) e
    ok (reason,dst,next)

theorem StrictHost.unit_strict (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : StepEnvCore ctx h c memo es)
    (place : FrameRep ctx.program.exprs.nodes.val h terms.frame.val Φ)
    (room : h.cells.val.length + 4 ≤ Usize.max)
    (info : UnitTermsRep c terms fl)
    (rep : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val h) all.val os)
    (enough : terms.names.val.length ≤ os.length) (few : os.length ≤ 2 * terms.names.val.length)
    (ordinary : unitStrict ctx h terms reads all = ok (result,out))
    {bound : Nat} (small : h.cells.val.length ≤ bound + terms.names.val.length) (paths : Nat) :
    let call := unitStrictCall host ctx h terms reads all state
    ∃ writes, UnitCost m.bits bound terms.names.val.length paths writes ∧ ∃ next,
      (call = ok (.Ok result,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, call = ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  dsimp only
  have valid := env.2.1.2.2.1
  have data : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val h) all.deref.val os :=
    by rwa [deref_val]
  have two : h.cells.val.length + 2 ≤ Usize.max := by omega
  obtain ⟨s,h1,strict,_,relation⟩ := s1_spec_exists_pair (s1_strict valid two all.deref data)
  obtain ⟨front,charge,mid,call⟩ := b.result width here paid valid two data strict
  have first : UnitCost m.bits bound terms.names.val.length paths front :=
    .strict ⟨_,small,_,data.length_eq.trans_le few,charge⟩
  rcases call with ⟨run,active,grants⟩ | ⟨reason,run,stop⟩
  case inr =>
    exact ⟨_,first,mid,.inr ⟨reason,h,by simp [unitStrictCall,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from],heapExtends_refl _,valid,stop⟩⟩
  simp only [unitStrict,strict,uncurry,bind_ok] at ordinary
  simp only [unitStrictCall,run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases s with
  | Violation o =>
    cases ok_injective ordinary
    exact ⟨_,first,mid,.inl ⟨rfl,active,grants⟩⟩
  | Values vs =>
    cases s1_strict_values_heap strict
    obtain ⟨xs,mapOk,vr⟩ := relation
    have vals : ValuesRep ctx.program.exprs.nodes.val h vs.deref xs :=
      by simpa only [ValuesRep,deref_val,ids] using vr
    have len : terms.names.len.val ≤ vs.deref.val.length := by
      rw [Slice.len_val,← List.length_map (f := fun x : Usize => x.val),
        vals.length_eq,s1_mapM_value_length mapOk]
      exact enough
    obtain ⟨back,bill,last,done⟩ :=
      b.unit_value width active grants env place room info vals len ordinary small paths
    refine ⟨_,.append first bill,last,?_⟩
    rw [← List.append_assoc]
    rcases done with ⟨o,finished,rfl,active',paid'⟩ | ⟨why,dst,failed,ext,valid',stop⟩
    · exact .inl ⟨by simp [finished,uncurry],active',paid'⟩
    · exact .inr ⟨why,dst,by simp [failed,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from],ext,valid',stop⟩

end Lemma.Ir.Execution
