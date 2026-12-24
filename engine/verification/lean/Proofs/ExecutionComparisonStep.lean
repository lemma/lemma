module
public import Proofs.ExecutionStrictStep
public import Proofs.ExecutionComparisonInputs
public import Proofs.ExecutionJunction

/-! The two operands fit on the stack. A binary operator requests a read
vector only after both memo hits, and only for a retained trace. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {ctx : context.Ctx} {h dst : heap.Heap} {memo : outcome.Memo}
    {entries : List Entry} {es : Slice Usize} {p : outcome.Place} {op : ir.syntax.Op}
    {keep : Bool} {answer : outcome.Stepped} {Φ : Frame} {xs : List Expr}
    {nodes : List ir.program.Node} {frame : Usize} {v : outcome.Outcome}

variable {kind : steps.PairKind} {c : Ctx}

inductive PairMode (ctx : context.Ctx) (entries : List Entry) (Φ : Frame)
    (op : ir.syntax.Op) (xs : List Expr) : steps.PairKind → Prop where
  | comparison : compares op.toIr → PairMode ctx entries Φ op xs (.Compare op)
  | arithmetic : arithmeticArity op.toIr 2 → PrimitiveSide entries Φ op xs →
      PairMode ctx entries Φ op xs (.Arithmetic ctx op)

def pairCall (host : storage.Storage M) (h : heap.Heap) (frame : Usize) (kind : steps.PairKind)
    (a b : outcome.Outcome) (state : M) :
    Result (core.result.Result outcome.Outcome storage.Stop × heap.Heap × M) :=
  match a,b with
  | .Val x, .Val y =>
    match kind with
    | .Compare op => steps.try_compare_values host h op x y state
    | .Arithmetic ctx op =>
      outcomes.try_prim_out host ctx h frame op (Array.to_slice (Array.make 2#usize [x,y])) state
  | _, _ => outcomes.try_combined host h (Array.to_slice (Array.make 2#usize [a,b])) state

theorem StrictHost.paired (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    (fr : FrameRep ctx.program.exprs.nodes.val h frame.val Φ)
    (room : h.cells.val.length + 5 ≤ Usize.max)
    (mode : PairMode ctx entries Φ op xs kind) {first second : outcome.Outcome} {x y : Outcome}
    (left : OutcomeRep ctx.program.exprs.nodes.val h first x)
    (right : OutcomeRep ctx.program.exprs.nodes.val h second y)
    (gets : Gets (Memo.ofEntries entries) (xs.map fun e => ⟨Φ,e⟩) [x,y])
    (ordinary : pairRun ctx h frame op first second = ok (some v,dst)) :
    ∃ writes, StrictCost h.cells.val.length 2 0 (.Primitive op) writes ∧ ∃ next,
      (pairCall host h frame kind first second state = ok (.Ok v,dst,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, pairCall host h frame kind first second state = ok (.Err reason,partialHeap,next) ∧
        HeapExtends h partialHeap ∧ WfHeap ctx.program.exprs.nodes.val partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  have valid := wf.2.2.1
  by_cases failure : S1IsVal first = false ∨ S1IsVal second = false
  · have combined := pairRun.failed failure ordinary
    have same : pairCall host h frame kind first second state = outcomes.try_combined host h
        (Array.to_slice (Array.make 2#usize [first,second])) state := by
      cases first <;> cases second <;> first | rfl | simp [S1IsVal] at failure
    rw [same]
    obtain ⟨_,charge,next,call⟩ := b.toJunctionHost.combined width here paid valid (by omega)
      (os := Array.to_slice (Array.make 2#usize [first,second])) (xs := [x,y])
      (by simp [Array.make,Array.to_slice,left,right]) combined 2
    refine ⟨_,.basic (.operands charge),next,?_⟩
    rcases call with ⟨done,pass⟩ | ⟨reason,denied,stop⟩
    · exact .inl ⟨done,pass⟩
    · exact .inr ⟨reason,h,denied,heapExtends_refl _,valid,stop⟩
  cases left <;> cases right <;> simp only [S1IsVal,Bool.true_eq_false,or_false,or_true,
    not_true_eq_false] at failure
  rename_i a x left b' y right
  cases mode with
  | arithmetic active side =>
    obtain ⟨writes,charge,next,call⟩ := b.primitive (op := op)
      (vs := Array.to_slice (Array.make 2#usize [a,b'])) (xs := [x,y])
      width here paid env wf fr room (by rw [arithmetic_step_arity]; exact congrArg ok active)
      (by simp [ValuesRep,Array.make,Array.to_slice,left,right])
      (side _ _ gets rfl) ordinary
    exact ⟨writes,.applied rfl active (.comparison .empty) charge,next,call⟩
  | comparison active =>
  obtain ⟨ord,_,checked,test⟩ := s1_op_cmp_checked _ _ _ _ _ _ left right
  obtain ⟨order,value,t,id,rfl,comparison,sc,make,rfl⟩ := compared_cell active left right test ordinary
  obtain ⟨s1,⟨call,l1,p1⟩ | ⟨reason,call,stop⟩⟩ := b.compute width here paid checked
  case inr =>
    exact ⟨_,.basic (.comparison checked.writes),s1,.inr ⟨reason,h,by
      simp [pairCall,steps.try_compare_values,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],heapExtends_refl _,valid,stop⟩⟩
  obtain ⟨_,charge,next,ret⟩ := b.collect.single (length := 0) (d := .Bool t)
    width l1 p1 trivial (by omega) le_rfl make
  refine ⟨_,.basic (.append (.comparison checked.writes) (.operands (.cell (Nat.zero_le _) charge))),next,?_⟩
  rw [← List.append_assoc]
  simp only [pairCall,steps.try_compare_values,call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
    comparison,sc,heap.Heap.try_bool]
  rcases ret with ⟨done,passed⟩ | ⟨reason,denied,stop⟩
  · exact .inl ⟨by simp [done,uncurry],passed⟩
  · exact .inr ⟨reason,h,by simp [denied,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from],heapExtends_refl _,valid,stop⟩

theorem StrictHost.binary (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h) (room : h.cells.val.length + 5 ≤ Usize.max)
    (frame : FrameRep ctx.program.exprs.nodes.val h p.frame.val Φ)
    (stored : Lists.MemoReads ctx.program.exprs.nodes.val h memo entries)
    (args : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val) (es.val.map (·.val)) xs)
    (two : es.val.length = 2) (mode : PairMode ctx entries Φ op xs kind)
    (plain : steps.step_prim ctx h memo p op es keep = ok (answer,dst)) :
    ∃ writes, StrictCost h.cells.val.length es.val.length 0 (.Primitive op) writes ∧ ∃ next,
      (steps.try_step_pair host h memo p kind es keep state = ok (.Ok answer,dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps.try_step_pair host h memo p kind es keep state =
        ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  rcases compared_inputs wf frame stored args two plain with
    ⟨q,miss,rfl,rfl⟩ | ⟨a,d,x,y,rs,v,hit,left,right,gets,reads,rfl,ordinary⟩
  · exact ⟨[],.basic (.comparison .empty),state,.inl ⟨by simp [steps.try_step_pair,miss],by simpa using here,by simpa using paid⟩⟩
  unfold steps.try_step_pair
  rw [hit,bind_ok]
  cases keep with
  | false =>
    simp only [Bool.false_eq_true,ite_false,ok.injEq] at reads
    subst rs
    obtain ⟨_,bill,next,call⟩ := b.paired width here paid env wf frame room mode left right gets ordinary
    rw [← two] at bill
    refine ⟨_,bill,next,?_⟩
    rcases call with ⟨done,passed⟩ | ⟨reason,partialHeap,denied,ext,wf2,stop⟩
    · refine .inl ⟨?_,passed⟩
      cases kind <;> cases a <;> cases d <;> simp [pairCall] at done <;>
        simp [done,lift,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · refine .inr ⟨reason,partialHeap,?_,ext,wf2,stop⟩
      cases kind <;> cases a <;> cases d <;> simp [pairCall] at denied <;>
        simp [denied,lift,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  | true =>
    simp only [ite_true,eval.reads.places_of] at reads
    obtain ⟨s1,⟨buffer,l1,p1⟩ | ⟨reason,buffer,bytes,denied⟩⟩ :=
      CopyTrace.checked_fresh b.places width ⟨here,paid⟩ es.len
    all_goals change plan.premises.TableBuffer.Blanket.fresh outcome.Place host state es.len = _ at buffer
    case inr =>
      refine ⟨_,.basic (.fresh b.placeSize),s1,.inr ⟨reason,h,?_,heapExtends_refl _,wf.2.2.1,?_⟩⟩
      · simp [buffer,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      · rw [Slice.len_val] at denied
        rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
    rw [Slice.len_val] at l1 p1
    obtain ⟨_,bill,next,call⟩ := b.paired width l1 p1 env wf frame room mode left right gets ordinary
    rw [← two] at bill
    refine ⟨_,StrictCost.prepend (.fresh b.placeSize) bill,next,?_⟩
    rw [← List.append_assoc]
    simp only [ite_true,buffer,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,reads]
    rcases call with ⟨done,passed⟩ | ⟨reason,partialHeap,denied,ext,wf2,stop⟩
    · refine .inl ⟨?_,passed⟩
      cases kind <;> cases a <;> cases d <;> simp [pairCall] at done <;> simp [done,uncurry,lift]
    · refine .inr ⟨reason,partialHeap,?_,ext,wf2,stop⟩
      cases kind <;> cases a <;> cases d <;> simp [pairCall] at denied <;>
        simp [denied,uncurry,lift,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]

end Lemma.Ir.Execution
