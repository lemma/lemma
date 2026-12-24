module
public import Proofs.ExecutionBodies
public import Proofs.ExecutionAggregate

public import Proofs.ExecutionStrictResult
public import Proofs.Steps.ListsBTail

/-! Sorting and filtering share the scan and preserve the original thunks.
The same scan supplies the operands of sums and products. A violation
among the operands returns before selection or arithmetic begins. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {nodes : List ir.program.Node}
    {limit : Nat} {es : List Entry} {memo : outcome.Memo} {place : outcome.Place}
    {a b : Usize} {Φ : Frame} {le be : Expr} {step : outcome.Stepped}

open Lemma.Link.Merge

theorem StrictHost.sort {ts vs : alloc.vec.Vec Usize} {ys : List Thunk} {xs : List Value}
    {d : Bool} {dst : alloc.vec.Vec Usize}
    (c : StrictHost host m live) (width : m.bits = Usize.numBits)
    (here : live state prior) (paid : Passed m prior)
    (thunks : List.Forall₂ (ThunkRep nodes h) (ids ts) ys)
    (values : List.Forall₂ (ValueRep nodes h) (ids vs) xs)
    (short : ys.length ≤ limit)
    (ordinary : lists.sort_thunks h d ts.deref vs.deref = ok dst) :
    dst.deref.len.val ≤ limit ∧ ∃ writes, SelectionWrites h.cells.val.length limit writes ∧
      ∃ next, (lists.try_sort_thunks (plan.premises.TableBuffer.Blanket U32 host)
        (plan.premises.TableBuffer.Blanket Usize host) h d ts.deref vs.deref state =
          ok (.Ok dst,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, lists.try_sort_thunks (plan.premises.TableBuffer.Blanket U32 host)
        (plan.premises.TableBuffer.Blanket Usize host) h d ts.deref vs.deref state =
          ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨b,kind,same⟩ := spec_imp_exists (of_one_kind_spec h nodes vs.deref xs (s1_vals_of values))
  have one : OneKind xs := by
    apply same.mp
    cases b
    · simp [lists.sort_thunks,lists.try_sort_thunks,kind] at ordinary
    · rfl
  obtain ⟨ref,run,meaning⟩ := SortHost.result (try_sort_thunks_spec h nodes d ts.deref vs.deref ys xs
    (lb_thunks_rep thunks) (s1_vals_of values) one short
    (SortHost.begin_call (c := SortHost.direct) (prior := []) (s := ()) trivial))
  simp only [SortHost.direct] at run
  simp only [lists.sort_thunks,run,uncurry,bind_ok] at ordinary
  cases ok_injective ordinary
  obtain ⟨n,len,kept,_⟩ := meaning.2
  refine ⟨by simpa [deref_val] using (show dst.val.length ≤ limit by omega),?_⟩
  let runner : SortHost M := ⟨CopyTrace.checked m live, c.stride.val,
    plan.premises.TableBuffer.Blanket U32 host,plan.premises.TableBuffer.Blanket Usize host,
    CopyTrace.checked_fresh c.magnitudes.fresh width,CopyTrace.checked_fresh c.collect.fresh width⟩
  obtain ⟨⟨res,next⟩,call,post⟩ := spec_imp_exists (try_sort_thunks_spec h nodes d ts.deref vs.deref ys xs
    (lb_thunks_rep thunks) (s1_vals_of values) one short
    (SortHost.begin_call (c := runner) (prior := prior) (s := state) ⟨here,paid⟩))
  cases res with
  | Err reason =>
    obtain ⟨writes,bill,bytes,bad⟩ := post
    refine ⟨_,.sort le_rfl c.collect.itemSize bill,next,.inr ⟨reason,call,?_⟩⟩
    rcases bad with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
  | Ok result =>
    obtain ⟨⟨writes,bill,active⟩,selected⟩ := post
    cases selected.unique meaning
    exact ⟨_,.sort le_rfl c.collect.itemSize bill,next,.inl ⟨call,active⟩⟩


def ElementCharge (kind : steps_lists.Kind) (bound limit : Nat) (writes : List Event) : Prop :=
  match kind with
  | .Sum _ | .Product => FoldStepWrites bound limit writes
  | .Filter | .Sort _ => SelectionWrites bound limit writes

theorem ElementCharge.scan {bound limit writes} (kind : steps_lists.Kind)
    (cost : SelectionWrites bound limit writes) : ElementCharge kind bound limit writes := by
  cases kind <;> first | exact cost | exact FoldStepWrites.initial cost

def FoldExpression (kind : steps_lists.Kind) (op le be : Expr) : Prop :=
  match kind with
  | .Sum ty => ∃ T, op = .sum le be T ∧ ElemRep ty T
  | .Product => op = .product le be
  | .Filter | .Sort _ => True

theorem StrictHost.elementwise_step {op : Expr} {kind : steps_lists.Kind} {env : Ctx} {ctx : context.Ctx} {cursor : Usize} (c : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap ctx.program.exprs.nodes.val h) (program : WfExprs ctx.program.exprs.nodes.val) (stored : MemoReads ctx.program.exprs.nodes.val h memo es)
    (frame : FrameRep ctx.program.exprs.nodes.val h place.frame.val Φ) (src : ExprRep ctx.program.exprs.nodes.val a.val le)
    (code : ExprRep ctx.program.exprs.nodes.val b.val be) (oper : ExprRep ctx.program.exprs.nodes.val place.expr.val op)
    (model : StepEnvCore ctx h env memo es) (side : StepSide env (Memo.ofEntries es) ⟨Φ,op⟩)
    (shape : FoldExpression kind op le be)
    (room : HeapStepRoom h) (small : CellsSmall h)
    (sizes : ∀ q o, Memo.ofEntries es q = some o → o.listLen ≤ limit)
    (ordinary : steps_lists.step_elementwise ctx h memo place {l := a,expr := b}
      kind cursor = ok (step,out)) :
    ∃ writes, ElementCharge kind h.cells.val.length limit writes ∧ ∃ next,
      (steps_lists.try_elementwise host ctx h memo place (⟨a,b⟩,kind) cursor state =
        ok (.Ok step,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps_lists.try_elementwise host ctx h memo place (⟨a,b⟩,kind) cursor state = ok (.Err reason,partialHeap,next) ∧
        HeapExtends h partialHeap ∧ WfHeap ctx.program.exprs.nodes.val partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  unfold steps_lists.step_elementwise at ordinary
  simp only [steps_lists.try_elementwise]
  obtain ⟨⟨rows,mid,u⟩,readAll,rest⟩ := (bind_eq_ok ..).mp ordinary
  cases rows with
  | Err => simp [uncurry] at rest
  | Ok rows =>
  obtain ⟨_,charge,next,call⟩ := c.bodies (absorb := none)
    width here paid valid program stored frame src code oper room small sizes readAll
  rcases call with ⟨run,active,pass,post⟩ | ⟨reason,partialHeap,run,ext,wf,denied⟩
  case inr =>
    refine ⟨_,.scan kind (.bodies charge),next,.inr ⟨reason,partialHeap,?_,ext,wf,denied⟩⟩
    simp [run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases rows with
  | Return step =>
    cases ok_injective rest
    exact ⟨_,.scan kind (.bodies charge),next,.inl ⟨rfl,active,pass⟩⟩
  | Ready ts reads os =>
  obtain ⟨same,few,⟨xs,reps,readRows⟩,ys,hys,short⟩ := post
  subst mid
  have space := (ListRoom.of_stepRoom room small).slack
  have reps' : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val h) os.deref.val xs := by rwa [deref_val]
  obtain ⟨s,h1,strict,_,relation⟩ := s1_spec_exists_pair (s1_strict valid (by omega) os.deref reps')
  simp only [strict,bind_ok,uncurry] at rest
  obtain ⟨_,bill,s2,checked⟩ := c.result width active pass valid (by omega) reps' strict
  have cost := SelectionWrites.append (.bodies charge) (.operands (by rwa [deref_val]) bill)
  rcases checked with ⟨check,live2,paid2⟩ | ⟨reason,check,stop⟩
  case inr =>
    refine ⟨_,.scan kind cost,s2,.inr ⟨reason,h,?_,heapExtends_refl _,valid,by rwa [← List.append_assoc]⟩⟩
    simp [check,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  rw [List.append_assoc] at live2 paid2
  simp only [check,uncurry,bind_ok]
  cases s with
  | Violation o =>
    cases ok_injective rest
    exact ⟨_,.scan kind cost,s2,.inl ⟨rfl,live2,paid2⟩⟩
  | Values vs =>
  have same := s1_strict_values_heap strict
  subst h1
  obtain ⟨vs',allValues,values⟩ := relation
  have size : vs.deref.val.length ≤ limit := by
    have length := values.length_eq
    simp only [ids,List.length_map] at length
    rw [deref_val,length,s1_mapM_value_length allValues,← reps.length_eq]
    exact few
  have pre : PurePre ctx h env :=
    ⟨model.1.1,model.2.1.1,valid,model.2.2.2.1,small,model.2.1.2.2.2.2⟩
  have slack : h.cells.val.length + 18 ≤ Usize.max := by omega
  cases kind with
  | Sum ty =>
    obtain ⟨T,form,rep⟩ := shape
    subst op
    obtain ⟨x,ts,hit,list,gets⟩ := readRows rfl
    have typed := side.sum le be T rfl x ts xs vs' hit list gets allValues
    obtain ⟨⟨result,dst⟩,computation,eq⟩ := (bind_eq_ok ..).mp rest
    cases result with
    | none => simp [uncurry] at eq
    | some answer =>
      cases ok_injective eq
      obtain ⟨_,charges,s3,checked⟩ := c.sum_out width live2 paid2 model.1 model.2.1 pre frame
        slack rep typed (s1_vals_of values) computation
      refine ⟨_,FoldStepWrites.finish size cost charges,s3,?_⟩
      rw [← List.append_assoc]
      rcases checked with ⟨run,pass⟩ | ⟨reason,partialHeap,run,ext,wf,stop⟩
      · exact .inl ⟨by simp [run,uncurry],pass⟩
      · exact .inr ⟨reason,partialHeap,by simp [run,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from],ext,wf,stop⟩
  | Product =>
    change op = .product le be at shape
    subst op
    obtain ⟨x,ts,hit,list,gets⟩ := readRows rfl
    obtain ⟨T,typed⟩ := side.product le be rfl x ts xs vs' hit list gets allValues
    obtain ⟨⟨result,dst⟩,computation,eq⟩ := (bind_eq_ok ..).mp rest
    cases result with
    | none => simp [uncurry] at eq
    | some answer =>
      cases ok_injective eq
      obtain ⟨_,charges,s3,checked⟩ := c.product_out width live2 paid2 model.1 model.2.1 pre frame
        slack typed (s1_vals_of values) computation
      refine ⟨_,FoldStepWrites.finish size cost charges,s3,?_⟩
      rw [← List.append_assoc]
      rcases checked with ⟨run,pass⟩ | ⟨reason,partialHeap,run,ext,wf,stop⟩
      · exact .inl ⟨by simp [run,uncurry],pass⟩
      · exact .inr ⟨reason,partialHeap,by simp [run,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from],ext,wf,stop⟩
  | «Sort» d =>
    unfold ElementCharge
    obtain ⟨sorted,sortCall,finish⟩ := (bind_eq_ok ..).mp rest
    obtain ⟨⟨id,dst⟩,make,eq⟩ := (bind_eq_ok ..).mp finish
    cases ok_injective eq
    unfold cells.value_list at make
    obtain ⟨length,_,bill,s3,checked⟩ := c.sort width live2 paid2 hys values short sortCall
    have reserved := cost.append bill
    rcases checked with ⟨run,live3,paid3⟩ | ⟨reason,run,denied⟩
    case inr =>
      refine ⟨_,reserved,s3,.inr ⟨reason,h,?_,heapExtends_refl _,valid,by rwa [← List.append_assoc]⟩⟩
      simp [run,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    obtain ⟨_,last,s4,done⟩ := c.collect.complete (bound := h.cells.val.length)
      width live3 paid3 (by omega) le_rfl valid.inv.few.1 rfl (list_payload sorted.deref) make
    refine ⟨_,.append reserved (.keep length last),s4,?_⟩
    rw [← List.append_assoc,← List.append_assoc]
    rcases done with ⟨complete,paid4⟩ | ⟨reason,complete,denied⟩
    · exact .inl ⟨by simp [run,heap.Heap.try_list,complete,uncurry],paid4⟩
    · exact .inr ⟨reason,h,by simp [run,heap.Heap.try_list,complete,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],heapExtends_refl _,valid,denied⟩
  | Filter =>
  unfold ElementCharge
  obtain ⟨kept,keepRun,filtered⟩ := spec_imp_exists (lb_keep_loop_spec h ts.deref vs.deref
    ys vs' (lb_thunks_rep hys) (s1_vals_of values) (alloc.vec.Vec.new _) 0#usize
    (by simp) (by simp [ids,Ir.keep]))
  have keepLe : kept.deref.len.val ≤ limit := by
    have sub : (Ir.keep ys vs').length ≤ ys.length := by
      unfold Ir.keep
      exact (List.length_filterMap_le _ _).trans (by simp)
    simpa [ids,deref_val] using (filtered.length_eq.le.trans (sub.trans short))
  have count : (alloc.vec.Vec.len ts).val ≤ limit := by
    have eq := hys.length_eq
    simpa [ids,eq] using (show (ids ts).length ≤ limit by rwa [eq])
  simp only [lists.keep,keepRun,bind_ok] at rest
  obtain ⟨⟨id,dst⟩,make,eq⟩ := (bind_eq_ok ..).mp rest
  cases ok_injective eq
  unfold cells.value_list at make
  obtain ⟨s3,buf⟩ := CopyTrace.checked_fresh c.collect.fresh width ⟨live2,paid2⟩ ts.len
  have reserved := cost.append (.keep count (.start c.collect.itemSize))
  rcases buf with ⟨start,live3,paid3⟩ | ⟨reason,start,bytes,denied⟩
  all_goals change plan.premises.TableBuffer.Blanket.fresh Usize host s2 ts.len = _ at start
  case inr =>
    refine ⟨_,reserved,s3,.inr ⟨reason,h,?_,heapExtends_refl _,valid,?_⟩⟩
    · simp [start,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rw [← List.append_assoc]
      rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
  obtain ⟨_,last,s4,done⟩ := c.collect.complete (bound := h.cells.val.length)
    width live3 paid3 (by omega) le_rfl valid.inv.few.1 rfl (list_payload kept.deref) make
  refine ⟨_,.append reserved (.keep keepLe last),s4,?_⟩
  rw [← List.append_assoc,← List.append_assoc]
  rcases done with ⟨complete,paid4⟩ | ⟨reason,complete,denied⟩
  · exact .inl ⟨by simp [start,lists.keep,keepRun,heap.Heap.try_list,complete,uncurry],paid4⟩
  · exact .inr ⟨reason,h,by simp [start,lists.keep,keepRun,heap.Heap.try_list,complete,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from],
        heapExtends_refl _,valid,denied⟩

end Lemma.Ir.Execution
