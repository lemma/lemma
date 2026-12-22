module
public import Proofs.ExecutionRatio
public import Proofs.ExecutionInterval
public import Proofs.Machine.SuppliedRatio
public import Proofs.ExecutionJunction

/-! A supplied ratio interval carries the host history through both
conversions and either the comparison or the strict merge. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lemma.Machine Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx}
    {c : Ctx} {memo : outcome.Memo} {bound : Nat}

abbrev RatioRangeCost (bound : Nat) :=
  RatioRangeWrites bound RatioCost (fun n => StrictWrites n 2)

theorem RatioRangeCost.layout {bits work events}
    (record : RatioRangeCost bound events) (le : bound ≤ work)
    (cells : (work + 4) * 96 < 2 ^ (bits - 1))
    (items : max 65536 (work + 1) * 16 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  cases record with
  | left small lhs => exact lhs.layout (by omega) cells items
  | right one two lhs rhs =>
    exact (lhs.layout (by omega) cells items).append (rhs.layout (by omega) cells items)
  | finish one two three lhs rhs both =>
    exact ((lhs.layout (by omega) cells items).append (rhs.layout (by omega) cells items)).append
      (both.layout (work := work) (by omega) (by omega) (by omega) (by omega))

theorem StrictHost.ratio_pair (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (model : GvPure ctx h c) (room : h.cells.val.length + 2 ≤ Usize.max)
    {p q : outcome.Outcome} {x y : Outcome} {step : outcome.Stepped}
    (left : OutcomeRep ctx.program.exprs.nodes.val h p x)
    (right : OutcomeRep ctx.program.exprs.nodes.val h q y)
    (ordinary : gvrRangeFin h (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) p q = ok (step,out)) :
    ∃ o, step = .Done (alloc.vec.Vec.new _) o ∧
    ∃ writes, StrictWrites h.cells.val.length 2 writes ∧ ∃ next,
      (given.try_range_result host h p q state = ok (.Ok o,out,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes)) ∨
      ∃ reason, given.try_range_result host h p q state = ok (.Err reason,h,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  by_cases failure : S1IsVal p = false ∨ S1IsVal q = false
  · obtain ⟨o,done,merged⟩ := failed_pair (by omega) failure ordinary
    have same : given.try_range_result host h p q state = outcomes.try_combined host h
        (Array.to_slice (Array.make 2#usize [p,q])) state := by
      cases p <;> cases q <;> simp [given.try_range_result,lift_ok,S1IsVal] at failure ⊢
    rw [same]
    obtain ⟨_,charge,next,call⟩ := b.toJunctionHost.combined width here paid model.2.2.1 room
      (os := Array.to_slice (Array.make 2#usize [p,q])) (xs := [x,y])
      (by simp [Array.make,Array.to_slice,left,right]) merged 2
    exact ⟨o,done,_,.operands charge,next,call⟩
  cases left <;> cases right <;> simp only [S1IsVal,Bool.true_eq_false,or_false,or_true,
    not_true_eq_false] at failure
  rename_i a x left d y right
  obtain ⟨k,dst,ordered,_⟩ := s1_spec_exists_pair
    (gv_ordered_range model a d x y (by omega) left right)
  rw [value_pair (by omega) ordered] at ordinary
  cases ok_injective ordinary
  obtain ⟨_,charge,t,call⟩ := b.ordered_range (count := 2) width here paid room left right ordered
  refine ⟨_,rfl,_,charge,t,?_⟩
  rcases call with ⟨result,rest⟩ | ⟨reason,stop,bad⟩
  · exact .inl ⟨by simp [given.try_range_result,result,uncurry,core.result.Result.Insts.CoreOpsTry.branch],rest⟩
  · exact .inr ⟨reason,by simp [given.try_range_result,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from],bad⟩

theorem StrictHost.ratio_interval (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {es : List Entry} (model : StepEnvCore ctx h c memo es)
    {src : given.Sup} {Φ : Frame} {t : Ty} {label : Nat}
    (member : SupRep ctx.program.exprs.nodes.val h src Φ Φ.instance label t)
    (small : CellsSmall h) (room : h.cells.val.length + 64 ≤ Usize.max)
    {value : ReqVal} (le : h.cells.val.length + 23 ≤ bound)
    {rv a d : Usize} (rep : ReqValRep ctx.request.values.val h rv.val value)
    (shape : Shape c Φ.instance.definition label (.elem (.range (.measure .ratio))) value)
    (node : ctx.request.values.val[rv.val]? = some (.Range a d))
    (known : given.KnownPaths) :
    let call := given.try_ratio_range host ctx h src a d state
    let e := ir.syntax.Elem.Range (.Measure .Ratio)
    ∃ o out, given.shape_elem ctx known src e (.Range a d) = ok true ∧
      given.reads_elem ctx h memo known src e rv = ok (.Done (alloc.vec.Vec.new _) o,out) ∧
      Grew ctx.program.exprs.nodes.val h out 23 ∧
      (∃ x, OutcomeRep ctx.program.exprs.nodes.val out o x) ∧
    ∃ writes, RatioRangeCost bound writes ∧ ∃ next,
      (call = ok (.Ok o,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason part, call = ok (.Err reason,part,next) ∧ HeapExtends h part ∧
        WfHeap ctx.program.exprs.nodes.val part ∧ GrowthStop m (prior ++ writes) reason := by
  dsimp only
  obtain ⟨minimum,x,u,y,v,first,vx,second,vy⟩ := ratio_range_values rep shape node
  obtain ⟨p,h1,x1,readX,extX,sizeX,smallX,validX,left,_⟩ :=
    gvr_ratio (u := u) gvRatioUnitSize_proof model member vx rfl (by omega) small
  have m1 := ga_stepEnv_ext model extX validX
  obtain ⟨q,h2,y1,readY,extY,sizeY,smallY,validY,right,_⟩ :=
    gvr_ratio (u := v) gvRatioUnitSize_proof m1 (ga_supRep_ext extX member) vy rfl (by omega) smallX
  obtain ⟨test,read⟩ := ratio_range_read (memo := memo) (known := known)
    node first vx second vy readX readY
  have m2 := ga_stepEnv_ext m1 extY validY
  have limitX := extX.length_le
  have limitY := extY.length_le
  obtain ⟨s,out,ordinary,reads,stepValue,x,answer,ordered,ext,valid,few,size,represented,_⟩ :=
    s1_spec_exists_pair (gvr_range_fin gvRangeOut_proof (ga_pure m2 smallY) (by omega)
      (ra := alloc.vec.Vec.new _) (rb := alloc.vec.Vec.new _) (by simp [alloc.vec.Vec.new])
      (heapExtends_outcome extY left) right)
  have same : reads = alloc.vec.Vec.new _ := by
    apply alloc.vec.Vec.ext
    simpa [alloc.vec.Vec.new] using ordered
  rw [answer,same] at ordinary
  refine ⟨stepValue,out,test,read.trans ordinary,
    ⟨heapExtends_trans (heapExtends_trans extX extY) ext,valid,by omega,fun _ => few⟩,
    ⟨x,represented⟩,?_⟩
  simp only [given.try_ratio_range,vec_index_ok first,vec_index_ok second,bind_ok]
  obtain ⟨_,chargeX,s1,⟨callX,liveX,passX⟩ | ⟨why,part,callX,built,wf,stop⟩⟩ :=
    b.supplied_ratio width here paid model.1 model.2.1 member.1 (by omega) vx readX
  case inr =>
    refine ⟨_,.left (by omega) chargeX,s1,.inr ⟨why,part,?_,built,wf,stop⟩⟩
    simp [callX,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  simp only [callX,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨_,chargeY,s2,⟨callY,liveY,passY⟩ | ⟨why,part,callY,built,wf,stop⟩⟩ :=
    b.supplied_ratio width liveX passX m1.1 m1.2.1 (heapExtends_frame extX member.1)
      (by omega) vy readY
  case inr =>
    refine ⟨_,.right limitX (by omega) chargeX chargeY,s2,.inr
      ⟨why,part,?_,heapExtends_trans extX built,wf,by rwa [← List.append_assoc]⟩⟩
    simp [callY,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  rw [List.append_assoc] at liveY passY
  obtain ⟨o,finished,_,both,s3,attempt⟩ := b.ratio_pair width liveY passY
    (ga_pure m2 smallY) (by omega) (heapExtends_outcome extY left) right ordinary
  cases finished
  refine ⟨_,.finish limitX limitY (by omega) chargeX chargeY both,s3,?_⟩
  rw [← List.append_assoc]
  simp only [callY,bind_ok,uncurry]
  rcases attempt with ⟨grant,rest⟩ | ⟨why,deny,stop⟩
  · exact .inl ⟨grant,rest⟩
  · exact .inr ⟨why,h2,deny,heapExtends_trans extX extY,validY,stop⟩

theorem StrictHost.ratio_range (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {es : List Entry} (model : StepEnvCore ctx h c memo es)
    {src : given.Sup} {Φ : Frame} {t : Ty} {label : Nat}
    (member : SupRep ctx.program.exprs.nodes.val h src Φ Φ.instance label t)
    (small : CellsSmall h) (room : h.cells.val.length + 64 ≤ Usize.max)
    {value : ReqVal} (le : h.cells.val.length + value.cost ≤ bound)
    (ty : src.ty = .Elem (.Range (.Measure .Ratio)))
    {rv a d : Usize} (rep : ReqValRep ctx.request.values.val h rv.val value)
    (shape : Shape c Φ.instance.definition label t value)
    (node : ctx.request.values.val[rv.val]? = some (.Range a d))
    {known : given.KnownPaths} {cursor : Usize} {step : outcome.Stepped}
    (ordinary : given.reads_top ctx h memo known src rv cursor = ok (step,out)) :
    let call := given.try_ratio_range host ctx h src a d state
    ∃ o, step = .Done (alloc.vec.Vec.new _) o ∧
    ∃ writes, RatioRangeCost bound writes ∧ ∃ next,
      (call = ok (.Ok o,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason part, call = ok (.Err reason,part,next) ∧ HeapExtends h part ∧
        WfHeap ctx.program.exprs.nodes.val part ∧ GrowthStop m (prior ++ writes) reason := by
  dsimp only
  have typed := member.2.2.2.2.2
  rw [ty] at typed
  have typeEq := ratio_range_type typed
  rw [typeEq] at shape
  have minimum := (ratio_range_values rep shape node).1
  obtain ⟨o,dst,test,read,_,_,report⟩ :=
    b.ratio_interval (bound := bound) width here paid model member small room (by omega) rep shape node known
  have top : given.shape_top ctx known src (.Range a d) = ok true := by
    simpa only [given.shape_top,given.try_shape_top,ty,given.shape_elem] using test
  simp only [given.reads_top,vec_index_ok node,top,ty,ite_true,bind_ok,read] at ordinary
  cases ok_injective ordinary
  exact ⟨o,rfl,report⟩

end Lemma.Ir.Execution
