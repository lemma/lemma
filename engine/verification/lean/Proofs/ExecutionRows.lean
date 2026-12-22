module
public import Proofs.ExecutionStrict
public import Proofs.ExecutionApplication
public import Proofs.Steps.GivenReadsTop
public import Proofs.Machine.SuppliedLeaf

/-! A supplied row count creates a list at the member path. Each position
is published only after constructing the path, instance, value and thunk.
On a refusal the caller keeps the heap prefix, including any earlier rows. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {nodes : List ir.program.Node}
    {bound base : Nat} {lp i definition n id : Usize}

abbrev RowCost (bound : Nat) := RowWrites bound (Collection bound)

theorem row_layout {bits events work} (record : RowCost bound events) (le : bound ≤ work)
    (cells : (work + 4) * 96 < 2 ^ (bits - 1))
    (items : max 65536 (work + 1) * 16 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  induction record with
  | empty => simp [Addressable]
  | @piece n size writes len small store =>
    exact store.layout (by omega)
      (lt_of_le_of_lt (Nat.mul_le_mul (max_le_max (le_refl _) (by omega)) small) items)
  | append _ _ x y => exact Addressable.append x y

theorem StrictHost.row_step (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (room : h.cells.val.length + 5 ≤ Usize.max)
    (le : h.cells.val.length + 4 ≤ bound) (row : RowStep nodes definition lp i h id out) :
    ∃ writes, RowCost bound writes ∧ ∃ next,
      (given.try_row (steps.ApplicationBuffer.Blanket host) h definition lp i state =
        ok (.Ok id,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, given.try_row (steps.ApplicationBuffer.Blanket host) h definition lp i state =
        ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap nodes partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨path,h2,inst,h3,v,h4,push,g2,make,g3,value,g4,ready,g5⟩ := row
  have two := g2.2.2.1
  have three := g3.2.2.1
  have four := g4.2.2.1
  simp only [given.try_row,
    steps.ApplicationBuffer.Blanket.extend,heap.Heap.try_path_push]
  obtain ⟨_,c1,s1,⟨call1,live1,pass1⟩ | ⟨reason,call1,stop⟩⟩ :=
    b.collect.single (d := .PathPush lp (.Position i)) (bound := bound) (length := 0)
      width here paid trivial (by omega) (by omega) push
  all_goals have cost1 : RowCost bound _ := .piece (Nat.zero_le _) (by decide) c1
  case inr =>
    refine ⟨_,cost1,s1,.inr ⟨reason,h,?_,heapExtends_refl _,valid,stop⟩⟩
    simp [call1,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [call1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    steps.ApplicationBuffer.Blanket.instance,heap.Heap.try_instance]
  obtain ⟨_,c2,s2,⟨call2,live2,pass2⟩ | ⟨reason,call2,stop⟩⟩ :=
    b.arguments.complete (bound := bound) (length := 0) width live1 pass1
      (by omega) (by omega) g2.2.1.inv.few.2.2.2.2.1 (by simp [deref_val,alloc.vec.Vec.new])
      (instance_payload definition path (alloc.vec.Vec.new heap.Arg).deref) make
  all_goals have cost2 := cost1.append (.piece (Nat.zero_le _) (by decide) c2)
  case inr =>
    refine ⟨_,cost2,s2,.inr ⟨reason,h2,?_,g2.1,g2.2.1,by rwa [← List.append_assoc]⟩⟩
    simp [call2,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  rw [List.append_assoc] at live2 pass2
  simp only [call2,uncurry,bind_ok,steps.ApplicationBuffer.Blanket.value,heap.Heap.try_inst]
  obtain ⟨_,c3,s3,⟨call3,live3,pass3⟩ | ⟨reason,call3,stop⟩⟩ :=
    b.collect.single (d := .Inst inst) (bound := bound) (length := 0)
      width live2 pass2 trivial (by omega) (by omega) value
  all_goals have cost3 := cost2.append (.piece (Nat.zero_le _) (by decide) c3)
  case inr =>
    refine ⟨_,cost3,s3,.inr ⟨reason,h3,?_,(g2.trans g3).1,g3.2.1,by rwa [← List.append_assoc]⟩⟩
    simp [call3,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  rw [List.append_assoc] at live3 pass3
  simp only [call3,uncurry,bind_ok,steps.ListBuffer.Blanket.ready,heap.Heap.try_ready]
  obtain ⟨_,c4,s4,last⟩ := b.collect.single (d := .Ready v) (bound := bound) (length := 0)
    width live3 pass3 trivial (by omega) (by omega) ready
  refine ⟨_,cost3.append (.piece (Nat.zero_le _) (by decide) c4),s4,?_⟩
  rw [← List.append_assoc]
  rcases last with ⟨done,alive,pass⟩ | ⟨reason,denied,stop⟩
  · exact .inl ⟨by simp [done,uncurry],alive,pass⟩
  · exact .inr ⟨reason,h4,by simp [denied,uncurry],((g2.trans g3).trans g4).1,g4.2.1,stop⟩


theorem StrictHost.row_loop (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {th final : alloc.vec.Vec Usize} {j : Usize}
    (room : base + 4 * n.val + 2 ≤ Usize.max) (le : base + 4 * n.val ≤ bound)
    (run : RowRun nodes base definition n lp h th j out final) :
    ∃ writes, RowCost bound writes ∧ ∃ next,
      (given.try_rows_list_loop (steps.ApplicationBuffer.Blanket host) h definition n state
        lp th j none = ok (out,next,final,none) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap kept,
        given.try_rows_list_loop (steps.ApplicationBuffer.Blanket host) h definition n state
          lp th j none = ok (partialHeap,next,kept,some reason) ∧ HeapExtends h partialHeap ∧
          WfHeap nodes partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  induction run generalizing state prior with
  | finish done =>
    refine ⟨[],.empty,state,.inl ⟨?_,by simpa using here,by simpa using paid⟩⟩
    unfold given.try_rows_list_loop
    rw [loop.eq_1]
    simp [given.try_rows_list_loop.body,done]
  | @next h th j i id dst th' out final lt inc _ size valid step push _ ih =>
    have jlt : j.val < n.val := by scalar_tac
    obtain ⟨_,cost,t,⟨call,active,granted⟩ | ⟨why,part,call,ext,wf,stop⟩⟩ :=
      b.row_step (bound := bound) width here paid valid (by omega) (by omega) step
    · obtain ⟨_,more,u,result⟩ := ih active granted
      obtain ⟨_,_,_,_,_,_,_,g2,_,g3,_,g4,_,g5⟩ := step
      have ext := (((g2.trans g3).trans g4).trans g5).1
      refine ⟨_,.append cost more,u,?_⟩
      rw [← List.append_assoc]
      rcases result with ⟨finish,alive,pass⟩ | ⟨reason,partialHeap,kept,finish,grows,wf,stop⟩
      · refine .inl ⟨?_,alive,pass⟩
        unfold given.try_rows_list_loop
        rw [loop.eq_1]
        dsimp only
        rw [given.try_rows_list_loop.body]
        simp only [lt,ite_true,core.option.Option.is_none,Option.isNone_none,inc,call,
          bind_ok,uncurry,push]
        exact finish
      · refine .inr ⟨reason,partialHeap,kept,?_,heapExtends_trans ext grows,wf,stop⟩
        unfold given.try_rows_list_loop
        rw [loop.eq_1]
        dsimp only
        rw [given.try_rows_list_loop.body]
        simp only [lt,ite_true,core.option.Option.is_none,Option.isNone_none,inc,call,
          bind_ok,uncurry,push]
        exact finish
    · refine ⟨_,cost,t,.inr ⟨why,part,th,?_,ext,wf,stop⟩⟩
      unfold given.try_rows_list_loop
      rw [loop.eq_1]
      dsimp only
      rw [given.try_rows_list_loop.body]
      simp only [lt,ite_true,core.option.Option.is_none,Option.isNone_none,inc,call,
        bind_ok,uncurry]
      rw [loop.eq_1]
      simp [given.try_rows_list_loop.body,lt,core.option.Option.is_none]


theorem StrictHost.row_list (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {src : given.Sup} (valid : WfHeap nodes h)
    (room : h.cells.val.length + 4 * n.val + 16 < Usize.max)
    (le : h.cells.val.length + 4 * n.val + 2 ≤ bound)
    (rows : RowList nodes h src definition n id out) :
    ∃ writes, RowCost bound writes ∧ ∃ next,
      (given.try_rows_list (steps.ApplicationBuffer.Blanket host) h src definition n state =
        ok (.Ok id,out,next) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap,
        given.try_rows_list (steps.ApplicationBuffer.Blanket host) h src definition n state =
          ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
          WfHeap nodes partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨parent,lp,first,last,thunks,base,path,g,run,ext,wf,few,len,value⟩ := rows
  have one := g.2.2.1
  simp only [given.try_rows_list,base,steps.ApplicationBuffer.Blanket.extend,
    heap.Heap.try_path_push,bind_ok]
  obtain ⟨_,c1,s1,⟨call1,live1,pass1⟩ | ⟨reason,call1,stop⟩⟩ :=
    b.collect.single (d := .PathPush parent (.Label src.label)) (bound := bound) (length := 0)
      width here paid trivial (by omega) (by omega) path
  all_goals have cost1 : RowCost bound _ := .piece (Nat.zero_le _) (by decide) c1
  case inr =>
    refine ⟨_,cost1,s1,.inr ⟨reason,h,?_,heapExtends_refl _,valid,stop⟩⟩
    simp [call1,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [call1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨s2,⟨call2,live2,pass2⟩ | ⟨reason,call2,bytes,denied⟩⟩ :=
    CopyTrace.checked_fresh b.collect.fresh width ⟨live1,pass1⟩ n
  all_goals
    change plan.premises.TableBuffer.Blanket.fresh Usize host s1 n = _ at call2
    have cost2 := cost1.append (.piece (show n.val ≤ bound by omega) (show 8 ≤ 16 by decide)
      (.start b.collect.itemSize))
  case inr =>
    refine ⟨_,cost2,s2,.inr ⟨reason,first,?_,g.1,g.2.1,?_⟩⟩
    · simp [call2,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rw [← List.append_assoc]
      rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
  rw [List.append_assoc] at live2 pass2
  simp only [call2,uncurry,bind_ok]
  obtain ⟨_,c3,s3,⟨call3,live3,pass3⟩ | ⟨reason,part,kept,call3,grows,good,stop⟩⟩ :=
    b.row_loop (bound := bound) width live2 pass2 (by omega) (by omega) run
  all_goals have cost3 := cost2.append c3
  case inr =>
    refine ⟨_,cost3,s3,.inr ⟨reason,part,?_,heapExtends_trans g.1 grows,good,
      by rwa [← List.append_assoc]⟩⟩
    simp [call3,uncurry]
  rw [List.append_assoc] at live3 pass3
  unfold cells.value_list at value
  obtain ⟨_,c4,s4,lastRun⟩ :=
    b.collect.complete (bound := bound) (length := n.val) width live3 pass3
      (by omega) (by omega) wf.inv.few.1 (by simp [deref_val,len]) (list_payload thunks.deref) value
  refine ⟨_,cost3.append (.piece (by omega) (by decide) c4),s4,?_⟩
  rw [← List.append_assoc]
  rcases lastRun with ⟨done,_,pass⟩ | ⟨reason,denied,stop⟩
  · exact .inl ⟨by
      simp [call3,steps.ListBuffer.Blanket.list,heap.Heap.try_list,done,uncurry],pass⟩
  · exact .inr ⟨reason,last,by
      simp [call3,steps.ListBuffer.Blanket.list,heap.Heap.try_list,denied,uncurry],
      heapExtends_trans g.1 ext,wf,stop⟩


private theorem row_member {ctx : context.Ctx} {src : given.Sup}
    {rv cursor : Usize} {known : given.KnownPaths} {memo : outcome.Memo}
    {c : Ctx} {d l count : Nat} {t : Ty}
    (typed : TyRep src.ty t) (shape : Shape c d l t (.rows count))
    (node : ctx.request.values.val[rv.val]? = some (.Rows n)) :
    ∃ definition dd, NatRep definition dd ∧ context.Ctx.row_definition src.ty = ok (some definition) ∧
      given.reads_top ctx h memo known src rv cursor = given.rows_list h src definition n := by
  cases shape with
  | @rowsInst dd _ =>
    cases type : src.ty <;> rw [type] at typed
    case List e =>
      cases e
      case Inst ds =>
        have set : SetRep ds {dd} := typed
        obtain ⟨u,single,eq⟩ := gvr_set_single set
        have index : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) ds
            0#usize = ok u := vec_index_ok (by simp [single])
        have len : ds.len = 1#usize := by apply UScalar.eq_of_val_eq; simp [single]
        have lt := set.2.1 u.val (by simp [ids,single])
        rw [eq] at lt
        refine ⟨u,dd,⟨eq,lt_of_lt_of_le lt nodeLimit_room.2⟩,?_,?_⟩
        · simp [context.Ctx.row_definition,len,index]
        · simp [given.reads_top,vec_index_ok node,given.shape_top,given.try_shape_top,
            type,len,index,given.direct_shape,uncurry]
      all_goals exact False.elim typed
    all_goals exact False.elim typed
  | @rowsRow dd _ =>
    cases type : src.ty <;> rw [type] at typed
    case List e =>
      cases e
      case Row u =>
        have hd : u.val = dd ∧ dd < nodeLimit := typed
        refine ⟨u,dd,⟨hd.1,lt_of_lt_of_le hd.2 nodeLimit_room.2⟩,rfl,?_⟩
        simp [given.reads_top,vec_index_ok node,given.shape_top,given.try_shape_top,
          type,given.direct_shape,uncurry]
      all_goals exact False.elim typed
    all_goals exact False.elim typed

theorem StrictHost.supplied_rows (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {ctx : context.Ctx} {src : given.Sup} {rv : Usize}
    {c : Ctx} {Φ : Frame} {l : Nat} {t : Ty} {value : ReqVal}
    (prog : WfExprs ctx.program.exprs.nodes.val)
    (valid : WfHeap ctx.program.exprs.nodes.val h) (small : CellsSmall h)
    (room : HeapStepRoom h) (le : h.cells.val.length + value.cost ≤ bound)
    (member : SupRep ctx.program.exprs.nodes.val h src Φ Φ.instance l t)
    (rep : ReqValRep ctx.request.values.val h rv.val value)
    (fit : ReqStepRoom value) (shape : Shape c Φ.instance.definition l t value)
    (node : ctx.request.values.val[rv.val]? = some (.Rows n))
    (known : given.KnownPaths) (cursor : Usize) (memo : outcome.Memo) :
    ∃ writes, RowCost bound writes ∧ ∃ next,
      (∃ id out, given.try_supplied_rows host h src n state = ok (.Ok id,out,next) ∧
        given.reads_top ctx h memo known src rv cursor =
          ok (.Done (alloc.vec.Vec.new _) (.Val id),out) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, given.try_supplied_rows host h src n state =
        ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  cases rep with
  | bool get | num get | text get | amount get | ratio get | range get | list get =>
    rw [node] at get
    cases Option.some.inj get
  | @rows _ n' count get first =>
  rw [node] at get
  cases Option.some.inj get
  obtain ⟨definition,dd,hd,which,direct⟩ :=
    row_member (h := h) (memo := memo) (known := known) (cursor := cursor)
      member.2.2.2.2.2 shape node
  have few : count ≤ stepRoom := fit _ .refl
  have slack := room.slack
  have eq := first.1
  simp only [ReqVal.cost] at le
  obtain ⟨id,out,trace,_⟩ := gvr_row_run (Lemma.Machine.gvInternAt_of prog) valid small member hd first few
    (by omega)
  simp only [given.try_supplied_rows,which,bind_ok,direct,trace.direct]
  obtain ⟨_,charge,next,attempt⟩ := b.row_list (bound := bound) width here paid valid
    (by omega) (by omega) trace
  refine ⟨_,charge,next,?_⟩
  rcases attempt with ⟨call,pass⟩ | refusal
  · exact .inl ⟨id,out,call,rfl,pass⟩
  · exact .inr refusal

end Lemma.Ir.Execution
