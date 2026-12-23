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
    {args : alloc.vec.Vec heap.Arg} (size : args.val.length ≤ bound)
    (valid : WfHeap nodes h) (room : h.cells.val.length + 5 ≤ Usize.max)
    (le : h.cells.val.length + 4 ≤ bound) (row : RowStep nodes definition lp i h args id out) :
    ∃ writes, RowCost bound writes ∧ ∃ next,
      (given.try_row (steps.ApplicationBuffer.Blanket host) h definition lp i args state =
        ok (.Ok id,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, given.try_row (steps.ApplicationBuffer.Blanket host) h definition lp i args state =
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
    b.arguments.complete (bound := bound) (length := args.val.length) width live1 pass1
      (by omega) (by omega) g2.2.1.inv.few.2.2.2.2.1 (by simp [deref_val])
      (instance_payload definition path args.deref) make
  all_goals have cost2 := cost1.append (.piece size (by decide) c2)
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


theorem StrictHost.capture_loop (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {ctx : context.Ctx} {src : given.Sup} {pairs : alloc.vec.Vec (Usize × Usize)}
    {args final : alloc.vec.Vec heap.Arg} {k : Usize}
    (valid : WfHeap ctx.program.exprs.nodes.val h)
    (room : out.cells.val.length + 2 ≤ Usize.max) (le : out.cells.val.length ≤ bound)
    (run : CaptureRun ctx src pairs h args k out final) :
    let call := given.owner_arguments_loop (steps.ApplicationBuffer.Blanket host)
      (cells.FrameBuffer.Blanket host) ctx.program ctx.annotations ctx.tables ctx.request
      h src.instance src.definition state pairs args k
    ∃ writes, RowCost bound writes ∧ ∃ next,
      (call = ok (.Ok final,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason part, call = ok (.Err reason,part,next) ∧ HeapExtends h part ∧
        WfHeap ctx.program.exprs.nodes.val part ∧ GrowthStop m (prior ++ writes) reason := by
  dsimp only
  induction run generalizing state prior with
  | @finish h a k done =>
    have ge : k ≥ pairs.len := by have := alloc.vec.Vec.len_val pairs; scalar_tac
    refine ⟨[],.empty,state,.inl ⟨?_,by simpa using here,by simpa using paid⟩⟩
    unfold given.owner_arguments_loop
    rw [loop.eq_1]
    simp [given.owner_arguments_loop.body,ge]
  | @next h a k x y e f h1 t h2 a' k' out final get read frame g1 pending g2 push inc tail ih =>
    have small : ¬ k ≥ pairs.len := by
      have := alloc.vec.Vec.len_val pairs
      obtain ⟨_,_⟩ := List.getElem?_eq_some_iff.mp get
      scalar_tac
    have first := g1.1.1.length_le
    have second := g2.1.1.length_le
    have last := tail.extends.1.length_le
    unfold given.owner_arguments_loop
    rw [loop.eq_1]
    dsimp only
    rw [given.owner_arguments_loop.body]
    simp only [small,ite_false,vec_index_ok get,bind_ok,uncurry,read,
      cells.FrameBuffer.Blanket.frame,heap.Heap.try_frame]
    obtain ⟨_,c1,s1,⟨call1,live1,pass1⟩ | ⟨reason,call1,stop⟩⟩ :=
      b.collect.single (d := .FrameRoot src.instance (some y)) (bound := bound) (length := 0)
        width here paid trivial (by omega) (by omega) frame
    all_goals have cost1 : RowCost bound _ := .piece (Nat.zero_le _) (by decide) c1
    case inr =>
      refine ⟨_,cost1,s1,.inr ⟨reason,h,?_,heapExtends_refl _,valid,stop⟩⟩
      simp [call1,uncurry,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]
    simp only [call1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      steps.ListBuffer.Blanket.pending,heap.Heap.try_pending]
    obtain ⟨_,c2,s2,⟨call2,live2,pass2⟩ | ⟨reason,call2,stop⟩⟩ :=
      b.collect.single (d := .Pending e f) (bound := bound) (length := 0)
        width live1 pass1 trivial (by omega) (by omega) pending
    all_goals have cost2 := cost1.append (.piece (Nat.zero_le _) (by decide) c2)
    case inr =>
      refine ⟨_,cost2,s2,.inr ⟨reason,h1,?_,g1.1,g1.2.1,by rwa [← List.append_assoc]⟩⟩
      simp [call2,uncurry,WorldId.from_err]
    rw [List.append_assoc] at live2 pass2
    obtain ⟨_,charge,next,attempt⟩ := ih live2 pass2 g2.2.1 room le
    refine ⟨_,cost2.append charge,next,?_⟩
    rw [← List.append_assoc]
    simp only [call2,uncurry,bind_ok,push,inc]
    rcases attempt with ⟨done,current,pass⟩ | ⟨why,part,denied,ext,wf,stop⟩
    · exact .inl ⟨done,current,pass⟩
    · exact .inr ⟨why,part,denied,heapExtends_trans (g1.trans g2).1 ext,wf,stop⟩

theorem StrictHost.capture (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {ctx : context.Ctx} {src : given.Sup} {decl : ir.program.Member}
    {args : alloc.vec.Vec heap.Arg}
    (valid : WfHeap ctx.program.exprs.nodes.val h)
    (room : out.cells.val.length + 2 ≤ Usize.max) (le : out.cells.val.length ≤ bound)
    (size : decl.row_arguments.val.length ≤ bound)
    (read : ctx.member src.definition src.label = ok (some decl))
    (run : CaptureRun ctx src decl.row_arguments h (alloc.vec.Vec.new heap.Arg) 0#usize out args) :
    let call := given.owner_arguments (steps.ApplicationBuffer.Blanket host)
      (cells.FrameBuffer.Blanket host) ctx h src state
    ∃ writes, RowCost bound writes ∧ ∃ next,
      (call = ok (.Ok args,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason part, call = ok (.Err reason,part,next) ∧ HeapExtends h part ∧
        WfHeap ctx.program.exprs.nodes.val part ∧ GrowthStop m (prior ++ writes) reason := by
  dsimp only
  simp only [given.owner_arguments,read,bind_ok]
  obtain ⟨t,⟨call,active,granted⟩ | ⟨reason,call,bytes,denied⟩⟩ :=
    CopyTrace.checked_fresh b.arguments.fresh width ⟨here,paid⟩ decl.row_arguments.len
  all_goals
    change plan.premises.TableBuffer.Blanket.fresh heap.Arg host state decl.row_arguments.len = _ at call
    have cost : RowCost bound _ := .piece size (show 16 ≤ 16 by decide) (.start b.arguments.itemSize)
  case inr =>
    refine ⟨_,cost,t,.inr ⟨reason,h,?_,heapExtends_refl _,valid,?_⟩⟩
    · simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]
    · rw [alloc.vec.Vec.len_val] at denied
      rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
  rw [alloc.vec.Vec.len_val] at active granted
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨_,charge,next,attempt⟩ := b.capture_loop width active granted valid room le run
  exact ⟨_,cost.append charge,next,by rwa [← List.append_assoc]⟩

theorem StrictHost.row_loop (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {ctx : context.Ctx} {src : given.Sup} {decl : ir.program.Member}
    {th final : alloc.vec.Vec Usize} {j : Usize} {dst : heap.Heap}
    (room : base + 4 * n.val + 2 ≤ Usize.max) (le : base + 4 * n.val ≤ bound)
    (size : decl.row_arguments.val.length ≤ bound)
    (read : ctx.member src.definition src.label = ok (some decl))
    (run : RowRun ctx src decl.row_arguments base definition n lp h th j out final)
    (wf : WfHeap ctx.program.exprs.nodes.val out)
    (few : out.cells.val.length ≤ base + 4 * n.val) (len : final.val.length = n.val)
    (value : cells.value_list out final = ok (id,dst)) :
    let call := given.try_rows_list_loop (steps.ApplicationBuffer.Blanket host)
      (cells.FrameBuffer.Blanket host) ctx.program ctx.annotations ctx.tables ctx.request
      h src.frame src.instance src.definition src.label src.ty definition n state lp th j
    ∃ writes, RowCost bound writes ∧ ∃ next,
      (call = ok (.Ok id,dst,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason part, call = ok (.Err reason,part,next) ∧ HeapExtends h part ∧
        WfHeap ctx.program.exprs.nodes.val part ∧ GrowthStop m (prior ++ writes) reason := by
  dsimp only
  induction run generalizing state prior with
  | @finish h th j done =>
    have ge : j ≥ n := by scalar_tac
    unfold given.try_rows_list_loop
    rw [loop.eq_1]
    unfold cells.value_list at value
    obtain ⟨_,charge,next,attempt⟩ :=
      b.collect.complete (bound := bound) (length := n.val) width here paid
        (by omega) (by omega) wf.inv.few.1 (by simp [deref_val,len]) (list_payload th.deref) value
    refine ⟨_,.piece (by omega) (by decide) charge,next,?_⟩
    rcases attempt with ⟨made,current,pass⟩ | ⟨reason,denied,stop⟩
    · exact .inl ⟨by
        simp [given.try_rows_list_loop.body,ge,steps.ListBuffer.Blanket.list,heap.Heap.try_list,
          made,uncurry],current,pass⟩
    · exact .inr ⟨reason,h,by
        simp [given.try_rows_list_loop.body,ge,steps.ListBuffer.Blanket.list,heap.Heap.try_list,
          denied,uncurry],heapExtends_refl _,wf,stop⟩
  | @next h th j i row mid args h' th' out final lt inc _ valid capture ready count eq step push _ ih =>
    have jlt : j.val < n.val := by scalar_tac
    have small : ¬ j ≥ n := by scalar_tac
    unfold given.try_rows_list_loop
    rw [loop.eq_1]
    dsimp only
    rw [given.try_rows_list_loop.body]
    simp only [small,ite_false]
    obtain ⟨_,start,t,⟨call1,live1,pass1⟩ | ⟨reason,part,call1,ext,wf',stop⟩⟩ :=
      b.capture width here paid valid (by omega) (by omega) size read capture
    case inr =>
      refine ⟨_,start,t,.inr ⟨reason,part,?_,ext,wf',stop⟩⟩
      simp [call1,uncurry,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]
    simp only [call1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,inc]
    obtain ⟨_,cost,u,⟨call2,live2,pass2⟩ | ⟨why,part,call2,ext,wf',stop⟩⟩ :=
      b.row_step (bound := bound) width live1 pass1 (by omega) ready (by omega) (by omega) step
    case inr =>
      refine ⟨_,start.append cost,u,.inr ⟨why,part,?_,heapExtends_trans capture.extends ext,wf',
        by rwa [← List.append_assoc]⟩⟩
      simp [call2,uncurry,WorldId.from_err]
    rw [List.append_assoc] at live2 pass2
    obtain ⟨_,more,v,result⟩ := ih live2 pass2 wf few len value
    refine ⟨_,(start.append cost).append more,v,?_⟩
    rw [← List.append_assoc]
    simp only [call2,uncurry,bind_ok,push]
    rcases result with ⟨finish,alive,pass⟩ | ⟨reason,part,finish,grows,well,stop⟩
    · exact .inl ⟨finish,alive,pass⟩
    · obtain ⟨_,_,_,_,_,_,_,g2,_,g3,_,g4,_,g5⟩ := step
      have ext := heapExtends_trans capture.extends (((g2.trans g3).trans g4).trans g5).1
      exact .inr ⟨reason,part,finish,heapExtends_trans ext grows,well,stop⟩


theorem StrictHost.row_list (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {ctx : context.Ctx} {src : given.Sup} {decl : ir.program.Member}
    (valid : WfHeap ctx.program.exprs.nodes.val h)
    (room : h.cells.val.length + 2 * decl.row_arguments.val.length + 4 * n.val + 16 < Usize.max)
    (le : h.cells.val.length + 2 * decl.row_arguments.val.length + 4 * n.val + 2 ≤ bound)
    (read : ctx.member src.definition src.label = ok (some decl))
    (rows : RowList ctx h src decl.row_arguments definition n id out) :
    let call := given.try_rows_list (steps.ApplicationBuffer.Blanket host)
      (cells.FrameBuffer.Blanket host) ctx h src definition n state
    ∃ writes, RowCost bound writes ∧ ∃ next,
      (call = ok (.Ok id,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, call = ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  dsimp only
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
  obtain ⟨_,c3,s3,result⟩ := b.row_loop (bound := bound) width live2 pass2
    (by omega) (by omega) (by omega) read run wf few len value
  refine ⟨_,cost2.append c3,s3,?_⟩
  rw [← List.append_assoc]
  rcases result with success | ⟨reason,part,denied,grows,good,stop⟩
  · exact .inl success
  · exact .inr ⟨reason,part,denied,heapExtends_trans g.1 grows,good,stop⟩

private theorem row_member {ctx : context.Ctx} {src : given.Sup}
    {rv cursor : Usize} {known : given.KnownPaths} {memo : outcome.Memo}
    {c : Ctx} {d l count : Nat} {t : Ty}
    (typed : TyRep src.ty t) (shape : Shape c d l t (.rows count))
    (node : ctx.request.values.val[rv.val]? = some (.Rows n)) :
    ∃ definition dd, NatRep definition dd ∧ context.Ctx.row_definition src.ty = ok (some definition) ∧
      given.reads_top ctx h memo known src rv cursor = given.rows_list ctx h src definition n := by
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
    {es : List Entry} {memo : outcome.Memo} (env : StepEnvCore ctx h c memo es)
    (small : CellsSmall h)
    (decl : ∃ D list, c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some list)
    (room : HeapStepRoom h)
    (le : h.cells.val.length + value.cost + captureCells c.prog Φ.instance l value ≤ bound)
    (member : SupRep ctx.program.exprs.nodes.val h src Φ Φ.instance l t)
    (rep : ReqValRep ctx.request.values.val h rv.val value)
    (fit : ReqStepRoom value) (shape : Shape c Φ.instance.definition l t value)
    (node : ctx.request.values.val[rv.val]? = some (.Rows n))
    (known : given.KnownPaths) (cursor : Usize) :
    ∃ writes, RowCost bound writes ∧ ∃ next,
      (∃ id out, given.try_supplied_rows host ctx h src n state = ok (.Ok id,out,next) ∧
        given.reads_top ctx h memo known src rv cursor =
          ok (.Done (alloc.vec.Vec.new _) (.Val id),out) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, given.try_supplied_rows host ctx h src n state =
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
  have cap : captureCells c.prog Φ.instance l (.rows count) ≤ 2 * stepRoom :=
    Nat.mul_le_mul_left 2 (env.2.2.1.2.2.2.2.bindings _ _)
  obtain ⟨_,id,out,read,cost,trace,_⟩ := gvr_row_trace env small member decl hd first few (by omega)
  simp only [given.try_supplied_rows,which,bind_ok,direct,trace.direct read]
  obtain ⟨_,charge,next,attempt⟩ := b.row_list (bound := bound) width here paid env.2.1.2.2.1
    (by omega) (by omega) read trace
  refine ⟨_,charge,next,?_⟩
  rcases attempt with ⟨call,pass⟩ | refusal
  · exact .inl ⟨id,out,call,rfl,pass⟩
  · exact .inr refusal

end Lemma.Ir.Execution
