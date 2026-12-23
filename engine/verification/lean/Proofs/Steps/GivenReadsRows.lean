module
public import Proofs.Steps.GivenReadsListComp
public import Proofs.Steps.RowCapture

/-! The rows that a request makes (`rows_list`): `n` instances of a definition, each
at a position of the list, as the thunks of a list. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- The thunks of the rows of a list. -/
def gvrRowThunk (dd : Nat) (kp : Key) (al : List (Nat × Thunk)) (j : Nat) : Thunk :=
  .ready (.inst (.mk dd (kp ++ [.position (j + 1)]) al))

open eval Lists

/-- Each row contributes one path, instance, value and ready thunk. Their identifiers
are the same in a direct run and in a run that asks for storage. -/
def RowStep (nodes : List ir.program.Node) (definition lp i : Usize)
    (h : heap.Heap) (args : alloc.vec.Vec heap.Arg) (id : Usize) (out : heap.Heap) : Prop :=
  ∃ path h2 row h3 v h4,
    cells.path_push h lp (.Position i) = ok (path,h2) ∧ Grew nodes h h2 1 ∧
    cells.make_instance h2 definition path args = ok (row,h3) ∧
    Grew nodes h2 h3 1 ∧ cells.value_inst h3 row = ok (v,h4) ∧ Grew nodes h3 h4 1 ∧
    cells.thunk_ready h4 v = ok (id,out) ∧ Grew nodes h4 out 1

inductive RowRun (ctx : context.Ctx) (src : given.Sup) (pairs : alloc.vec.Vec (Usize × Usize))
    (base : Nat) (definition n lp : Usize) :
    heap.Heap → alloc.vec.Vec Usize → Usize → heap.Heap → alloc.vec.Vec Usize → Prop where
  | finish {h th j} : ¬ j < n → RowRun ctx src pairs base definition n lp h th j h th
  | next {h th j i id mid args h' th' out final} : j < n → (j + 1#usize) = ok i →
      i.val = j.val + 1 → WfHeap ctx.program.exprs.nodes.val h →
      CaptureRun ctx src pairs h (alloc.vec.Vec.new heap.Arg) 0#usize mid args →
      WfHeap ctx.program.exprs.nodes.val mid → mid.cells.val.length ≤ base + 4 * j.val →
      args.val.length = pairs.val.length →
      RowStep ctx.program.exprs.nodes.val definition lp i mid args id h' → th.push id = ok th' →
      RowRun ctx src pairs base definition n lp h' th' i out final →
      RowRun ctx src pairs base definition n lp h th j out final

theorem gvr_rows_loop {ctx : context.Ctx} {src : given.Sup} {pairs : alloc.vec.Vec (Usize × Usize)}
    {args : alloc.vec.Vec heap.Arg} {al : List (Nat × Thunk)} {base : Nat}
    (hI : GvInternAt ctx.program.exprs.nodes.val)
    {heap1 : eval.heap.Heap} (definition : Usize) (dd : Nat) (hd : NatRep definition dd)
    (n : Usize) (list_path : Usize) (kp : Key)
    (hlp : PathRep heap1 list_path.val kp)
    (hroom : base + 4 * n.val + 8 < Usize.max)
    (heapJ : eval.heap.Heap) (thunks : alloc.vec.Vec Usize) (j : Usize) (hj : j.val ≤ n.val)
    (hext : HeapExtends heap1 heapJ) (hwf : WfHeap ctx.program.exprs.nodes.val heapJ)
    (hcs : CellsSmall heapJ)
    {mid : heap.Heap} (capture : CaptureRun ctx src pairs heapJ (alloc.vec.Vec.new heap.Arg) 0#usize mid args)
    (valid : WfHeap ctx.program.exprs.nodes.val mid) (small : CellsSmall mid)
    (hlen : mid.cells.val.length ≤ base + 4 * j.val)
    (ha : InstArgsRep ctx.program.exprs.nodes.val mid args.val al)
    (exactSize : args.val.length = pairs.val.length) (size : args.val.length ≤ partRoom)
    (hth : List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heapJ) (ids thunks)
      ((List.range j.val).map (gvrRowThunk dd kp al))) :
    ∃ out final,
      RowRun ctx src pairs base definition n list_path heapJ thunks j out final ∧
      HeapExtends heap1 out ∧ WfHeap ctx.program.exprs.nodes.val out ∧ CellsSmall out ∧
      out.cells.val.length ≤ base + 4 * n.val ∧
      List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val out) (ids final)
        ((List.range n.val).map (gvrRowThunk dd kp al)) := by
  by_cases hlt : j.val < n.val
  · have hcmp : j < n := by scalar_tac
    obtain ⟨i, hie, hi⟩ := s1_spec_exists (show (j + 1#usize) ⦃ z => z.val = j.val + 1 ⦄ by step*)
    have hr1 : mid.cells.val.length + 2 ≤ Usize.max := by omega
    obtain ⟨path, h2, hp2, hext2, hlen2, hcs2, hwf2, hpath, -⟩ :=
      gv_path_push_small hI valid hr1 (gv_pathRep_ext (HeapSpec.heapExtends_trans hext capture.extends) hlp)
        (show SegRep (eval.heap.Seg.Position i) (Segment.position (j.val + 1)) from
          hi ▸ WordRep.of_val i) small
    obtain ⟨⟨row,h3⟩,hm3,hg3,hrow⟩ := s1_spec_exists
      (Apply.make_instance_grew hI hwf2 (by omega) hd hpath
        (HeapSpec.instArgsRep_mono (HeapSpec.nodesMono_refl _) hext2 ha) size)
    simp only at hg3 hrow
    obtain ⟨⟨v,h4⟩,hv4,hg4,hval4⟩ := s1_spec_exists
      (Lists.value_inst_spec h3 row _ hg3.2.1 (by have := hg3.2.2.1; omega) hrow)
    simp only at hg4 hval4
    obtain ⟨⟨i1,h5⟩,hv5,hg5,hth5⟩ := s1_spec_exists
      (Lists.thunk_ready_spec h4 v _ hg4.2.1 (by have := (hg3.trans hg4).2.2.1; omega) hval4)
    simp only at hg5 hth5
    have hthl : thunks.val.length = j.val := by
      have := hth.length_eq; simpa [ids] using this
    obtain ⟨th1,hth1e,hth1⟩ := s1_spec_exists (alloc.vec.Vec.push_spec thunks i1 (by omega))
    have links := (hg3.trans hg4).trans hg5
    have fromMid := HeapSpec.heapExtends_trans hext2 links.1
    have fromStart := HeapSpec.heapExtends_trans capture.extends fromMid
    have rep : List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val h5) (ids th1)
        ((List.range i.val).map (gvrRowThunk dd kp al)) := by
      rw [hi, List.range_succ, List.map_append]
      have : ids th1 = ids thunks ++ [i1.val] := by simp [ids,hth1]
      rw [this]
      exact List.rel_append (hth.imp fun _ _ ht => HeapSpec.heapExtends_thunk fromStart ht)
        (.cons hth5 .nil)
    obtain ⟨out,final,rest,done⟩ :=
      gvr_rows_loop hI definition dd hd n list_path kp hlp hroom h5 th1 i
        (by omega) (HeapSpec.heapExtends_trans hext fromStart) hg5.2.1 (links.2.2.2 hcs2)
        (capture.replay hwf fromMid hg5.2.1) hg5.2.1 (links.2.2.2 hcs2)
        (by have := links.2.2.1; omega)
        (HeapSpec.instArgsRep_mono (HeapSpec.nodesMono_refl _) fromMid ha) exactSize size rep
    exact ⟨out,final,.next hcmp hie hi hwf capture valid hlen exactSize
      ⟨path,h2,row,h3,v,h4,hp2,⟨hext2,hwf2,hlen2,fun _ => hcs2⟩,
       hm3,hg3,hv4,hg4,hv5,hg5⟩ hth1e rest,done⟩
  · have hcmp : ¬ j < n := by scalar_tac
    have hjn : j.val = n.val := by omega
    rw [hjn] at hth
    exact ⟨heapJ,thunks,.finish hcmp,hext,hwf,hcs,
      by have := capture.extends.1.length_le; omega,hth⟩
termination_by n.val - j.val
decreasing_by omega


def RowList (ctx : context.Ctx) (h : heap.Heap) (src : given.Sup)
    (pairs : alloc.vec.Vec (Usize × Usize)) (definition n result : Usize) (out : heap.Heap) : Prop :=
  ∃ base lp first last thunks,
    cells.instance_path h src.instance = ok base ∧
    cells.path_push h base (.Label src.label) = ok (lp,first) ∧ Grew ctx.program.exprs.nodes.val h first 1 ∧
    RowRun ctx src pairs (first.cells.val.length + 2 * pairs.val.length) definition n lp
      first (alloc.vec.Vec.new Usize) 0#usize last thunks ∧ HeapExtends first last ∧
    WfHeap ctx.program.exprs.nodes.val last ∧
    last.cells.val.length ≤ first.cells.val.length + 2 * pairs.val.length + 4 * n.val ∧
    thunks.val.length = n.val ∧ cells.value_list last thunks = ok (result,out)

theorem gvr_row_run {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {s : eval.given.Sup}
    {Φ : Frame} {I : Instance} {l : Nat} {Tm : Ty}
    {c : Ctx} {memo : eval.outcome.Memo} {es : List Entry}
    (env : StepEnvCore ctx heap c memo es) (hcs : CellsSmall heap)
    (hS : SupRep ctx.program.exprs.nodes.val heap s Φ I l Tm)
    {D : Definition} {list : MemberDecl}
    (hd : c.prog.definitions[I.definition]? = some D) (hl : D.member l = some list)
    {pairs : alloc.vec.Vec (Usize × Usize)}
    (pairRep : List.Forall₂ (fun x y => NatRep x.1 y.1 ∧ NatRep x.2 y.2) pairs.val list.rowArguments)
    (bound : pairs.val.length ≤ stepRoom)
    {definition : Usize} {dd : Nat} (hdef : NatRep definition dd) {n : Usize} {nl : Nat}
    (hn : WordRep n nl) (hn30 : nl ≤ stepRoom)
    (hroom : heap.cells.val.length + 2 * pairs.val.length + 4 * nl + 16 < Usize.max) :
    ∃ (i : Usize) (heap' : eval.heap.Heap),
      RowList ctx heap s pairs definition n i heap' ∧
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
      CellsSmall heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 2 * pairs.val.length + 4 * nl + 2 ∧
      ValueRep ctx.program.exprs.nodes.val heap' i.val
        (.list ((List.range nl).map fun j =>
          Thunk.ready (.inst (c.prog.rowInstance I l dd (j + 1))))) := by
  obtain ⟨prog,wf,hwf,_,tables⟩ := gvr_env_parts env
  have hI := gvInternAt_of wf.1
  have resolved : ∀ a ∈ list.rowArguments, (D.member a.2).isSome := by
    intro a ha
    have member := (env.2.2.2.2.1.planned.htyped.2.2 _ D hd).2.1 list (List.mem_of_find?_eq_some hl)
    have ok := member.2.2.2.2.2.2.2.2.2 (List.ne_nil_of_mem ha)
    obtain ⟨_,_,_,_,hD,_,_,valid⟩ := ok
    cases Option.some.inj (hd.symm.trans hD)
    exact RecursiveRows.resolved valid a ha
  obtain ⟨base,hbe,hbase⟩ := s1_spec_exists (gv_instance_path hS.2.1)
  obtain ⟨lp,heap1,hlpe,hext1,hlen1,hcs1,hwf1,hlp,-⟩ :=
    gv_path_push_small hI hwf (by omega) hbase
      (show SegRep (eval.heap.Seg.Label s.label) (Segment.label l) from hS.2.2.2.2.1) hcs
  obtain ⟨mid,args,run,grow,ha⟩ :=
    capture_run (k := 0#usize) (a := alloc.vec.Vec.new eval.heap.Arg)
      prog tables wf.1 (by rw [hS.2.2.2.1.1]; exact hd) pairRep resolved
      hwf1 (HeapSpec.heapExtends_instance hext1 hS.2.1) (by omega) bound (by simp)
      (by simp [RecursiveRows.capture,alloc.vec.Vec.new]; exact InstArgsRep.nil)
  have exactSize : args.val.length = pairs.val.length := by
    rw [Apply.instArgs_length ha,← List.length_map (f := Prod.fst),
      RecursiveRows.capture_length resolved,List.length_map,pairRep.length_eq]
  have hloop := gvr_rows_loop (base := heap1.cells.val.length + 2 * pairs.val.length)
    hI definition dd hdef n lp (I.path ++ [.label l]) hlp
    (by rw [hn.1]; omega) heap1 (alloc.vec.Vec.new Usize) 0#usize (by simp) (HeapSpec.heapExtends_refl _)
    hwf1 hcs1 run grow.2.1 (grow.2.2.2 hcs1) (by simpa using grow.2.2.1)
    ha exactSize (by have := partRoom_eq; omega) (by simp [ids, alloc.vec.Vec.new])
  obtain ⟨heap2,thunks,trace,hext2,hwf2,hcs2,hlen2,hth⟩ := hloop
  have hthl : thunks.val.length = nl := by
    have := hth.length_eq; have hn1 := hn.1; simp [ids] at this; omega
  have hn1 := hn.1
  obtain ⟨⟨i,heap3⟩,hl3,hg3,hval⟩ := s1_spec_exists
    (Lists.value_list_spec heap2 thunks _ hwf2 (by omega) (by omega) hth)
  simp only at hg3 hval
  refine ⟨i,heap3,
    ⟨base,lp,heap1,heap2,thunks,hbe,hlpe,⟨hext1,hwf1,hlen1,fun _ => hcs1⟩,trace,
      hext2,hwf2,hlen2,by rw [hn.1]; exact hthl,hl3⟩,
    HeapSpec.heapExtends_trans hext1 (HeapSpec.heapExtends_trans hext2 hg3.1),
    hg3.2.1,hg3.2.2.2 hcs2,?_,?_⟩
  · have := hg3.2.2.1; omega
  · rw [hn.1] at hval
    have mapEq : (List.range nl).map (gvrRowThunk dd (I.path ++ [.label l])
        (RecursiveRows.capture D I list.rowArguments)) = (List.range nl).map fun j =>
        Thunk.ready (.inst (c.prog.rowInstance I l dd (j + 1))) := by
      apply List.map_congr_left
      intro j _
      simp [gvrRowThunk,RecursiveRows.row_instance_eq hd hl]
    rw [mapEq] at hval
    exact hval

theorem gvr_row_trace {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {s : eval.given.Sup}
    {Φ : Frame} {I : Instance} {l : Nat} {Tm : Ty}
    {c : Ctx} {memo : eval.outcome.Memo} {es : List Entry}
    (env : StepEnvCore ctx heap c memo es) (hcs : CellsSmall heap)
    (hS : SupRep ctx.program.exprs.nodes.val heap s Φ I l Tm)
    (member : ∃ D list, c.prog.definitions[I.definition]? = some D ∧ D.member l = some list)
    {definition : Usize} {dd : Nat} (hdef : NatRep definition dd) {n : Usize} {nl : Nat}
    (hn : WordRep n nl) (hn30 : nl ≤ stepRoom)
    (hroom : heap.cells.val.length + captureCells c.prog I l (.rows nl) + 4 * nl + 16 < Usize.max) :
    ∃ (m : ir.program.Member) (i : Usize) (heap' : eval.heap.Heap),
      ctx.member s.definition s.label = ok (some m) ∧
      2 * m.row_arguments.val.length = captureCells c.prog I l (.rows nl) ∧
      RowList ctx heap s m.row_arguments definition n i heap' ∧
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
      CellsSmall heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + captureCells c.prog I l (.rows nl) + 4 * nl + 2 ∧
      ValueRep ctx.program.exprs.nodes.val heap' i.val
        (.list ((List.range nl).map fun j =>
          Thunk.ready (.inst (c.prog.rowInstance I l dd (j + 1))))) := by
  obtain ⟨D,list,hd,hl⟩ := member
  obtain ⟨o,call,rep⟩ := s1_spec_exists
    (given_member env.1.1 env.2.1.2.2.2.2 s.definition s.label)
  rw [hS.2.2.2.1.1,hS.2.2.2.2.1.1,hd] at rep
  simp only [hl] at rep
  obtain ⟨m,rfl,rel⟩ := rep
  have pairs := rel.2.2.2.2
  have len : m.row_arguments.val.length = (c.prog.rowArguments I.definition l).length := by
    simp [pairs.length_eq,Program.rowArguments,hd,hl]
  have fit : m.row_arguments.val.length ≤ stepRoom := by
    rw [len]
    exact env.2.2.1.2.2.2.2.bindings _ _
  have cost : 2 * m.row_arguments.val.length = captureCells c.prog I l (.rows nl) := by
    rw [len]; rfl
  rw [← cost] at hroom
  obtain ⟨id,out,result,ext,wf,small,size,rep⟩ :=
    gvr_row_run env hcs hS hd hl pairs fit hdef hn hn30 hroom
  exact ⟨m,id,out,call,cost,result,ext,wf,small,by rw [← cost]; exact size,rep⟩

open plan.occurrences.Direct.Insts

theorem CaptureRun.direct {ctx : context.Ctx} {s : given.Sup}
    {pairs : alloc.vec.Vec (Usize × Usize)} {h out : heap.Heap}
    {a final : alloc.vec.Vec heap.Arg} {k : Usize} (run : CaptureRun ctx s pairs h a k out final) :
    given.owner_arguments_loop Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
      ctx.program ctx.annotations ctx.tables ctx.request h s.instance s.definition () pairs a k =
      ok (.Ok final,out,()) := by
  induction run with
  | @finish h a k done =>
    have ge : k ≥ pairs.len := by have := alloc.vec.Vec.len_val pairs; scalar_tac
    unfold given.owner_arguments_loop
    rw [loop.eq_1]
    simp [given.owner_arguments_loop.body,ge]
  | @next h a k x y e f h1 t h2 a' k' out final get read frame _ pending _ push inc _ ih =>
    have lt := List.getElem?_eq_some_iff.mp get
    have small : ¬ k ≥ pairs.len := by
      have := alloc.vec.Vec.len_val pairs
      obtain ⟨_,_⟩ := lt
      scalar_tac
    unfold given.owner_arguments_loop
    rw [loop.eq_1]
    dsimp only
    rw [given.owner_arguments_loop.body]
    simp only [small,ite_false,HeapSpec.vec_index_ok get,bind_ok,uncurry,read,
      Lemma_irEvalCellsFrameBuffer,Lemma_irEvalCellsFrameBuffer.frame,frame,
      core.result.Result.Insts.CoreOpsTry.branch,Lemma_irEvalStepsApplicationBuffer,
      Lemma_irEvalStepsListBuffer,Lemma_irEvalStepsListBuffer.pending,pending,push,inc]
    exact ih

theorem owner_direct {ctx : context.Ctx} {s : given.Sup} {m : ir.program.Member}
    {h out : heap.Heap} {args : alloc.vec.Vec heap.Arg}
    (read : ctx.member s.definition s.label = ok (some m))
    (run : CaptureRun ctx s m.row_arguments h (alloc.vec.Vec.new heap.Arg) 0#usize out args) :
    given.owner_arguments Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
      ctx h s () = ok (.Ok args,out,()) := by
  simp only [given.owner_arguments,read,bind_ok,Lemma_irEvalStepsApplicationBuffer,
    Lemma_irPlanPremisesTableBuffer,Lemma_irPlanPremisesTableBuffer.fresh,
    core.result.Result.Insts.CoreOpsTry.branch,uncurry]
  exact run.direct

theorem RowStep.direct {nodes : List ir.program.Node} {h out : heap.Heap}
    {d lp i id : Usize} {args : alloc.vec.Vec heap.Arg} (row : RowStep nodes d lp i h args id out) :
    given.try_row Lemma_irEvalStepsApplicationBuffer h d lp i args () = ok (.Ok id,out,()) := by
  obtain ⟨_,_,_,_,_,_,path,_,make,_,value,_,ready,_⟩ := row
  simp [given.try_row,
    Lemma_irEvalStepsApplicationBuffer.extend,Lemma_irEvalStepsApplicationBuffer.instance,
    Lemma_irEvalStepsApplicationBuffer.value,Lemma_irEvalStepsListBuffer.ready,
    path,make,value,ready,uncurry,core.result.Result.Insts.CoreOpsTry.branch]

theorem RowRun.direct {ctx : context.Ctx} {s : given.Sup} {m : ir.program.Member} {base : Nat}
    {h out dst : heap.Heap} {d n lp j id : Usize} {th final : alloc.vec.Vec Usize}
    (rows : RowRun ctx s m.row_arguments base d n lp h th j out final)
    (read : ctx.member s.definition s.label = ok (some m))
    (value : cells.value_list out final = ok (id,dst)) :
    given.try_rows_list_loop Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
      ctx.program ctx.annotations ctx.tables ctx.request h s.frame s.instance s.definition s.label
      s.ty d n () lp th j = ok (.Ok id,dst,()) := by
  induction rows with
  | @finish h th j done =>
    have ge : j ≥ n := by scalar_tac
    unfold given.try_rows_list_loop
    rw [loop.eq_1]
    unfold cells.value_list at value
    simp [given.try_rows_list_loop.body,ge,Lemma_irEvalStepsListBuffer.list,value,uncurry]
  | @next h th j i id mid args h' th' out final lt inc _ _ capture _ _ _ step push _ ih =>
    have small : ¬ j ≥ n := by scalar_tac
    unfold given.try_rows_list_loop
    rw [loop.eq_1]
    dsimp only
    rw [given.try_rows_list_loop.body]
    simp only [small,ite_false,owner_direct read capture,inc,step.direct,
      bind_ok,uncurry,push,core.result.Result.Insts.CoreOpsTry.branch]
    exact ih value

theorem RowList.direct {ctx : context.Ctx} {h out : heap.Heap} {m : ir.program.Member}
    {s : given.Sup} {d n id : Usize} (rows : RowList ctx h s m.row_arguments d n id out)
    (read : ctx.member s.definition s.label = ok (some m)) :
    given.rows_list ctx h s d n = ok (.Done (alloc.vec.Vec.new _) (.Val id),out) := by
  obtain ⟨_,_,_,_,_,base,path,_,trace,_,_,_,_,value⟩ := rows
  have calls := trace.direct read value
  simp only [Lemma_irEvalStepsApplicationBuffer,Lemma_irEvalStepsListBuffer,
    Lemma_irPlanPremisesTableBuffer] at calls
  simp [given.rows_list,given.try_rows_list,base,Lemma_irEvalStepsApplicationBuffer,
    Lemma_irEvalStepsApplicationBuffer.extend,path,Lemma_irEvalStepsListBuffer,
    Lemma_irPlanPremisesTableBuffer,Lemma_irPlanPremisesTableBuffer.fresh,
    core.result.Result.Insts.CoreOpsTry.branch,uncurry,calls]

end Lemma.Link
