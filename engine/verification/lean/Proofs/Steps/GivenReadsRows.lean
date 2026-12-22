module
public import Proofs.Steps.GivenReadsListComp

/-! The rows that a request makes (`rows_list`): `n` instances of a definition, each
at a position of the list, as the thunks of a list. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- An instance with no argument, the lists of the heap staying small. -/
theorem gvr_make_instance_small {nodes : List ir.program.Node} (hI : GvInternAt nodes)
    {heap : eval.heap.Heap} {d p : Usize} {dl : Nat} {k : Key}
    (hw : WfHeap nodes heap) (hr : heap.cells.val.length + 2 ≤ Usize.max)
    (hd : NatRep d dl) (hp : PathRep heap p.val k) (hcs : CellsSmall heap) :
    ∃ (id : Usize) (heap' : eval.heap.Heap),
      eval.cells.make_instance heap d p (alloc.vec.Vec.new eval.heap.Arg) = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      CellsSmall heap' ∧ WfHeap nodes heap' ∧
      InstanceRep nodes heap' id.val (.mk dl k []) := by
  obtain ⟨id, heap', hint, hext, hlen, hwf, hrep, hsm, -⟩ := gv_make_instance hI hw hr hd hp
  exact ⟨id, heap', hint, hext, hlen, hsm hcs, hwf, hrep⟩


/-- The thunks of the rows of a list. -/
def gvrRowThunk (dd : Nat) (kp : Key) (j : Nat) : Thunk :=
  .ready (.inst (.mk dd (kp ++ [.position (j + 1)]) []))

open eval Lists

/-- Each row contributes one path, instance, value and ready thunk. Their identifiers
are the same in a direct run and in a run that asks for storage. -/
def RowStep (nodes : List ir.program.Node) (definition lp i : Usize)
    (h : heap.Heap) (id : Usize) (out : heap.Heap) : Prop :=
  ∃ path h2 row h3 v h4,
    cells.path_push h lp (.Position i) = ok (path,h2) ∧ Grew nodes h h2 1 ∧
    cells.make_instance h2 definition path (alloc.vec.Vec.new heap.Arg) = ok (row,h3) ∧
    Grew nodes h2 h3 1 ∧ cells.value_inst h3 row = ok (v,h4) ∧ Grew nodes h3 h4 1 ∧
    cells.thunk_ready h4 v = ok (id,out) ∧ Grew nodes h4 out 1

inductive RowRun (nodes : List ir.program.Node) (base : Nat) (definition n lp : Usize) :
    heap.Heap → alloc.vec.Vec Usize → Usize → heap.Heap → alloc.vec.Vec Usize → Prop where
  | finish {h th j} : ¬ j < n → RowRun nodes base definition n lp h th j h th
  | next {h th j i id h' th' out final} : j < n → (j + 1#usize) = ok i →
      i.val = j.val + 1 → h.cells.val.length ≤ base + 4 * j.val → WfHeap nodes h →
      RowStep nodes definition lp i h id h' → th.push id = ok th' →
      RowRun nodes base definition n lp h' th' i out final →
      RowRun nodes base definition n lp h th j out final

theorem gvr_rows_loop {nodes : List ir.program.Node} (hI : GvInternAt nodes)
    {heap1 : eval.heap.Heap} (definition : Usize) (dd : Nat) (hd : NatRep definition dd)
    (n : Usize) (list_path : Usize) (kp : Key)
    (hlp : PathRep heap1 list_path.val kp)
    (hroom : heap1.cells.val.length + 4 * n.val + 8 < Usize.max)
    (heapJ : eval.heap.Heap) (thunks : alloc.vec.Vec Usize) (j : Usize) (hj : j.val ≤ n.val)
    (hext : HeapExtends heap1 heapJ) (hwf : WfHeap nodes heapJ) (hcs : CellsSmall heapJ)
    (hlen : heapJ.cells.val.length ≤ heap1.cells.val.length + 4 * j.val)
    (hth : List.Forall₂ (ThunkRep nodes heapJ) (ids thunks)
      ((List.range j.val).map (gvrRowThunk dd kp))) :
    ∃ out final,
      RowRun nodes heap1.cells.val.length definition n list_path heapJ thunks j out final ∧
      HeapExtends heap1 out ∧ WfHeap nodes out ∧ CellsSmall out ∧
      out.cells.val.length ≤ heap1.cells.val.length + 4 * n.val ∧
      List.Forall₂ (ThunkRep nodes out) (ids final)
        ((List.range n.val).map (gvrRowThunk dd kp)) := by
  by_cases hlt : j.val < n.val
  · have hcmp : j < n := by scalar_tac
    obtain ⟨i, hie, hi⟩ := s1_spec_exists (show (j + 1#usize) ⦃ z => z.val = j.val + 1 ⦄ by step*)
    have hr1 : heapJ.cells.val.length + 2 ≤ Usize.max := by omega
    obtain ⟨path, h2, hp2, hext2, hlen2, hcs2, hwf2, hpath, -⟩ :=
      gv_path_push_small hI hwf hr1 (gv_pathRep_ext hext hlp)
        (show SegRep (eval.heap.Seg.Position i) (Segment.position (j.val + 1)) from
          hi ▸ WordRep.of_val i) hcs
    have hr2 : h2.cells.val.length + 2 ≤ Usize.max := by omega
    obtain ⟨row, h3, hm3, hext3, hlen3, hcs3, hwf3, hrow⟩ :=
      gvr_make_instance_small hI hwf2 hr2 hd hpath hcs2
    have hr3 : h3.cells.val.length + 2 ≤ Usize.max := by omega
    obtain ⟨⟨v, h4⟩, hv4, hg4, hval4⟩ := s1_spec_exists
      (Lists.value_inst_spec h3 row _ hwf3 hr3 hrow)
    simp only at hg4 hval4
    have hr4 : h4.cells.val.length + 2 ≤ Usize.max := by have := hg4.2.2.1; omega
    obtain ⟨⟨i1, h5⟩, hv5, hg5, hth5⟩ := s1_spec_exists
      (Lists.thunk_ready_spec h4 v _ hg4.2.1 hr4 hval4)
    simp only at hg5 hth5
    have hthl : thunks.val.length = j.val := by
      have := hth.length_eq; simpa [ids] using this
    have hpush : thunks.val.length < Usize.max := by omega
    obtain ⟨th1, hth1e, hth1⟩ := s1_spec_exists (alloc.vec.Vec.push_spec thunks i1 hpush)
    have hext5 : HeapExtends heap1 h5 := (HeapSpec.heapExtends_trans hext (HeapSpec.heapExtends_trans hext2 (HeapSpec.heapExtends_trans hext3 (HeapSpec.heapExtends_trans hg4.1 hg5.1))))
    have hl5 : h5.cells.val.length ≤ heap1.cells.val.length + 4 * (j.val + 1) := by
      have := hg4.2.2.1; have := hg5.2.2.1; omega
    have rep : List.Forall₂ (ThunkRep nodes h5) (ids th1)
        ((List.range i.val).map (gvrRowThunk dd kp)) := by
      rw [hi, List.range_succ, List.map_append]
      have : ids th1 = ids thunks ++ [i1.val] := by simp [ids, hth1]
      rw [this]
      refine List.rel_append ?_ (.cons ?_ .nil)
      · exact hth.imp fun _ _ h' => Lemma.Link.HeapSpec.heapExtends_thunk (HeapSpec.heapExtends_trans hext2 (HeapSpec.heapExtends_trans hext3 (HeapSpec.heapExtends_trans hg4.1 hg5.1))) h'
      · exact hth5
    obtain ⟨out,final,rest,done⟩ :=
      gvr_rows_loop hI definition dd hd n list_path kp hlp hroom h5 th1 i
        (by omega) hext5 hg5.2.1 (hg5.2.2.2 (hg4.2.2.2 hcs3)) (by rw [hi]; exact hl5) rep
    exact ⟨out,final,.next hcmp hie hi hlen hwf
      ⟨path,h2,row,h3,v,h4,hp2,⟨hext2,hwf2,hlen2,fun _ => hcs2⟩,
       hm3,⟨hext3,hwf3,hlen3,fun _ => hcs3⟩,hv4,hg4,hv5,hg5⟩ hth1e rest,done⟩
  · have hcmp : ¬ j < n := by scalar_tac
    have hjn : j.val = n.val := by omega
    rw [hjn] at hlen hth
    exact ⟨heapJ,thunks,.finish hcmp,hext,hwf,hcs,hlen,hth⟩
termination_by n.val - j.val
decreasing_by omega


def RowList (nodes : List ir.program.Node) (h : heap.Heap) (src : given.Sup)
    (definition n result : Usize) (out : heap.Heap) : Prop :=
  ∃ base lp first last thunks,
    cells.instance_path h src.instance = ok base ∧
    cells.path_push h base (.Label src.label) = ok (lp,first) ∧ Grew nodes h first 1 ∧
    RowRun nodes first.cells.val.length definition n lp first (alloc.vec.Vec.new Usize)
      0#usize last thunks ∧ HeapExtends first last ∧ WfHeap nodes last ∧
    last.cells.val.length ≤ first.cells.val.length + 4 * n.val ∧ thunks.val.length = n.val ∧
    cells.value_list last thunks = ok (result,out)

theorem gvr_row_run {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {s : eval.given.Sup}
    {Φ : Frame} {I : Instance} {l : Nat} {Tm : Ty} (hI : GvInternAt ctx.program.exprs.nodes.val)
    (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    (hS : SupRep ctx.program.exprs.nodes.val heap s Φ I l Tm)
    {definition : Usize} {dd : Nat} (hd : NatRep definition dd) {n : Usize} {nl : Nat}
    (hn : WordRep n nl) (hn30 : nl ≤ stepRoom)
    (hroom : heap.cells.val.length + 4 * nl + 16 < Usize.max) :
    ∃ (i : Usize) (heap' : eval.heap.Heap),
      RowList ctx.program.exprs.nodes.val heap s definition n i heap' ∧
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
      CellsSmall heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 4 * nl + 2 ∧
      ValueRep ctx.program.exprs.nodes.val heap' i.val
        (.list ((List.range nl).map fun j =>
          Thunk.ready (.inst (.mk dd (I.path ++ [.label l, .position (j + 1)]) [])))) := by
  obtain ⟨base, hbe, hbase⟩ := s1_spec_exists (gv_instance_path hS.2.1)
  have hr0 : heap.cells.val.length + 2 ≤ Usize.max := by omega
  obtain ⟨lp, heap1, hlpe, hext1, hlen1, hcs1, hwf1, hlp, -⟩ :=
    gv_path_push_small hI hwf hr0 hbase
      (show SegRep (eval.heap.Seg.Label s.label) (Segment.label l) from hS.2.2.2.2.1) hcs
  have hloop := gvr_rows_loop hI definition dd hd n lp (I.path ++ [.label l]) hlp
    (by rw [hn.1]; omega) heap1 (alloc.vec.Vec.new Usize) 0#usize (by simp) (HeapSpec.heapExtends_refl _)
    hwf1 hcs1 (by simp) (by simp [ids, alloc.vec.Vec.new])
  obtain ⟨heap2, thunks, trace, hext2, hwf2, hcs2, hlen2, hth⟩ := hloop
  have hthl : thunks.val.length = nl := by
    have := hth.length_eq; have hn1 := hn.1; simp [ids] at this; omega
  have hlen2' : heap2.cells.val.length ≤ heap1.cells.val.length + 4 * nl := by
    rw [← hn.1]; exact hlen2
  obtain ⟨⟨i, heap3⟩, hl3, hg3, hval⟩ := s1_spec_exists
    (Lists.value_list_spec heap2 thunks _ hwf2 (by omega) (by omega) hth)
  simp only at hg3 hval
  refine ⟨i, heap3,
    ⟨base,lp,heap1,heap2,thunks,hbe,hlpe,⟨hext1,hwf1,hlen1,fun _ => hcs1⟩,trace,
      hext2,hwf2,hlen2,by rw [hn.1]; exact hthl,hl3⟩,
    HeapSpec.heapExtends_trans hext1 (HeapSpec.heapExtends_trans hext2 hg3.1),
    hg3.2.1, hg3.2.2.2 hcs2, ?_, ?_⟩
  · have := hg3.2.2.1; omega
  · rw [hn.1] at hval
    have hmap : (List.range nl).map (gvrRowThunk dd (I.path ++ [.label l])) =
        (List.range nl).map fun j =>
          Thunk.ready (.inst (.mk dd (I.path ++ [.label l, .position (j + 1)]) [])) := by
      apply List.map_congr_left
      intro j _
      simp [gvrRowThunk]
    rw [hmap] at hval
    exact hval


open plan.occurrences.Direct.Insts

theorem RowStep.direct {nodes : List ir.program.Node} {h out : heap.Heap}
    {d lp i id : Usize} (row : RowStep nodes d lp i h id out) :
    given.try_row Lemma_irEvalStepsApplicationBuffer h d lp i () = ok (.Ok id,out,()) := by
  obtain ⟨_,_,_,_,_,_,path,_,make,_,value,_,ready,_⟩ := row
  simp [given.try_row,
    Lemma_irEvalStepsApplicationBuffer.extend,Lemma_irEvalStepsApplicationBuffer.instance,
    Lemma_irEvalStepsApplicationBuffer.value,Lemma_irEvalStepsListBuffer.ready,
    path,make,value,ready,uncurry,core.result.Result.Insts.CoreOpsTry.branch]

theorem RowRun.direct {nodes : List ir.program.Node} {base : Nat}
    {h out : heap.Heap} {d n lp j : Usize} {th final : alloc.vec.Vec Usize}
    (rows : RowRun nodes base d n lp h th j out final) :
    given.try_rows_list_loop Lemma_irEvalStepsApplicationBuffer h d n () lp th j none =
      ok (out,(),final,none) := by
  induction rows with
  | finish done =>
    unfold given.try_rows_list_loop
    rw [loop.eq_1]
    simp [given.try_rows_list_loop.body,done]
  | next lt inc _ _ _ step push _ ih =>
    unfold given.try_rows_list_loop
    rw [loop.eq_1]
    dsimp only
    rw [given.try_rows_list_loop.body]
    simp only [lt,ite_true,core.option.Option.is_none,Option.isNone_none,inc,step.direct,
      bind_ok,uncurry,push]
    exact ih

theorem RowList.direct {nodes : List ir.program.Node} {h out : heap.Heap}
    {s : given.Sup} {d n id : Usize} (rows : RowList nodes h s d n id out) :
    given.rows_list h s d n = ok (.Done (alloc.vec.Vec.new _) (.Val id),out) := by
  obtain ⟨_,_,_,_,_,base,path,_,trace,_,_,_,_,value⟩ := rows
  unfold cells.value_list at value
  simp only [given.rows_list,given.try_rows_list,base,Lemma_irEvalStepsApplicationBuffer,
    Lemma_irEvalStepsApplicationBuffer.extend,path,Lemma_irEvalStepsListBuffer,
    Lemma_irPlanPremisesTableBuffer,Lemma_irPlanPremisesTableBuffer.fresh,
    Lemma_irEvalStepsListBuffer.list,core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok,uncurry]
  have calls := trace.direct
  simp only [Lemma_irEvalStepsApplicationBuffer,Lemma_irEvalStepsListBuffer,
    Lemma_irPlanPremisesTableBuffer] at calls
  simp [calls,uncurry,value]

theorem gvr_rows_list {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {s : eval.given.Sup}
    {Φ : Frame} {I : Instance} {l : Nat} {Tm : Ty} (hI : GvInternAt ctx.program.exprs.nodes.val)
    (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    (hS : SupRep ctx.program.exprs.nodes.val heap s Φ I l Tm)
    {definition : Usize} {dd : Nat} (hd : NatRep definition dd) {n : Usize} {nl : Nat}
    (hn : WordRep n nl) (hn30 : nl ≤ stepRoom)
    (hroom : heap.cells.val.length + 4 * nl + 16 < Usize.max) :
    ∃ (i : Usize) (heap' : eval.heap.Heap),
      eval.given.rows_list heap s definition n =
        .ok (.Done (alloc.vec.Vec.new eval.outcome.Place) (.Val i), heap') ∧
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
      CellsSmall heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 4 * nl + 2 ∧
      ValueRep ctx.program.exprs.nodes.val heap' i.val
        (.list ((List.range nl).map fun j =>
          Thunk.ready (.inst (.mk dd (I.path ++ [.label l, .position (j + 1)]) [])))) := by
  obtain ⟨id,dst,trace,post⟩ := gvr_row_run hI hwf hcs hS hd hn hn30 hroom
  exact ⟨id,dst,trace.direct,post⟩

end Lemma.Link
