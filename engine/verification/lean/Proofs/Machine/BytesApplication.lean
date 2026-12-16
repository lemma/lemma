module
public import Proofs.Machine.BytesBuilders
public import Proofs.Apply.Cells

/-! The path is extended before reading positions. Each argument then contributes one pending thunk, without forcing the expression. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.steps_lists Lemma.eval.steps Lemma.eval.lists

namespace Lemma.Machine.GlobalBytes

open Lemma.Ir

abbrev argumentBody (f : Usize) (args : Slice ir.program.Argument) (z : BuilderState eval.heap.Arg) :=
  step_apply_loop1.body f args z.1 z.2.1 z.2.2

abbrev positionBody (ps : alloc.vec.Vec Usize) (z : eval.heap.Heap × Usize × Usize) :=
  step_apply_loop0.body ps z.1 z.2.1 z.2.2

def PositionWrites (h : eval.heap.Heap) (path : Usize) (ps : alloc.vec.Vec Usize)
    (hv : eval.heap.Heap) (last : Usize) :=
  History (positionBody ps) (fun z r => match r with
    | .cont (heap,id,_) => ∃ j, ps.val[z.2.2.val]? = some j ∧
        DraftCall z.1 (.PathPush z.2.1 (.Position j)) id heap
    | .done y => y = (z.1,z.2.1)) (h,path,0#usize) (hv,last)

theorem positionWrites {h path ps hv last}
    (call : step_apply_loop0 h path ps 0#usize = ok (hv,last)) :
    StoreRun h hv (PositionWrites h path ps hv last) := by
  unfold PositionWrites
  refine StoreRun.iterate Prod.fst Prod.fst call ?_
  rintro ⟨heap,base,i⟩ r body
  dsimp only [positionBody,step_apply_loop0.body] at body
  split at body
  · obtain ⟨j,get,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨id,h1⟩,put,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨k,-,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    unfold eval.cells.path_push at put
    exact (StoreRun.intern put).map fun work => ⟨j,QueryCanon.vec_index_eq_ok get,work⟩
  cases Result.ok_injective body
  exact .same rfl

def ArgumentWrite (f : Usize) (args : Slice ir.program.Argument) : BuilderWrite eval.heap.Arg :=
  fun h i a hv => ∃ arg, args.index_usize i = ok arg ∧ a.label = arg.label ∧
    DraftCall h (.Pending arg.expr f) a.thunk hv

def ApplicationRaw (h : eval.heap.Heap) (p : eval.outcome.Place) (f n : Usize)
    (args : Slice ir.program.Argument) (s : eval.outcome.Stepped) (hv : eval.heap.Heap) :=
  ∃ inst base path h1 bs ps h2 last h3 asv made h4 id,
    eval.cells.frame_instance h p.frame = ok inst ∧ eval.cells.instance_path h inst = ok base ∧
    DraftCall h (.PathPush base (.Application n)) path h1 ∧
    eval.cells.frame_binds h1 p.frame = ok bs ∧ PushRoom bs.val.length bindBytes ∧
    eval.cells.frame_positions h1 p.frame = ok ps ∧ ps.val.length = bs.val.length ∧
    PushRoom ps.val.length idBytes ∧ step_apply_loop0 h1 path ps 0#usize = ok (h2,last) ∧
    PositionWrites h1 path ps h2 last ∧
    BuilderPath (argumentBody p.frame args) args.val.length argBytes h2 (alloc.vec.Vec.new _) (h3,asv)
      (ArgumentWrite p.frame args) ∧
    DraftCall h3 (.Instance f last asv.deref) made h4 ∧ DraftCall h4 (.Inst made) id hv ∧
    s = .Done (alloc.vec.Vec.new _) (.Val id)

theorem applicationRaw {h p f n args s hv nodes Φ nl ars}
    (wf : WfHeap nodes h) (we : WfExprs nodes) (room : HeapStepRoom h) (spare : hv.cells.val.length < Usize.max)
    (limit : h.cells.val.length ≤ visitCells) (cap : args.val.length ≤ 2^28)
    (frame : FrameRep nodes h p.frame.val Φ) (label : NatRep n nl) (rep : ArgsRep nodes args.val ars)
    (post : DoneStorage s hv) (call : step_apply h p f n args = ok (s,hv)) :
    ApplicationRaw h p f n args s hv := by
  unfold step_apply at call
  obtain ⟨inst,read,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨base,get,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨path,h1⟩,start,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨ps,positions,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨h2,last⟩,walk,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨h3,asv⟩,build,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨made,h4⟩,make,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨id,h5⟩,put,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  have bytes := post _ _ rfl
  have instRep := spec_at (gv_frame_instance (f := p.frame) frame) read
  have baseRep := spec_at (gv_instance_path (i := inst) instRep) get
  have hi := gvInternAt_of we
  unfold visitCells at limit
  have slack := room.slack
  obtain ⟨g1,pathRep⟩ := spec_at (Apply.path_push_grew hi wf (by omega) baseRep
    (s := .Application n) (g := .application nl) label) start
  dsimp only at g1 pathRep
  have l1 : h1.cells.val.length ≤ h.cells.val.length + 1 := g1.2.2.1
  have frame1 := Lists.frameMono g1.1 frame
  have pp := spec_at (Apply.frame_positions_spec g1.2.1 (by omega) frame1) positions
  obtain ⟨bs,binds,rel⟩ := spec_imp_exists (s1_frame_binds g1.2.1 (by omega) frame1)
  have length := pp.length_eq
  have count : ps.val.length = bs.val.length := by rw [length,rel.length_eq,Frame.positions,List.length_map]
  have lt := Lists.frame_lt frame
  have le := s1_frame_bound_le wf.2.1 _ frame
  have small : Φ.positions.length ≤ h.cells.val.length := by rw [Frame.positions,List.length_map]; omega
  have allocation : h.cells.val.length + Φ.positions.length + args.val.length + 4 < Usize.max := by
    rcases System.Platform.numBits_eq with h32 | h64
    · have h2 : UScalarTy.Usize.numBits = 32 := h32
      have : Usize.max = 2 ^ 32 - 1 := by simp [Usize.max, Usize.numBits, h2]
      omega
    · have h2 : UScalarTy.Usize.numBits = 64 := h64
      have : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, h2]
      omega
  obtain ⟨g2,-⟩ := spec_at (Apply.apply_loop0_spec hi h1 ps Φ.positions pp
    (Φ.instance.path ++ [.application nl]) (by omega) h1 path 0#usize (by simp)
    ((Lists.Grew.refl g1.2.1).mono (by simp)) (by simpa using pathRep)) walk
  dsimp only at g2
  have l2 : h2.cells.val.length ≤ h1.cells.val.length + Φ.positions.length := g2.2.2.1
  obtain ⟨g3,-⟩ := spec_at (Apply.apply_loop1_spec h2 p.frame args ars Φ we (by omega)
    (Lists.frameMono g2.1 frame1) rep h2 (alloc.vec.Vec.new _) 0#usize (by simp)
    ((Lists.Grew.refl g2.2.1).mono (by simp)) (by simpa [alloc.vec.Vec.new] using InstArgsRep.nil)) build
  dsimp only at g3
  unfold eval.cells.make_instance at make
  unfold eval.cells.value_inst at put
  have im := Replay.intern_ok_light (Replay.lightInv_of_wf g3.2.1) make ((Replay.intern_ok_len put).trans_lt spare)
  have iv := Replay.intern_ok_light (Replay.lightInv_of_internLight im) put spare
  have ext := heapExtends_trans g2.1 (heapExtends_trans g3.1 (heapExtends_trans im.1 iv.1))
  have mid := heapExtends_trans im.1 iv.1
  have positionsPaid := ((positionWrites walk).extend (Replay.lightInv_of_wf g1.2.1)
    (Replay.wf_room g2.2.1)).2.2 (heapExtends_trans g3.1 mid) bytes
  refine ⟨inst,base,path,h1,bs,ps,h2,last,h3,asv,made,h4,id,read,get,
    draftCall start (storePrefix ext bytes),binds,pushRoom (by unfold VecFits bindBytes isizeMax; omega)
      (by decide),positions,count,pushRoom (by unfold VecFits idBytes isizeMax; omega) (by decide),
    walk,positionsPaid,?_,draftCall make (storePrefix iv.1 bytes),
    draftCall put (storePrefix (heapExtends_refl _) bytes),rfl⟩
  refine ((builderPath (body := argumentBody p.frame args) (n := args.val.length)
    (ArgumentWrite p.frame args) (by simp; omega) (show argBytes ≤ 40 by decide) build ?_).2.extend
    (Replay.lightInv_of_wf g2.2.1) (Replay.wf_room g3.2.1)).2.2 mid bytes
  intro x u i r body
  dsimp only [argumentBody,step_apply_loop1.body] at body
  split at body
  · obtain ⟨a,atArg,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨t,h6⟩,putArg,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    unfold eval.cells.thunk_pending at putArg
    exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push,
      (StoreRun.intern putArg).map fun paid => ⟨a,atArg,rfl,paid⟩⟩
  cases Result.ok_injective body
  exact ⟨by scalar_tac,rfl⟩

end Lemma.Machine.GlobalBytes
