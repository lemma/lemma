module
public import Proofs.Machine.BytesListForce

/-! The second pass over Find's retained prefix. A successful force and a possible
violation may both replace the same accumulator in a single iteration. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.query.table
open Lemma.eval.query.astep.lists Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.Ir.AbsStep Lemma.Ir.Room Lemma.Link.RoomLedger

namespace Lemma.Machine.GlobalBytes

def Joined (g : Gathered) (r : Rep) (y : Gathered) :=
  RepSets Retained r ∧ g.join_rep r = ok y ∧ JoinWork g.rep r ∧ GatherPoint y

theorem joined (word : Usize.max = 2^64-1) {nodes h g n r y} (wf : WfHeap nodes h)
    (cells : h.cells.val.length ≤ 2^55) (bound : GatherBound nodes h g n) (size : n ≤ graphLimit)
    (paid : PaidRep nodes h r) (call : g.join_rep r = ok y) :
    Joined g r y ∧ GatherBound nodes h y n := by
  obtain ⟨⟨a,rep⟩,kept⟩ := paid
  have next := bound.joinRep word wf cells rep call
  exact ⟨⟨kept,call,joinWork word cells bound.rep.choose_spec rep,next.point word cells size⟩,next⟩

theorem GatherBound.loosen {nodes h g n m} (b : GatherBound nodes h g n) (le : n ≤ m) :
    GatherBound nodes h g m := ⟨b.rep,b.made,b.reads.trans le,b.table.trans le⟩

inductive FindReads (h : eval.heap.Heap) (ps : ReadVec) (reps : RepVec)
    (fs : Flags) (ys : FoundVec) (m : Usize) (start : Gathered) : Gathered → Usize → Prop where
  | beginAt : GatherPoint start → FindReads h ps reps fs ys m start start 0#usize
  | next {g k z j p x y} : FindReads h ps reps fs ys m start g k →
      find_loop2.body h ps reps fs ys m g k = ok (.cont (z,j)) →
      ps.val[k.val]? = some p → g.read p = ok x → GatherPoint x →
      (y = x ∨ ∃ r q u, ys.val[k.val]? = some (some (r,q)) ∧ Joined x r u ∧
        (match q with | none => ok u | some e => u.read e) = ok y) → GatherPoint y →
      (z = y ∨ ∃ r s, reps.val[k.val]? = some r ∧ violation_rep r = ok s ∧ Joined y s z) →
      GatherPoint z → FindReads h ps reps fs ys m start z j

theorem findReadsRun (word : Usize.max = 2^64-1) {nodes h reps fs ys m g z} {ps : ReadVec}
    (wf : WfHeap nodes h) (cells : h.cells.val.length ≤ 2^55) (len : ps.val.length ≤ 2^30)
    (start : GatherBound nodes h g 2) (paid : FoundPaid nodes h ys)
    (call : find_loop2 h g ps reps fs ys m 0#usize = ok z) :
    (∃ i, FindReads h ps reps fs ys m g z i) ∧ GatherBound nodes h z (2+2*ps.val.length) := by
  unfold find_loop2 at call
  refine QueryCanon.loop_ok_inv
    (fun s : Gathered × Usize => FindReads h ps reps fs ys m g s.1 s.2 ∧
      GatherBound nodes h s.1 (2+2*s.2.val) ∧ s.2.val ≤ ps.val.length)
    (fun u => (∃ i, FindReads h ps reps fs ys m g u i) ∧ GatherBound nodes h u (2+2*ps.val.length))
    ?_ ⟨.beginAt (start.point word cells (by decide)),by simpa using start,by simp⟩ call
  rintro ⟨u,i⟩ ⟨prior,bound,le⟩ out body
  change find_loop2.body h ps reps fs ys m u i = ok out at body
  have edge := body
  dsimp only [find_loop2.body] at body
  dsimp only at prior bound le
  split at body
  · obtain ⟨p,get,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨x,read,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨hit,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨y,act,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨r,index,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨viol,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨w,add,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have slot := (vec_index_usize_eq_ok_iff ..).mp get
    have lt := (List.getElem?_eq_some_iff.mp slot).choose
    have step : j.val = i.val + 1 := by simpa using (usize_add_eq_ok.mp inc).2
    have first := bound.read read
    have size : 2+2*j.val ≤ graphLimit := by unfold graphLimit; omega
    have mid : (y = x ∨ ∃ r q v, ys.val[i.val]? = some (some (r,q)) ∧ Joined x r v ∧
        (match q with | none => ok v | some e => v.read e) = ok y) ∧
        GatherBound nodes h y (2+2*j.val) := by
      split at act
      · obtain ⟨item,lookup,act⟩ := (bind_eq_ok ..).mp act
        cases item with
        | none => exact (fail_not_ok act).elim
        | some pair =>
          obtain ⟨s,q⟩ := pair
          obtain ⟨v,join,act⟩ := (bind_eq_ok ..).mp act
          have found := (vec_index_usize_eq_ok_iff ..).mp lookup
          obtain ⟨work,next⟩ := joined word wf cells first (by omega)
            (paid s q (List.mem_of_getElem? found)) join
          refine ⟨.inr ⟨s,q,v,found,work,act⟩,?_⟩
          cases q with
          | none => cases Result.ok_injective act; exact next.loosen (by omega)
          | some => exact (next.read act).loosen (by omega)
      · cases Result.ok_injective act
        exact ⟨.inl rfl,first.loosen (by omega)⟩
    have last : (w = y ∨ ∃ t s, reps.val[i.val]? = some t ∧ violation_rep t = ok s ∧ Joined y s w) ∧
        GatherBound nodes h w (2+2*j.val) := by
      split at add
      · obtain ⟨s,make,join⟩ := (bind_eq_ok ..).mp add
        obtain ⟨work,next⟩ := joined word wf cells mid.2 size (violationPaid word cells make) join
        exact ⟨.inr ⟨r,s,(vec_index_usize_eq_ok_iff ..).mp index,make,work⟩,next⟩
      cases Result.ok_injective add
      exact ⟨.inl rfl,mid.2⟩
    exact ⟨.next prior edge slot read (first.point word cells (by omega)) mid.1
      (mid.2.point word cells size) last.1 (last.2.point word cells size),last.2,by dsimp only; omega⟩
  · cases Result.ok_injective body
    exact ⟨⟨i,prior⟩,bound.loosen (by omega)⟩

def FindFinish (h : eval.heap.Heap) (a : lists.At) (ps : ReadVec) (reps : RepVec)
    (fs : Flags) (ys : FoundVec) (g : Gathered) (out : JunctionResult) :=
  ∃ m, eval.query.decide.find_reads h reps.deref fs.deref = ok m ∧ FindFlags h reps.deref fs.deref m ∧
    if ps.len > 0#usize ∧ m = 0#usize then out = (.Ok (),h,g)
    else ∃ x y, g.read a.rho = ok x ∧ findTail h a ps reps fs ys m g = ok out ∧
      (∃ i, FindReads h ps reps fs ys m x y i) ∧ GatherPoint y ∧
      (out = (.Ok (),h,y) ∨ ∃ o hv r z,
        eval.outcomes.raise a.ctx h a.place.frame (.Match (alloc.vec.Vec.new _)) = ok (o,hv) ∧
        RaisePath a.ctx h a.place.frame (.Match (alloc.vec.Vec.new _)) o hv ∧
        GraphRoom 0 idBytes ∧ Rep.of_outcome hv o = ok r ∧ Joined y r z ∧ out = (.Ok (),hv,z))

theorem findFinish (word : Usize.max = 2^64-1) {h c Φ ys g m out} {reps : RepVec} {fs : Flags} {a : lists.At} {ps : ReadVec}
    (env : RaiseEnv a.ctx c) (wf : WfHeap a.ctx.program.exprs.nodes.val h) (small : CellsSmall h)
    (fits : VecFits (h.cells.val.length + 3) keyedIndexBytes)
    (frame : FrameRep a.ctx.program.exprs.nodes.val h a.place.frame.val Φ)
    (cells : h.cells.val.length + 3 ≤ 2^55) (len : ps.val.length ≤ 2^30)
    (start : GatherBound a.ctx.program.exprs.nodes.val h g 1)
    (paid : FoundPaid a.ctx.program.exprs.nodes.val h ys)
    (cap : reps.val.length ≤ 2^30) (count : eval.query.decide.find_reads h reps.deref fs.deref = ok m)
    (active : ¬ (ps.len > 0#usize ∧ m = 0#usize))
    (call : findTail h a ps reps fs ys m g = ok out) : FindFinish h a ps reps fs ys g out := by
  refine ⟨m,count,findSuffix (by simpa using cap) count,?_⟩
  rw [ite_eq_right active]
  have edge := call
  unfold findTail at call
  obtain ⟨x,read,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨y,loopCall,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨b,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨path,bound⟩ := findReadsRun word wf (by omega) len (start.read read) paid loopCall
  have size : 2+2*ps.val.length ≤ graphLimit := by unfold graphLimit; omega
  refine ⟨x,y,read,edge,path,bound.point word (by omega) size,?_⟩
  split at call
  · have req : Lists.RequirementRep a.ctx.program.exprs.nodes.val h
        (.Match (alloc.vec.Vec.new Usize)) (.match_ []) := by
      simp [Lists.RequirementRep,ids,alloc.vec.Vec.new]
    obtain ⟨o,hv,raise,ext,le,finalSmall,valid,rep⟩ := raise_one env wf small (by omega) frame req
      (by simp [ReqSmall,reqValueLens])
    rw [raise,bind_ok] at call
    obtain ⟨r,make,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨z,join,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    obtain ⟨s,eq,made⟩ := spec_imp_exists (QueryTable.rep_of_outcome_spec valid rep)
    cases Result.ok_injective (eq.symm.trans make)
    have nested := retainRep word (repRoom_of_rep made (by omega)) (outcomeBuilt make)
    exact .inr ⟨o,hv,r,z,raise,raisePath wf (by omega)
      (heapBytes_of_cells valid finalSmall (VecFits.mono fits le le_rfl)) (Replay.wf_room valid)
      (by intro ty eq; cases eq) raise,wideRoomOf (by decide) (by decide),make,
      (joined word valid (by omega) (bound.extend ext) size ⟨⟨_,made⟩,nested⟩ join).1,rfl⟩
  cases Result.ok_injective call
  exact .inl rfl

def FindRun (h : eval.heap.Heap) (a : lists.At) (v e : Usize) (g : Gathered)
    (out : JunctionResult) :=
  ∃ ts ps x reps need, ElementVectors h a.place v e ts ps x ∧
    find_loop0 x a.look.ctx.program a.look.ctx.annotations a.look.ctx.tables a.look.ctx.request
      a.look.reps a.look.limit ps ps.len (alloc.vec.Vec.new _) none true = ok (reps,need) ∧
    FindCopies x a.look ps reps need ∧
    match need with
    | some p => out = (.Err p,x,g)
    | none => ∃ miss fs ys,
      find_loop1 x a.look.ctx.program a.look.ctx.annotations a.look.ctx.tables a.look.ctx.request
        a.look.reps a.look.limit ts reps none (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize =
          ok (x,miss,fs,ys) ∧
      (∃ k, Forces a.ctx.program.exprs.nodes.val x a.look ts reps miss fs ys k) ∧
      GraphRoom fs.val.length 1 ∧ GraphRoom ys.val.length 248 ∧
      match miss with
      | some p => out = (.Err p,x,g)
      | none => FindFinish x a ps reps fs ys g out

theorem findRun (word : Usize.max = 2^64-1) {h c Φ l cond gs R g out val} {xs : List Ir.Thunk}
    {a : lists.At} {v e : Usize} (env : RaiseEnv a.ctx c)
    (wf : WfHeap a.ctx.program.exprs.nodes.val h) (hn : WfExprs a.ctx.program.exprs.nodes.val)
    (room : Lists.ListRoom h) (cells : h.cells.val.length + (4*xs.length+3) ≤ 2^55)
    (fits : VecFits (h.cells.val.length + (4*xs.length+3)) keyedIndexBytes)
    (given : ReadRepsRep a.ctx.program.exprs.nodes.val h a.look.reps gs R)
    (storage : GivenStorage a.look.reps)
    (place : PlaceRep a.ctx.program.exprs.nodes.val h a.place ⟨Φ,.find l cond⟩)
    (expr : ExprRep a.ctx.program.exprs.nodes.val e.val cond)
    (value : ValueRep a.ctx.program.exprs.nodes.val h v.val val) (list : val.asList? = some xs)
    (start : GatherBound a.ctx.program.exprs.nodes.val h g 1)
    (call : lists.find h a v e g = ok out) : FindRun h a v e g out := by
  have cap := room.asList_len value list
  obtain ⟨⟨⟨ts,ps⟩,x⟩,make,grew,thunks,places⟩ := spec_imp_exists
    (element_places_spec wf hn room a.place v e value list place.1 place.2 expr)
  dsimp only at grew thunks places
  obtain ⟨ext,valid,le,small⟩ := grew
  have len : ps.val.length ≤ 2^30 := by rw [places.length_eq,elementPlaces_length]; exact cap
  have repsLink := readRepsRep_mono ext given
  unfold lists.find at call
  simp only [make,bind_ok,Std.uncurry_apply_pair] at call
  obtain ⟨⟨reps,need⟩,scan,call⟩ := (bind_eq_ok ..).mp call
  have copies := findCopies (look := a.look) word (by omega) repsLink storage len scan
  refine ⟨ts,ps,x,reps,need,elementVectors value list cap wf valid
    (heapBytes_of_cells valid (small room.2) (VecFits.mono fits (by omega) le_rfl)) make,scan,copies,?_⟩
  cases need with
  | some p => exact (Result.ok_injective call).symm
  | none =>
    obtain ⟨go,-,-,count,-⟩ := copies
    obtain ⟨⟨y,miss,fs,ys⟩,force,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨rfl,path,paid,rf,ry⟩ := forceScan (look := a.look) word valid (by omega) repsLink
      storage thunks (count.trans len) force
    refine ⟨miss,fs,ys,force,path,rf,ry,?_⟩
    cases miss with
    | some p => exact (Result.ok_injective call).symm
    | none =>
      obtain ⟨m,read,call⟩ := (bind_eq_ok ..).mp call
      by_cases skip : ps.len > 0#usize ∧ m = 0#usize
      · simp only [skip.1,skip.2,↓reduceIte] at call
        exact ⟨m,read,findSuffix (by simpa using count.trans len) read,by rw [ite_eq_left skip]; exact (Result.ok_injective call).symm⟩
      apply findFinish word env valid (small room.2) (VecFits.mono fits (by omega) le_rfl)
        (heapExtends_frame ext place.1)
        (by omega) len (start.extend ext) paid (count.trans len) read skip
      by_cases pos : ps.len > 0#usize
      · simp only [pos,show m ≠ 0#usize from fun z => skip ⟨pos,z⟩,↓reduceIte] at call
        exact call
      · simp only [pos,↓reduceIte,find_loop3_eq] at call
        exact call

end Lemma.Machine.GlobalBytes
