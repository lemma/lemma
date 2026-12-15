module
public import Proofs.Machine.BytesKeyScan
public import Proofs.Machine.BytesKeyOut

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.query.table
open Lemma.eval.query.astep.lists Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.Ir.AbsStep Lemma.Ir.Room Lemma.Link.RoomLedger

namespace Lemma.Machine.GlobalBytes

def ValuesCopy (r : Rep) (v : IdVec) :=
  match r with
  | .Top _ => False
  | .Single x => (alloc.vec.Vec.new Usize).extend_from_slice core.clone.CloneUsize
      (Array.make 1#usize [x]).to_slice = ok v
  | .Plain _ p => ∃ a b, alloc.slice.Slice.to_vec core.clone.CloneUsize p.insts.items.deref = ok a ∧
      GraphRoom a.val.length idBytes ∧
      a.extend_from_slice core.clone.CloneUsize p.lists.items.deref = ok b ∧
      GraphRoom b.val.length idBytes ∧
      b.extend_from_slice core.clone.CloneUsize p.other.items.deref = ok v

def ValuesWork (a : At) (v : IdVec) :=
  GraphRoom v.val.length idBytes ∧ ∃ q r, key_values_of a q = ok v ∧
    a.look.reps.rep q = ok (some r) ∧ values_of r = ok v ∧ ValuesCopy r v

theorem extendedLength {v y : IdVec} {s : Slice Usize}
    (call : v.extend_from_slice core.clone.CloneUsize s = ok y) : v.val.length ≤ y.val.length := by
  unfold alloc.vec.Vec.extend_from_slice at call
  split at call
  · obtain ⟨xs,_,eq⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective eq
    simp
  · exact (fail_not_ok call).elim

theorem valuesWork {a v} (one : v.val.length = 1)
    (source : ∃ q, key_values_of a q = ok v) : ValuesWork a v := by
  obtain ⟨q,call⟩ := source
  have work := call
  unfold key_values_of at work
  obtain ⟨o,fetch,work⟩ := (bind_eq_ok ..).mp work
  cases o with
  | none => exact (fail_not_ok work).elim
  | some r =>
    refine ⟨wideRoomOf (by omega) (by decide),q,r,call,fetch,work,?_⟩
    cases r with
    | Top => exact (fail_not_ok work).elim
    | Single => simpa only [values_of,ValuesCopy,lift,bind_ok] using work
    | Plain b p =>
      unfold values_of at work
      obtain ⟨u,copy,work⟩ := (bind_eq_ok ..).mp work
      obtain ⟨w,add,more⟩ := (bind_eq_ok ..).mp work
      have l1 := extendedLength add
      have l2 := extendedLength more
      exact ⟨u,w,copy,wideRoomOf (by omega) (by decide),add,wideRoomOf (by omega) (by decide),more⟩

def ProductStorage (h : eval.heap.Heap) (a : At) (pool : Slice Choice) (spans : Slice IdVec)
    (index : Bool) (g : Gathered) (hv : eval.heap.Heap) (out : Gathered) :=
  ∃ lens pick ch vs ls kp s row o rp t,
    keyed_values_loop0 spans spans.len (alloc.vec.Vec.new _) 0#usize = ok lens ∧
    GraphRoom lens.val.length idBytes ∧
    alloc.vec.from_elem core.clone.CloneUsize 0#usize spans.len = ok pick ∧
    GraphRoom pick.val.length idBytes ∧
    keyed_values_loop1_loop0 a.ctx.program a.ctx.annotations a.ctx.tables
      a.ctx.request a.look.ctx.program a.look.ctx.annotations a.look.ctx.tables a.look.ctx.request
      a.look.reps a.look.limit a.place a.rho pool spans spans.len pick
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize = ok (ch,vs,ls) ∧
    GraphRoom ch.val.length idBytes ∧ GraphRoom vs.val.length chunkBytes ∧
    (∀ v ∈ vs.val, ValuesWork a v) ∧ GraphRoom ls.val.length idBytes ∧
    alloc.vec.from_elem core.clone.CloneUsize 0#usize vs.len = ok kp ∧ GraphRoom kp.val.length idBytes ∧
    keyed_values_loop1_loop1_loop0 pool spans.len ch vs kp (alloc.vec.Vec.new _) 0#usize 0#usize = ok row ∧
    GraphRoom row.val.length idBytes ∧ eval.keyed.keyed_out a.ctx h a.place.frame index row.deref = ok (some o,hv) ∧
    KeyedPath a.ctx h a.place.frame index row.deref o hv ∧
    Rep.of_outcome hv o = ok rp ∧ Joined g rp out ∧
    advance kp.slice ls.deref = ok (false,t) ∧ advance pick.slice lens.deref = ok (false,s)

theorem productStorage (word : Usize.max = 2^64-1) {h a pool spans b g count hv out n}
    (work : ProductData h a pool spans b g count hv out)
    (small : spans.val.length ≤ 2^30) (keys : count ≤ 2^50)
    (cellSizes : CellsSmall h) (before : WfHeap a.ctx.program.exprs.nodes.val h) (cap : h.cells.val.length ≤ 2^55)
    (bytes : HeapBytes hv) (wf : WfHeap a.ctx.program.exprs.nodes.val hv) (cells : hv.cells.val.length ≤ 2^55)
    (bound : GatherBound a.ctx.program.exprs.nodes.val hv g n) (size : n ≤ graphLimit) :
    ProductStorage h a pool spans b g hv out := by
  obtain ⟨lens,pick,lensCall,hil,pickCall,hip,ch,vs,ls,kp,s,chosenCall,hch,hvs,nested,hls,
    keyCall,hkp,⟨row,o,O,rp,t,flat,rowBound,generated,input,rep,made,join,inner⟩,outer⟩ := work
  obtain ⟨r,eq,valid⟩ := spec_imp_exists (QueryTable.rep_of_outcome_spec wf rep)
  cases Result.ok_injective (eq.symm.trans made)
  have paid := retainRep word (repRoom_of_rep valid (cells.trans (by decide))) (outcomeBuilt made)
  have added := (joined word wf cells bound size ⟨⟨_,valid⟩,paid⟩ join).1
  replace hil := congrArg List.length hil
  replace hip := congrArg List.length hip
  replace hls := congrArg List.length hls
  replace hkp := congrArg List.length hkp
  simp only [List.length_map,List.length_replicate] at hil hip hls hkp
  exact ⟨lens,pick,ch,vs,ls,kp,s,row,o,rp,t,lensCall,wideRoomOf (by omega) (by decide),
    pickCall,wideRoomOf (by omega) (by decide),chosenCall,wideRoomOf (by omega) (by decide),
    wideRoomOf (by omega) (by decide),fun v mem => valuesWork (nested v mem).1 (nested v mem).2,
    wideRoomOf (by omega) (by decide),keyCall,wideRoomOf (by omega) (by decide),
    flat,wideRoomOf (by omega) (by decide),generated,
    keyedPath word cellSizes input (by simpa using rowBound) before cap wf bytes cells generated,made,added,inner,outer⟩

end Lemma.Machine.GlobalBytes
