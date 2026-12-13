module
public import Proofs.Machine.BytesWitnessStores
public import Proofs.Machine.BytesRepScratch
public import Proofs.Machine.BytesUnitReads

/-! The supplied outcomes are consumed one at a time. A result overwritten
by the next add, or by the final Top join, has its own creator history. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.table

namespace Lemma.Machine.GlobalBytes

def ElemsStorage (el : RawElems) := Retained el.elems ∧ Retained el.families

theorem elemSpace (word : Usize.max = 2^64-1) {el} (sizes : SizedElems el)
    (made : Creator.BuiltElems el) (fam : Retained el.families) : ElemsStorage el := by
  obtain ⟨nodes,h,E,⟨ts,ht,bound,-⟩,cap⟩ := sizes
  have count := (thunksOf_length ht bound).trans cap
  exact ⟨retainSet word (setRoom_of_count ht (count.trans (by decide))) made.1,fam⟩

abbrev SupEnd := eval.heap.Heap × Rep × RawElems

def SupTurn (outs : alloc.vec.Vec eval.outcome.Outcome) (z : SupCursor)
    (step : ControlFlow SupCursor SupEnd) : Prop :=
  let (h,r,el,k) := z
  RepRoom r ∧ RepSets Retained r ∧ ElemsStorage el ∧
    match step with
    | .done q => q = (h,r,el)
    | .cont (h1,r1,el1,_) => ∃ o, outs.val[k.val]? = some o ∧
        Rep.add h r o = ok r1 ∧ RepAddWork h r o r1 ∧
        match o with
        | .Val v => eval.query.world.add_elements h v el = ok (h1,el1) ∧ AddedElements h v el (h1,el1)
        | .Violation _ => (h1,el1) = (h,el)

abbrev PaidSupHistory (outs : alloc.vec.Vec eval.outcome.Outcome) :=
  History (fun (h,r,el,k) => eval.query.world.World.supplied_rules_loop.body outs h r el k)
    (SupTurn outs)

theorem suppliedHistory (word : Usize.max = 2^64-1) {nodes h0 Os A el0 E outs z q}
    (cap : h0.cells.val.length ≤ 2^55) (zero : supKeyed Os = 0)
    (os : List.Forall₂ (OutcomeRep nodes h0) outs.val Os)
    (fam : Retained el0.families)
    (path : SupHistory outs (SupInv nodes h0 Os A el0 E) z q)
    (made : RepSets Built z.2.1) (elems : Creator.BuiltElems z.2.2.1) :
    StoreRun z.1 q.1 (PaidSupHistory outs z q) ∧ ElemsStorage q.2.2 ∧ RepSets Retained q.2.1 := by
  have point {h r el k} (inv : SupInv nodes h0 Os A el0 E (h,r,el,k))
      (src : RepSets Built r) (start : Creator.BuiltElems el) :
      RepRoom r ∧ RepSets Retained r ∧ ElemsStorage el ∧ h.cells.val.length ≤ 2^55 := by
    obtain ⟨h1,r1,el1,j,C,eq,-,grow,-,rep,-,same,thunks⟩ := inv
    cases eq
    have len : h.cells.val.length ≤ h0.cells.val.length + 2 * supKeyed (Os.take k.val) := grow.2.2.1
    have := supKeyed_take_le (Os := Os) k.val
    have small : h.cells.val.length ≤ 2^55 := by omega
    have room := repRoom_of_rep rep (small.trans (by decide))
    exact ⟨room,retainRep word room src,elemSpace word ⟨_,_,_,thunks,small⟩ start
      (by rw [same]; exact fam),small⟩
  induction path with
  | @stop z t call inv =>
    obtain ⟨h,r,el,k⟩ := z
    obtain ⟨room,kept,stored,-⟩ := point inv made elems
    have eq := call
    change eval.query.world.World.supplied_rules_loop.body outs h r el k = _ at eq
    unfold eval.query.world.World.supplied_rules_loop.body at eq
    dsimp only at eq
    split at eq
    · obtain ⟨o,_,eq⟩ := (bind_eq_ok ..).mp eq
      obtain ⟨r1,_,eq⟩ := (bind_eq_ok ..).mp eq
      obtain ⟨⟨h1,el1⟩,_,eq⟩ := (bind_eq_ok ..).mp eq
      obtain ⟨j,_,eq⟩ := (bind_eq_ok ..).mp eq
      cases Result.ok_injective eq
    cases Result.ok_injective eq
    exact ⟨.same (.stop call ⟨room,kept,stored,rfl⟩),stored,kept⟩
  | @more z u t call inv _ ih =>
    obtain ⟨h,r,el,k⟩ := z
    obtain ⟨room,kept,stored,small⟩ := point inv made elems
    obtain ⟨h0',r0,el0',j0,C,same,-,grow,-,rep,_⟩ := inv
    cases same
    have eq := call
    change eval.query.world.World.supplied_rules_loop.body outs h r el k = _ at eq
    unfold eval.query.world.World.supplied_rules_loop.body at eq
    dsimp only at eq
    split at eq
    · rename_i lt
      have index : k.val < outs.val.length := by simpa using lt
      obtain ⟨o,O,slot,_,outRep⟩ := forall₂_getElem?_both os index
      rw [alloc.vec.Vec.index_slice_index,(vec_index_usize_eq_ok_iff _ _ _).mpr slot,bind_ok] at eq
      obtain ⟨r1,add,eq⟩ := (bind_eq_ok ..).mp eq
      obtain ⟨⟨h1,el1⟩,extend,eq⟩ := (bind_eq_ok ..).mp eq
      obtain ⟨j,_,eq⟩ := (bind_eq_ok ..).mp eq
      cases Result.ok_injective eq
      have work := repAddWork word grow.2.1 small rep (heapExtends_outcome grow.1 outRep) add
      have next : Creator.BuiltElems el1 := by
        cases o with
        | Val => exact Creator.add_elements elems _ extend
        | Violation => cases Result.ok_injective extend; exact elems
      obtain ⟨tail,last⟩ := ih (Creator.addRep _ add) next
      refine ⟨?_,last⟩
      cases o with
      | Val =>
        exact (addedElements extend).join tail fun paid rest =>
          .more call ⟨room,kept,stored,_,slot,add,work,extend,paid⟩ rest
      | Violation =>
        cases Result.ok_injective extend
        exact tail.map fun rest => .more call ⟨room,kept,stored,_,slot,add,work,rfl⟩ rest
    · cases Result.ok_injective eq

/-- The optional row owns both path nodes even when it exceeds rows_limit. -/
def SupRowStores (h : eval.heap.Heap) (u dd limit : Usize) (q : SupOut) :=
  ∃ base key h3 path h4 n, DraftCall h (.PathPush base (.Label u)) key h3 ∧
    DraftCall h3 (.PathPush key (.Position 0#usize)) path h4 ∧
    eval.query.astep.key_rows h4 path = ok n ∧
    if n ≤ limit then ∃ row h5 v h6 thunk h7 ids value,
      DraftCall h4 (.Instance dd path (alloc.vec.Vec.new _).deref) row h5 ∧
      DraftCall h5 (.Inst row) v h6 ∧ DraftCall h6 (.Ready v) thunk h7 ∧
      eval.copies.one_id thunk = ok ids ∧ ids.val = [thunk] ∧ DraftCall h7 (.List ids.deref) value q.2
    else q.2 = h4

theorem supRowStores {h p u dd limit out q} (work : SupRowWork h p u dd limit out q) :
    StoreRun h q.2 (SupRowStores h u dd limit q) := by
  obtain ⟨inst,base,key,h3,path,h4,n,-,-,one,two,rows,-,last⟩ := work
  unfold eval.cells.path_push at one two
  have prefixRun := (StoreRun.intern one).join (.intern two) And.intro
  split at last
  · rename_i le
    obtain ⟨row,h5,v,h6,thunk,h7,ids,value,make,put,ready,copy,singleton,list,-⟩ := last
    unfold eval.cells.make_instance at make
    unfold eval.cells.value_inst at put
    unfold eval.cells.thunk_ready at ready
    unfold eval.cells.value_list at list
    have suffix := ((StoreRun.intern make).join (.intern put) And.intro).join
      ((StoreRun.intern ready).join (.intern list) And.intro) And.intro
    refine prefixRun.join suffix fun a b => ⟨base,key,h3,path,h4,n,a.1,a.2,rows,?_⟩
    rw [ite_eq_left le]
    exact ⟨row,h5,v,h6,thunk,h7,ids,value,b.1.1,b.1.2,b.2.1,copy,singleton,b.2.2⟩
  · rename_i gt
    subst q
    refine prefixRun.map fun a => ⟨base,key,h3,path,h4,n,a.1,a.2,rows,?_⟩
    rw [ite_eq_right gt]

def SupWrites (ctx : eval.context.Ctx) (h : eval.heap.Heap) (p : eval.outcome.Place)
    (limit : Usize) (q : SupOut) :=
  ∃ u ty o h1 out, eval.query.astep.unbound_given ctx h p = ok (some (u,ty)) ∧
    TypeSpace ty ∧ RaisePath ctx h p.frame (.Shape ty) o h1 ∧
    alloc.vec.Vec.push (alloc.vec.Vec.new _) o = ok out ∧
    (q = (out,h1) ∨ ∃ dd, SupRowWork h1 p u dd limit out q ∧ SupRowStores h1 u dd limit q)

theorem supWrites {nodes ctx h p limit q} (wf : WfHeap nodes h)
    (free : ∃ u ty, eval.query.astep.unbound_given ctx h p = ok (some (u,ty)) ∧ TypeSpace ty)
    (work : OutcomeWork ctx h p limit q) : StoreRun h q.2 (SupWrites ctx h p limit q) := by
  obtain ⟨u,ty,call,space⟩ := free
  rcases work with ⟨none,-⟩ | ⟨label,t,o,h1,out,read,-,raise,push,-,tail⟩
  · cases Result.ok_injective (none.symm.trans call)
  cases Result.ok_injective (read.symm.trans call)
  have run := raiseRun wf (by intro t eq; cases eq; exact space) raise
  rcases tail with rfl | ⟨dd,row⟩
  · exact run.map fun paid => ⟨_,_,_,_,_,call,space,paid,push,.inl rfl⟩
  exact run.join (supRowStores row) fun paid stores =>
    ⟨_,_,_,_,_,call,space,paid,push,.inr ⟨dd,row,stores⟩⟩

def SupStorage : SupCheck := fun W h p rep el q =>
  ∃ outs h1 mid empty,
    eval.query.astep.supplied_outcomes W.ctx h p W.rows_limit = ok (outs,h1) ∧
    OutcomeWork W.ctx h p W.rows_limit (outs,h1) ∧ h1.cells.val.length ≤ 2^55 ∧
    SupWrites W.ctx h p W.rows_limit (outs,h1) ∧ GraphRoom outs.val.length outcomeBytes ∧
    eval.query.world.World.supplied_rules_loop h1 rep el outs 0#usize = ok (q.2.1,mid,q.2.2.2) ∧
    PaidSupHistory outs (h1,rep,el,0#usize) (q.2.1,mid,q.2.2.2) ∧
    Parts.empty = ok empty ∧ PartSets Retained empty ∧
    mid.join (.Top empty) = ok q.2.2.1 ∧ JoinWork mid (.Top empty) ∧ ElemsStorage q.2.2.2

theorem suppliedStorage (word : Usize.max = 2^64-1) {W h p r el q}
    (src : RepSets Retained r) (start : ElemsStorage el)
    (free : ∃ u ty, eval.query.astep.unbound_given W.ctx h p = ok (some (u,ty)) ∧ TypeSpace ty)
    (raw : SupTrace W h p r el q) (cap : q.2.1.cells.val.length ≤ 2^55) (bytes : HeapBytes q.2.1) :
    SupStorage W h p r el q ∧ ElemsStorage q.2.2.2 := by
  obtain ⟨outs,h1,mid,empty,nodes,Os,A,E,C,create,work,wf,len,os,zero,ext,run,path,new,rep,top,joined⟩ := raw
  have small := ext.length_le.trans cap
  obtain ⟨paid,stored,_⟩ := suppliedHistory word small zero os start.2 path (builtRepOfRetained src)
    ⟨retainedBuilt start.1,retainedBuilt start.2⟩
  have both := ((supWrites wf free work).join paid And.intro).paid wf word bytes
  have fresh := retainRep word (repRoom_of_rep top (cap.trans (by decide))) (Creator.emptyParts _ new)
  exact ⟨⟨outs,h1,mid,empty,create,work,small,both.1,
    graphRoom (by unfold VecFits outcomeBytes isizeMax; omega) (by decide),run,both.2,new,fresh,
    joined,joinWork word cap rep top,stored⟩,stored⟩

end Lemma.Machine.GlobalBytes
