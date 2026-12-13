module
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
        | .Val v => eval.query.world.add_elements h v el = ok (h1,el1)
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
    PaidSupHistory outs z q ∧ ElemsStorage q.2.2 ∧ RepSets Retained q.2.1 := by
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
    exact ⟨.stop call ⟨room,kept,stored,rfl⟩,stored,kept⟩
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
      refine ⟨.more call ⟨room,kept,stored,o,slot,add,work,?_⟩ tail,last⟩
      cases o with
      | Val => exact extend
      | Violation => exact (Result.ok_injective extend).symm
    · cases Result.ok_injective eq

def SupStorage : SupCheck := fun W h p rep el q =>
  ∃ outs h1 mid empty,
    eval.query.astep.supplied_outcomes W.ctx h p W.rows_limit = ok (outs,h1) ∧
    OutcomeWork W.ctx h p W.rows_limit (outs,h1) ∧ h1.cells.val.length ≤ 2^55 ∧
    GraphRoom outs.val.length outcomeBytes ∧
    eval.query.world.World.supplied_rules_loop h1 rep el outs 0#usize = ok (q.2.1,mid,q.2.2.2) ∧
    PaidSupHistory outs (h1,rep,el,0#usize) (q.2.1,mid,q.2.2.2) ∧
    Parts.empty = ok empty ∧ PartSets Retained empty ∧
    mid.join (.Top empty) = ok q.2.2.1 ∧ JoinWork mid (.Top empty) ∧ ElemsStorage q.2.2.2

theorem suppliedStorage (word : Usize.max = 2^64-1) {W h p r el q}
    (src : RepSets Retained r) (start : ElemsStorage el)
    (raw : SupTrace W h p r el q) (cap : q.2.1.cells.val.length ≤ 2^55) :
    SupStorage W h p r el q ∧ ElemsStorage q.2.2.2 := by
  obtain ⟨outs,h1,mid,empty,nodes,Os,A,E,C,create,work,len,os,zero,ext,run,path,new,rep,top,joined⟩ := raw
  have small := ext.length_le.trans cap
  obtain ⟨paid,stored,_⟩ := suppliedHistory word small zero os start.2 path (builtRepOfRetained src)
    ⟨retainedBuilt start.1,retainedBuilt start.2⟩
  have fresh := retainRep word (repRoom_of_rep top (cap.trans (by decide))) (Creator.emptyParts _ new)
  exact ⟨⟨outs,h1,mid,empty,create,work,small,
    graphRoom (by unfold VecFits outcomeBytes isizeMax; omega) (by decide),run,paid,new,fresh,
    joined,joinWork word cap rep top,stored⟩,stored⟩

end Lemma.Machine.GlobalBytes
