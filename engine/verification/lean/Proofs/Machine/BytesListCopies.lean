module
public import Proofs.Machine.BytesListScan

/-! Copies in input order. Find tests for a possible false, while the key operators
test for emptiness. A miss returns the path up to the exact discarded prefix. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.query.table
open Lemma.eval.query.astep.lists Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.Ir.AbsStep Lemma.Ir.Room Lemma.Link.RoomLedger

namespace Lemma.Machine.GlobalBytes

def GivenCopy (rr : ReadReps) (p : eval.outcome.Place) (x r : Rep) :=
  rr.rep p = ok (some x) ∧ RepSets Retained x ∧ x.copy = ok r ∧
    CopiesOfRep r ∧ RepSets Retained r

theorem givenCopy (word : Usize.max = 2^64-1) {nodes rr gs R p x y} {h : eval.heap.Heap}
    (cells : h.cells.val.length ≤ 2^55) (given : ReadRepsRep nodes h rr gs R)
    (storage : GivenStorage rr) (get : rr.rep p = ok (some x)) (copy : x.copy = ok y) :
    GivenCopy rr p x y ∧ PaidRep nodes h y := by
  have mem := givenMember get
  obtain ⟨π,-,rep⟩ := QuerySearch.forall₂_mem_left given.2 mem
  obtain ⟨u,eq,made⟩ := spec_imp_exists (QueryTable.rep_copy_spec rep
    (by have := repRep_size_le_cells rep; omega))
  cases Result.ok_injective (eq.symm.trans copy)
  have nested := repRoom_of_rep made (by omega)
  have kept := retainRep word nested (repStart copy)
  exact ⟨⟨get,storage.nested _ mem,copy,repCopies word copy nested,kept⟩,⟨_,made⟩,kept⟩

inductive OrderedCopies (rr : ReadReps) (ps : List eval.outcome.Place)
    (test : Rep → Rep → Result Bool) (start : Bool) : RepVec → Bool → Prop where
  | fresh : OrderedCopies rr ps test start (alloc.vec.Vec.new _) start
  | push {v p src x u b} : OrderedCopies rr ps test start v start →
      ps[v.val.length]? = some p → GivenCopy rr p src x → test src x = ok b →
      v.push x = ok u → GraphRoom u.val.length 224 → OrderedCopies rr ps test start u b

def OrderedResult (look : Look) (ps : PlaceSlice) (a : core.result.Result RepVec eval.outcome.Place) :=
  ∃ v empty, OrderedCopies look.reps ps.val (fun _ => Rep.is_empty) false v empty ∧
    GraphRoom v.val.length 224 ∧
    match a with
    | .Ok y => y = v ∧ (empty = true ∨ v.val.length = ps.val.length)
    | .Err p => empty = false ∧ ps.val[v.val.length]? = some p ∧ look.reps.rep p = ok none

theorem repsOrdered (word : Usize.max = 2^64-1) {nodes gs R a} {h : eval.heap.Heap}
    {look : Look} {ps : PlaceSlice} (cells : h.cells.val.length ≤ 2^55)
    (given : ReadRepsRep nodes h look.reps gs R) (storage : GivenStorage look.reps)
    (len : ps.val.length ≤ 2^30) (call : reps_in_order look ps = ok a) :
    OrderedResult look ps a := by
  unfold reps_in_order reps_in_order_loop at call
  refine QueryCanon.loop_ok_inv
    (fun z : RepVec × Bool × Usize => OrderedCopies look.reps ps.val (fun _ => Rep.is_empty) false z.1 z.2.1 ∧
      z.1.val.length = z.2.2.val ∧ z.2.2.val ≤ ps.val.length)
    (OrderedResult look ps) ?_ ⟨.fresh,rfl,by simp⟩ call
  rintro ⟨v,b,k⟩ ⟨prior,eq,le⟩ out body
  change reps_in_order_loop.body look.ctx.program look.ctx.annotations look.ctx.tables
    look.ctx.request look.reps look.limit ps v b k = ok out at body
  dsimp only [reps_in_order_loop.body] at body
  dsimp only at eq le
  have room := repVectorRoom (show v.val.length ≤ 2^30 by omega)
  cases b with
  | true =>
    cases Result.ok_injective body
    exact ⟨v,true,prior,room,rfl,.inl rfl⟩
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at body
    split at body
    · have lt : k.val < ps.val.length := by scalar_tac
      obtain ⟨p,get,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨answer,query,body⟩ := (bind_eq_ok ..).mp body
      have slot := QueryCanon.slice_index_eq_ok get
      rw [← eq] at slot
      unfold rep_copy at query
      obtain ⟨opt,find,query⟩ := (bind_eq_ok ..).mp query
      cases opt with
      | none =>
        cases Result.ok_injective query
        simp only [branch_err',from_residual_err',bind_ok] at body
        cases Result.ok_injective body
        exact ⟨v,false,prior,room,rfl,slot,find⟩
      | some r =>
        obtain ⟨x,copy,query⟩ := (bind_eq_ok ..).mp query
        cases Result.ok_injective query
        simp only [branch_ok',bind_ok] at body
        obtain ⟨e,test,body⟩ := (bind_eq_ok ..).mp body
        obtain ⟨u,push,body⟩ := (bind_eq_ok ..).mp body
        obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
        cases Result.ok_injective body
        have step : j.val = k.val + 1 := by simpa using (usize_add_eq_ok.mp inc).2
        have size : u.val.length = j.val := by simp [Replay.vec_push_ok_val push,eq,step]
        exact ⟨.push prior slot (givenCopy word cells given storage find copy).1 test push
          (repVectorRoom (by dsimp only; omega)),size,by dsimp only; omega⟩
    · cases Result.ok_injective body
      exact ⟨v,false,prior,room,rfl,.inr (by scalar_tac)⟩

def FindCopies (h : eval.heap.Heap) (look : Look) (ps : ReadVec) (v : RepVec)
    (need : Option eval.outcome.Place) :=
  ∃ go, OrderedCopies look.reps ps.val (fun r _ => eval.query.decide.may_bool h false r) true v go ∧
    GraphRoom v.val.length 224 ∧ v.val.length ≤ ps.val.length ∧
    match need with
    | none => go = false ∨ v.val.length = ps.val.length
    | some p => go = true ∧ ps.val[v.val.length]? = some p ∧ look.reps.rep p = ok none

theorem findCopies (word : Usize.max = 2^64-1) {nodes gs R v need} {h : eval.heap.Heap}
    {look : Look} {ps : ReadVec} (cells : h.cells.val.length ≤ 2^55)
    (given : ReadRepsRep nodes h look.reps gs R) (storage : GivenStorage look.reps)
    (len : ps.val.length ≤ 2^30)
    (call : find_loop0 h look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      look.reps look.limit ps ps.len (alloc.vec.Vec.new _) none true = ok (v,need)) :
    FindCopies h look ps v need := by
  unfold find_loop0 at call
  refine QueryCanon.loop_ok_inv
    (fun z : RepVec × Option eval.outcome.Place × Bool =>
      OrderedCopies look.reps ps.val (fun r _ => eval.query.decide.may_bool h false r) true z.1 z.2.2 ∧
      z.1.val.length ≤ ps.val.length ∧ (∀ p, z.2.1 = some p → z.2.2 = true ∧
        ps.val[z.1.val.length]? = some p ∧ look.reps.rep p = ok none))
    (fun z => FindCopies h look ps z.1 z.2) ?_ ⟨.fresh,by simp,by simp⟩ call
  rintro ⟨u,miss,go⟩ ⟨prior,le,err⟩ out body
  change find_loop0.body h look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
    look.reps look.limit ps ps.len u miss go = ok out at body
  dsimp only at le err
  have room := repVectorRoom (le.trans len)
  cases miss with
  | some p =>
    cases Result.ok_injective body
    exact ⟨go,prior,room,le,err p rfl⟩
  | none =>
    cases go with
    | false =>
      cases Result.ok_injective body
      exact ⟨false,prior,room,le,.inl rfl⟩
    | true =>
      simp only [find_loop0.body,core.option.Option.is_none,Option.isNone_none,↓reduceIte] at body
      split at body
      · have lt : u.val.length < ps.val.length := by scalar_tac
        obtain ⟨p,get,body⟩ := (bind_eq_ok ..).mp body
        obtain ⟨answer,query,body⟩ := (bind_eq_ok ..).mp body
        have slot := (vec_index_usize_eq_ok_iff ..).mp get
        rw [alloc.vec.Vec.len_val] at slot
        unfold rep_of at query
        obtain ⟨o,fetch,query⟩ := (bind_eq_ok ..).mp query
        cases o with
        | none =>
          cases Result.ok_injective query
          cases Result.ok_injective body
          exact ⟨prior,le,by intro q eq; cases eq; exact ⟨rfl,slot,fetch⟩⟩
        | some x =>
          cases Result.ok_injective query
          obtain ⟨b,test,body⟩ := (bind_eq_ok ..).mp body
          obtain ⟨y,copy,body⟩ := (bind_eq_ok ..).mp body
          obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
          cases Result.ok_injective body
          have size : w.val.length ≤ ps.val.length := by
            rw [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
            omega
          exact ⟨.push prior slot (givenCopy word cells given storage fetch copy).1 test push
            (repVectorRoom (size.trans len)),size,by simp⟩
      · cases Result.ok_injective body
        exact ⟨true,prior,room,le,.inr (by scalar_tac)⟩

end Lemma.Machine.GlobalBytes
