module
public import Proofs.Machine.BytesListCopies

/-! Forcing a ready thunk makes an outcome rep. Pending thunks may need another
place, be empty, or copy a given rep. A suspended scan discards both parallel vectors. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.query.table
open Lemma.eval.query.astep.lists Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.Ir.AbsStep Lemma.Ir.Room Lemma.Link.RoomLedger

namespace Lemma.Machine.GlobalBytes

abbrev FoundItem := Option (Rep × Option eval.outcome.Place)
abbrev FoundVec := alloc.vec.Vec FoundItem
abbrev Flags := alloc.vec.Vec Bool
abbrev ForceAnswer := core.result.Result FoundItem eval.outcome.Place

def Forced (nodes : List ir.program.Node) (h : eval.heap.Heap) (look : Look)
    (t : Usize) (a : ForceAnswer) : Prop :=
  forced_of h look t = ok (a,h) ∧
  match a with
  | .Err p => thunk_read h t = ok (.Err p) ∧ look.reps.rep p = ok none
  | .Ok none => ∃ p r, thunk_read h t = ok (.Err p) ∧ look.reps.rep p = ok (some r) ∧
      r.is_empty = ok true ∧ RepSets Retained r
  | .Ok (some (r,q)) => PaidRep nodes h r ∧
      match q with
      | none => ∃ v, thunk_read h t = ok (.Ok v) ∧ Rep.of_outcome h (.Val v) = ok r
      | some p => thunk_read h t = ok (.Err p) ∧ ∃ x, x.is_empty = ok false ∧ GivenCopy look.reps p x r

theorem forced (word : Usize.max = 2^64-1) {nodes h gs R a y u} {look : Look} {t : Usize}
    (wf : WfHeap nodes h) (cells : h.cells.val.length ≤ 2^55)
    (given : ReadRepsRep nodes h look.reps gs R) (storage : GivenStorage look.reps)
    (thunk : ThunkRep nodes h t.val u) (call : forced_of h look t = ok (a,y)) :
    y = h ∧ Forced nodes h look t a := by
  have edge := call
  unfold forced_of at call
  cases u with
  | ready v =>
    obtain ⟨r,read,x,rfl,rep⟩ := spec_imp_exists (thunk_read_ready thunk)
    rw [read,bind_ok] at call
    obtain ⟨z,make,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    obtain ⟨w,eq,made⟩ := spec_imp_exists (QueryTable.rep_of_outcome_spec wf
      (OutcomeRep.val (x := v) (v := x) rep))
    cases Result.ok_injective (eq.symm.trans make)
    exact ⟨rfl,edge,⟨⟨_,made⟩,retainRep word (repRoom_of_rep made (by omega)) (outcomeBuilt make)⟩,
      x,read,make⟩
  | pending e f =>
    obtain ⟨r,read,p,rfl,-⟩ := spec_imp_exists (thunk_read_pending thunk)
    rw [read,bind_ok] at call
    obtain ⟨o,fetch,call⟩ := (bind_eq_ok ..).mp call
    unfold rep_of at fetch
    obtain ⟨opt,get,fetch⟩ := (bind_eq_ok ..).mp fetch
    cases opt with
    | none =>
      cases Result.ok_injective fetch
      simp only [branch_err',from_residual_err',bind_ok] at call
      cases Result.ok_injective call
      exact ⟨rfl,edge,read,get⟩
    | some src =>
      cases Result.ok_injective fetch
      simp only [branch_ok',bind_ok] at call
      obtain ⟨b,empty,call⟩ := (bind_eq_ok ..).mp call
      cases b with
      | true =>
        cases Result.ok_injective call
        exact ⟨rfl,edge,p,src,read,get,empty,storage.nested _ (givenMember get)⟩
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte] at call
        obtain ⟨z,copy,call⟩ := (bind_eq_ok ..).mp call
        cases Result.ok_injective call
        obtain ⟨path,paid⟩ := givenCopy word cells given storage get copy
        exact ⟨rfl,edge,paid,read,src,empty,path⟩

theorem foundRoom {n : Nat} (cap : n ≤ 2^30) : GraphRoom n 248 :=
  graphRoomWide (by unfold VecFits isizeMax; omega) (by decide)

def ForceEvent (nodes : List ir.program.Node) (h : eval.heap.Heap) (look : Look)
    (ts : IdVec) (reps : RepVec) (k : Usize) (flags : Flags) (found : FoundVec)
    (need : Option eval.outcome.Place) (fs : Flags) (ys : FoundVec) : Prop :=
  ∃ r b, reps.val[k.val]? = some r ∧ eval.query.decide.may_bool h true r = ok b ∧
  match need with
  | some p => b = true ∧ fs = flags ∧ ys = found ∧ ∃ t, ts.val[k.val]? = some t ∧ Forced nodes h look t (.Err p)
  | none => ∃ item, flags.push item.isSome = ok fs ∧ found.push item = ok ys ∧
      (if b then ∃ t, ts.val[k.val]? = some t ∧ Forced nodes h look t (.Ok item) else item = none)

inductive Forces (nodes : List ir.program.Node) (h : eval.heap.Heap) (look : Look)
    (ts : IdVec) (reps : RepVec) : Option eval.outcome.Place → Flags → FoundVec → Usize → Prop where
  | start : Forces nodes h look ts reps none (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize
  | next {flags found k need fs ys j} : Forces nodes h look ts reps none flags found k →
      find_loop1.body look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
        look.reps look.limit ts reps h none flags found k = ok (.cont (h,need,fs,ys,j)) →
      ForceEvent nodes h look ts reps k flags found need fs ys →
      GraphRoom fs.val.length 1 → GraphRoom ys.val.length 248 →
      Forces nodes h look ts reps need fs ys j

def FoundPaid (nodes : List ir.program.Node) (h : eval.heap.Heap) (v : FoundVec) :=
  ∀ r q, some (r,q) ∈ v.val → PaidRep nodes h r

theorem forceScan (word : Usize.max = 2^64-1) {nodes h gs R y need fs ys xs}
    {look : Look} {ts : IdVec} {reps : RepVec}
    (wf : WfHeap nodes h) (cells : h.cells.val.length ≤ 2^55)
    (given : ReadRepsRep nodes h look.reps gs R) (storage : GivenStorage look.reps)
    (thunks : List.Forall₂ (fun (t : Usize) u => ThunkRep nodes h t.val u) ts.val xs)
    (len : reps.val.length ≤ 2^30)
    (scan : find_loop1 h look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      look.reps look.limit ts reps none (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize =
        ok (y,need,fs,ys)) :
    y = h ∧ (∃ k, Forces nodes h look ts reps need fs ys k) ∧ FoundPaid nodes h ys ∧
      GraphRoom fs.val.length 1 ∧ GraphRoom ys.val.length 248 := by
  unfold find_loop1 at scan
  refine QueryCanon.loop_ok_inv
    (fun z : eval.heap.Heap × Option eval.outcome.Place × Flags × FoundVec × Usize =>
      z.1 = h ∧ Forces nodes h look ts reps z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ∧
      FoundPaid nodes h z.2.2.2.1 ∧ z.2.2.1.val.length ≤ z.2.2.2.2.val ∧
      z.2.2.2.1.val.length ≤ z.2.2.2.2.val ∧ z.2.2.2.2.val ≤ reps.val.length)
    (fun z => z.1 = h ∧ (∃ k, Forces nodes h look ts reps z.2.1 z.2.2.1 z.2.2.2 k) ∧
      FoundPaid nodes h z.2.2.2 ∧ GraphRoom z.2.2.1.val.length 1 ∧ GraphRoom z.2.2.2.val.length 248)
    ?_ ⟨rfl,.start,by simp [FoundPaid],by simp,by simp,by simp⟩ scan
  rintro ⟨x,n,f,v,k⟩ ⟨eq,prior,paid,lf,lv,le⟩ out body
  dsimp only at eq prior paid lf lv le
  subst x
  change find_loop1.body look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
    look.reps look.limit ts reps h n f v k = ok out at body
  have edge := body
  dsimp only [find_loop1.body] at body
  by_cases run : n = none ∧ k < reps.len
  · obtain ⟨rfl,lt⟩ := run
    have small : k.val < reps.val.length := by scalar_tac
    simp only [core.option.Option.is_none,Option.isNone_none,lt,↓reduceIte] at body
    obtain ⟨r,atRep,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨b,test,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨z,m,a,u⟩,act,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have step : j.val = k.val + 1 := by simpa using (usize_add_eq_ok.mp inc).2
    have event : z = h ∧ ForceEvent nodes h look ts reps k f v m a u := by
      have slotR := (vec_index_usize_eq_ok_iff ..).mp atRep
      cases b with
      | true =>
        simp only [↓reduceIte] at act
        obtain ⟨t,get,act⟩ := (bind_eq_ok ..).mp act
        obtain ⟨⟨ans,y⟩,call,act⟩ := (bind_eq_ok ..).mp act
        have slot := (vec_index_usize_eq_ok_iff ..).mp get
        obtain ⟨th,-,valid⟩ := QuerySearch.forall₂_mem_left thunks (List.mem_of_getElem? slot)
        obtain ⟨rfl,path⟩ := forced word wf cells given storage valid call
        cases ans with
        | Err p =>
          simp only [bind_ok,Std.uncurry_apply_pair] at act
          cases Result.ok_injective act
          exact ⟨rfl,r,true,slotR,test,rfl,rfl,rfl,t,slot,path⟩
        | Ok item =>
          obtain ⟨⟨need1,fs1,ys1⟩,pushes,act⟩ := (bind_eq_ok ..).mp act
          obtain ⟨a',push,pushes⟩ := (bind_eq_ok ..).mp pushes
          obtain ⟨u',append,pushes⟩ := (bind_eq_ok ..).mp pushes
          cases Result.ok_injective pushes
          cases Result.ok_injective act
          exact ⟨rfl,r,true,slotR,test,item,push,append,t,slot,path⟩
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte] at act
        obtain ⟨a',push,act⟩ := (bind_eq_ok ..).mp act
        obtain ⟨u',append,act⟩ := (bind_eq_ok ..).mp act
        cases Result.ok_injective act
        exact ⟨rfl,r,false,slotR,test,none,push,append,rfl⟩
    obtain ⟨same,event⟩ := event
    subst z
    have data : FoundPaid nodes h u ∧ a.val.length ≤ j.val ∧ u.val.length ≤ j.val := by
      obtain ⟨src,may,-,-,event⟩ := event
      cases m with
      | some p =>
        obtain ⟨-,rfl,rfl,-⟩ := event
        exact ⟨paid,by omega,by omega⟩
      | none =>
        obtain ⟨item,push,append,source⟩ := event
        rw [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
        have contents := Replay.vec_push_ok_val append
        refine ⟨?_,by omega,by rw [contents,List.length_append,List.length_singleton]; omega⟩
        intro rep q mem
        rw [contents] at mem
        rcases List.mem_append.mp mem with old | new
        · exact paid _ _ old
        cases List.mem_singleton.mp new
        split at source
        case isFalse => cases source
        obtain ⟨t,-,path⟩ := source
        exact path.2.1
    obtain ⟨keep,la,lu⟩ := data
    exact ⟨rfl,.next prior edge event (wideRoomOf (by dsimp only; omega) (by decide)) (foundRoom (by dsimp only; omega)),
      keep,la,lu,by dsimp only; omega⟩
  · have stop : out = .done (h,n,f,v) := by
      cases n with
      | some => exact (Result.ok_injective body).symm
      | none =>
        have ge : ¬ k < alloc.vec.Vec.len reps := fun lt => run ⟨rfl,lt⟩
        simp only [core.option.Option.is_none,Option.isNone_none,ge,↓reduceIte] at body
        exact (Result.ok_injective body).symm
    subst out
    exact ⟨rfl,⟨k,prior⟩,paid,wideRoomOf (by dsimp only; omega) (by decide),
      foundRoom (by dsimp only; omega)⟩

end Lemma.Machine.GlobalBytes
