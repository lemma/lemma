module
public import Proofs.Machine.BytesRawUnit
public import Proofs.Query.SegmentSpace
public import Proofs.Query.ComputeReads
public import Proofs.Steps.GrowGivenFinal

/-! Private path traversal in a supplied factor. A row is charged only
after both the member and the selected thunk have succeeded. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.given

namespace Lemma.Machine.GlobalBytes

abbrev OutcomeVec := alloc.vec.Vec eval.outcome.Outcome

abbrev givenAppendBody (src : ReadVec) (z : RawCursor eval.outcome.Place) :=
  instance_at_loop0_loop0.body src z.1 z.2

abbrev Appended (v src out : ReadVec) :=
  CountedPushPath (givenAppendBody src) src.val.length placeBytes v out

theorem appended {v src out : ReadVec} (le : v.val.length + src.val.length ≤ 2^32)
    (call : instance_at_loop0_loop0 v src 0#usize = ok out) : Appended v src out := by
  refine pushPathWide le (by decide) call ?_
  intro u i r body
  dsimp only [givenAppendBody,instance_at_loop0_loop0.body] at body
  split at body
  · obtain ⟨x,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨y,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
  · cases Result.ok_injective body
    exact ⟨by scalar_tac,rfl⟩

theorem forcedLength {h m t rs o} (call : eval.reads.force h m t = ok (.Got rs o)) :
    rs.val.length ≤ 1 := by
  unfold eval.reads.force at call
  obtain ⟨c,-,call⟩ := (bind_eq_ok ..).mp call
  cases c <;> try solve | simp at call
  · cases Result.ok_injective call; simp
  obtain ⟨opt,-,call⟩ := (bind_eq_ok ..).mp call
  cases opt with
  | none => simp at call
  | some x =>
    obtain ⟨v,push,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    have one := spec_at (P := fun w => w.val = [_]) (s1_one_place _) push
    simp [one]

abbrev AtCursor := eval.heap.Heap × Usize × Usize × ReadVec × Usize
abbrev atBody (ctx : eval.context.Ctx) (m : eval.outcome.Memo) (segs : alloc.vec.Vec eval.heap.Seg)
    (z : AtCursor) :=
  instance_at_loop0.body ctx.program.exprs ctx.program.definitions ctx.program.measures
    ctx.program.root ctx.annotations ctx.tables ctx.request m segs z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

def AtWrites (m : eval.outcome.Memo) (n : Nat) (z : AtCursor)
    (r : ControlFlow AtCursor (eval.given.InstanceAt × eval.heap.Heap)) : Prop :=
  let v := z.2.2.2.1
  let i := z.2.2.2.2.val
  v.val.length ≤ i ∧ i ≤ n ∧ GraphRoom v.val.length placeBytes ∧
  match r with
  | .done (.Need q,h) => eval.reads.get m q = ok none ∨ ∃ t, eval.reads.force h m t = ok (.Need q)
  | .done (.Found _ w,_) => w = v ∧ i = n
  | .cont (_,_,_,w,j) =>
    (j.val = i+1 ∧ ∃ q, v.push q = ok w) ∨
    (j.val = i+2 ∧ ∃ h t rt o q u, eval.reads.force h m t = ok (.Got rt o) ∧
      rt.val.length ≤ 1 ∧ GraphRoom rt.val.length placeBytes ∧ v.push q = ok u ∧
      GraphRoom u.val.length placeBytes ∧ Appended u rt w)

def AtBound (n : Nat) (z : AtCursor) :=
  z.2.2.2.1.val.length ≤ z.2.2.2.2.val ∧ z.2.2.2.2.val ≤ n

def FoundBound (n : Nat) (r : eval.given.InstanceAt × eval.heap.Heap) :=
  match r.1 with
  | .Need _ => True
  | .Found _ v => v.val.length ≤ n ∧ GraphRoom v.val.length placeBytes

set_option maxHeartbeats 800000 in
theorem atWrites {ctx m segs z r} (size : (segs : alloc.vec.Vec eval.heap.Seg).val.length ≤ 2^32)
    (bound : AtBound segs.val.length z) (body : atBody ctx m segs z = ok r) :
    AtWrites m segs.val.length z r ∧
      match (generalizing := false) r with
      | .cont next => AtBound segs.val.length next
      | .done y => FoundBound segs.val.length y := by
  obtain ⟨h,a,p,v,i⟩ := z
  obtain ⟨len,le⟩ := bound
  dsimp only at len le
  have room := requestRoom (len.trans (le.trans size)) (show placeBytes ≤ 40 by decide)
  dsimp only [AtWrites]
  dsimp only [atBody,instance_at_loop0.body] at body
  split at body
  case isFalse =>
    cases Result.ok_injective body
    exact ⟨⟨len,le,room,rfl,by scalar_tac⟩,len.trans le,room⟩
  have lt : i.val < segs.val.length := by scalar_tac
  obtain ⟨seg,-,body⟩ := (bind_eq_ok ..).mp body
  cases seg with
  | Position => simp at body
  | Application =>
    obtain ⟨d,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨(⟨⟩|⟨⟨owner,e⟩⟩),-,body⟩ := (bind_eq_ok ..).mp body
    · simp at body
    obtain ⟨⟨frame,h1⟩,-,body⟩ := (bind_eq_ok ..).mp body
    simp only [Std.uncurry_apply_pair] at body
    obtain ⟨opt,get,body⟩ := (bind_eq_ok ..).mp body
    cases opt with
    | none =>
      cases Result.ok_injective body
      exact ⟨⟨len,le,room,.inl get⟩,True.intro⟩
    | some o =>
      cases o with
      | Violation => simp at body
      | Val =>
        obtain ⟨(⟨⟩|⟨a'⟩),-,body⟩ := (bind_eq_ok ..).mp body
        · simp at body
        obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
        obtain ⟨⟨path,h2⟩,-,body⟩ := (bind_eq_ok ..).mp body
        simp only [Std.uncurry_apply_pair] at body
        obtain ⟨key,-,body⟩ := (bind_eq_ok ..).mp body
        obtain ⟨⟨⟩,-,body⟩ := (bind_eq_ok ..).mp body
        obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
        cases Result.ok_injective body
        have next : j.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
        refine ⟨⟨len,le,room,.inl ⟨next,_,push⟩⟩,?_⟩
        simp only [AtBound,Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
        omega
  | Label =>
    obtain ⟨pos,add,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨⟩,test,body⟩ := (bind_eq_ok ..).mp body
    have chk := (massert_ok _).mp test
    have lt2 : i.val+1 < segs.val.length := by
      have inc : pos.val = i.val+1 := by simpa using (usize_add_eq_ok.mp add).2
      scalar_tac
    obtain ⟨seg2,-,body⟩ := (bind_eq_ok ..).mp body
    cases seg2 <;> try solve | simp at body
    obtain ⟨⟨⟩,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨d,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨(⟨⟩|⟨member⟩),-,body⟩ := (bind_eq_ok ..).mp body
    · simp at body
    obtain ⟨⟨mp,h1⟩,-,body⟩ := (bind_eq_ok ..).mp body
    simp only [Std.uncurry_apply_pair] at body
    obtain ⟨opt,get,body⟩ := (bind_eq_ok ..).mp body
    cases opt with
    | none =>
      cases Result.ok_injective body
      exact ⟨⟨len,le,room,.inl get⟩,True.intro⟩
    | some o =>
      cases o with
      | Violation => simp at body
      | Val =>
        obtain ⟨cell,-,body⟩ := (bind_eq_ok ..).mp body
        cases cell <;> try solve | simp at body
        obtain ⟨⟨⟩,-,body⟩ := (bind_eq_ok ..).mp body
        obtain ⟨ids,-,body⟩ := (bind_eq_ok ..).mp body
        obtain ⟨k,-,body⟩ := (bind_eq_ok ..).mp body
        obtain ⟨t,-,body⟩ := (bind_eq_ok ..).mp body
        obtain ⟨force,run,body⟩ := (bind_eq_ok ..).mp body
        cases force with
        | Need =>
          cases Result.ok_injective body
          exact ⟨⟨len,le,room,.inr ⟨t,run⟩⟩,True.intro⟩
        | Got rt out =>
          cases out with
          | Violation => simp at body
          | Val =>
            obtain ⟨(⟨⟩|⟨a'⟩),-,body⟩ := (bind_eq_ok ..).mp body
            · simp at body
            obtain ⟨u,push,body⟩ := (bind_eq_ok ..).mp body
            obtain ⟨w,copy,body⟩ := (bind_eq_ok ..).mp body
            obtain ⟨⟨b,h2⟩,-,body⟩ := (bind_eq_ok ..).mp body
            simp only [Std.uncurry_apply_pair] at body
            obtain ⟨⟨c,h3⟩,-,body⟩ := (bind_eq_ok ..).mp body
            simp only [Std.uncurry_apply_pair] at body
            obtain ⟨key,-,body⟩ := (bind_eq_ok ..).mp body
            obtain ⟨⟨⟩,-,body⟩ := (bind_eq_ok ..).mp body
            obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
            cases Result.ok_injective body
            have next : j.val = i.val+2 := by simpa using (usize_add_eq_ok.mp inc).2
            have short := forcedLength run
            have mid : u.val.length = v.val.length+1 := by simp [Replay.vec_push_ok_val push]
            have path := appended (by omega) copy
            refine ⟨⟨len,le,room,.inr ⟨next,h1,t,rt,_,mp,u,run,short,rawRoom (by omega) (by decide),
              push,requestRoom (by omega) (by decide),path⟩⟩,?_⟩
            have := path.2.1
            dsimp only [AtBound]
            omega

def InstancePath (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo)
    (q : Usize) (n : Nat) (r : eval.given.InstanceAt × eval.heap.Heap) :=
  ∃ segs a h1, SegmentSpace h q segs ∧ segs.val.length = n ∧
    eval.cells.make_instance h ctx.program.root 0#usize (alloc.vec.Vec.new _) = ok (a,h1) ∧
    History (atBody ctx m segs) (AtWrites m n) (h1,a,0#usize,alloc.vec.Vec.new _,0#usize) r ∧
    FoundBound n r

theorem instancePath {nodes ctx h m q k r} (wf : WfHeap nodes h) (rep : PathRep h (q : Usize).val k)
    (le : k.length ≤ 2^32) (call : instance_at ctx h m q = ok r) : InstancePath ctx h m q k.length r := by
  obtain ⟨v,read,space,rel⟩ := spec_imp_exists (segmentSpaceBound wf rep (.inr le))
  unfold instance_at at call
  rw [read,bind_ok] at call
  obtain ⟨⟨a,h1⟩,make,call⟩ := (bind_eq_ok ..).mp call
  refine ⟨v,a,h1,space,rel.length_eq,make,?_⟩
  rw [← rel.length_eq] at le ⊢
  exact historyOfCall (AtBound v.val.length) (FoundBound v.val.length)
    call (by simp [AtBound]) (fun _ valid r eq => by cases r <;> exact atWrites le valid eq)

end Lemma.Machine.GlobalBytes
