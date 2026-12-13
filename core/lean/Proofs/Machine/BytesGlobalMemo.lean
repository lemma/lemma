module
public import Proofs.Machine.BytesGlobalReads

/-! The global memo is allocated once, before Pending. Each stored set
comes from a copy on an actual write. A hit makes a new copy while
preserving both the old memo index and every private index. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Room
open Lemma.Link.QueryWorld Lemma.Link.QueryGraphKnown Lemma.Link.QueryClose Lemma.Link.QueryTop
open Lemma.Link.RoomUnit Lemma.eval.query.world Lemma.eval.query.table Lemma.eval.query.graph
open Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

variable {nodes : List ir.program.Node} {w : Lemma.Ir.World} {L : Limits}
  {base : eval.heap.Heap} {ps : List Place} {ref W : eval.query.world.World}
  {h : eval.heap.Heap} {d l : Usize} {r : AttemptResult}

open Lemma.Link.HeapSpec

def Stored (g : Globals) : Prop :=
  ∃ src : Globals, src.copy = ok g ∧ CopySpace src g ∧ Retained src.places

def MemoHistory (W : eval.query.world.World) : Prop :=
  MemoSpace W ∧ (∃ first, KeyTable.new = ok first ∧ IndexHistory first W.globals) ∧
    ∀ g ∈ W.global_sets.val, Stored g

theorem MemoHistory.keep {X} (history : MemoHistory W) (same : MemoKeep W X) :
    MemoHistory X := by
  unfold MemoHistory MemoSpace
  rw [same.1,same.2]
  exact history

def CanonStart (W : eval.query.world.World) : Prop :=
  ∃ first, KeyTable.new = ok first ∧ IndexHistory first first ∧
    W.classes = first ∧ W.reached = first ∧ W.renamer.memo = first

theorem memoNewWithCanon (word : Usize.max = 2^64-1) {ctx kind rows depth}
    (call : eval.query.world.World.new ctx kind rows depth = ok W) : MemoHistory W ∧ CanonStart W := by
  unfold eval.query.world.World.new at call
  obtain ⟨b,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨request,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨places,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨first,new,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨renamer,init,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨depths,-,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  obtain ⟨initial,eq,empty,wf⟩ := keyTable_new_ok
  cases Result.ok_injective (eq.symm.trans new)
  have path := indexHistory word eq .refl (by rw [empty]; simp)
  unfold eval.query.canon.Renamer.new at init
  rw [eq,bind_ok] at init
  cases Result.ok_injective init
  refine ⟨?_,first,eq,path,rfl,rfl,rfl⟩
  exact ⟨⟨wf,by change first.entries.val.length < nameLimit; rw [empty]; decide,
    path.2.1.room,wideRoomOf (by simp) (by decide)⟩,⟨first,eq,path⟩,by simp⟩

theorem memoNew (word : Usize.max = 2^64-1) {ctx kind rows depth}
    (call : eval.query.world.World.new ctx kind rows depth = ok W) : MemoHistory W :=
  (memoNewWithCanon word call).1

theorem MemoHistory.write (word : Usize.max = 2^64-1) {g : Globals}
    (history : MemoHistory W) (after : MemoSpace r.2.1)
    (source : Built g.places) (write : WriteSpace W d l g r) : MemoHistory r.2.1 := by
  obtain ⟨-,⟨first,new,path⟩,prior⟩ := history
  obtain ⟨added,copy,insert,clone,space,push,-⟩ := write
  have cap : r.2.1.globals.entries.val.length ≤ graphLimit := after.2.1.le.trans (by decide)
  refine ⟨after,⟨first,new,indexHistory word new (.step path.1 insert) cap⟩,?_⟩
  intro stored mem
  rw [Replay.vec_push_ok_val push] at mem
  rcases List.mem_append.mp mem with old | last
  · exact prior stored old
  cases List.mem_singleton.mp last
  obtain ⟨t,start,inserts⟩ := source
  exact ⟨g,clone,space,space.1.ids,t,start,indexHistory word start inserts space.1.index⟩

theorem attemptMemo (word : Usize.max = 2^64-1) {c}
    (history : MemoHistory W) (attempt : AttemptStorage c d l W h r) : MemoHistory r.2.1 := by
  obtain ⟨-,-,after,hit | miss⟩ := attempt
  · obtain ⟨k,src,dst,-,-,-,-,rfl⟩ := hit
    exact history
  obtain ⟨-,units,edges,leads,initial,-,fresh,empty | walk⟩ := miss
  · exact history.write word after (builtNew fresh) empty.2
  obtain ⟨-,root,h1,first,start,out,result,-,new,-,-,-,done⟩ := walk
  cases eq : result.1 with
  | Err q =>
    rw [eq] at done
    rw [done.1]
    exact history.keep done.2
  | Ok u =>
    rw [eq] at done
    obtain ⟨g,-,⟨mid,flags,wanted,-,-,-,-,-,-,-,-,path,-⟩,write⟩ := done
    exact history.write word after ⟨first,new,path.1⟩ write

def RetainedAttempt (c : Ctx) (d l : Usize) (W : eval.query.world.World) (h : eval.heap.Heap)
    (r : AttemptResult) : Prop :=
  AttemptStorage c d l W h r ∧ MemoHistory W ∧ MemoHistory r.2.1

theorem attemptsMemo (word : Usize.max = 2^64-1) {c X hx out}
    (history : MemoHistory W)
    (calls : CheckedAttempts Recorded (AttemptStorage c d l) d l W h X hx out) :
    MemoHistory X ∧ CheckedAttempts Recorded (RetainedAttempt c d l) d l W h X hx out := by
  induction calls with
  | start => exact ⟨history,.start⟩
  | retry _ ctx call run ensure keep trace ih =>
    have suspended := attemptMemo word ih.1 run
    exact ⟨suspended.keep keep,.retry ih.2 ctx call ⟨run,ih.1,suspended⟩ ensure keep trace⟩
  | finish _ ctx call run ih =>
    have final := attemptMemo word ih.1 run
    exact ⟨final,.finish ih.2 ctx call ⟨run,ih.1,final⟩⟩

/-- On a hit, the source is the particular stored allocation at k.
Both tables have actual slot histories, including unchanged capacity. -/
theorem retainedHit {c k} (run : RetainedAttempt c d l W h r)
    (hit : W.globals.get (d,l,0#usize) = ok (some k)) :
    ∃ src dst, W.global_sets.val[k.val]? = some src ∧ Stored src ∧
      Retained src.places ∧ GlobalCopy h src dst ∧ Retained dst.places ∧ r = (.Ok dst,W,h) := by
  rcases run.1.2.2.2 with ⟨j,src,dst,get,slot,copy,space,eq⟩ | ⟨miss,-⟩
  · cases Option.some.inj (Result.ok_injective (get.symm.trans hit))
    have stored := run.2.1.2.2 src (List.mem_of_getElem? slot)
    obtain ⟨fromSet,source,saved,built⟩ := stored
    exact ⟨src,dst,slot,⟨fromSet,source,saved,built⟩,⟨saved.2.1.ids,saved.2.2⟩,copy,⟨space.2.1.ids,space.2.2⟩,eq⟩
  · cases Result.ok_injective (miss.symm.trans hit)

def RetainedVisit (w : Lemma.Ir.World) (v : GlobalVisitInput) : Prop :=
  MemoHistory v.world ∧ ∃ g X hx,
    v.world.global_reads v.heap v.definition v.member = ok (g,X,hx) ∧
    MemoHistory X ∧ CheckedAttempts Recorded (RetainedAttempt w.ctx v.definition v.member)
      v.definition v.member v.world v.heap X hx (some g)

theorem turnMemo (word : Usize.max = 2^64-1) {M node id result calls}
    (prior : MemoHistory W) (turn : VisitTurn M W h node id result calls)
    (charged : ∀ v ∈ calls, VisitStorage w v) :
    MemoHistory result.2.1 ∧ ∀ v ∈ calls, RetainedVisit w v := by
  obtain ⟨p,r,V,hv,N,h1,P,X,hx,-,-,keep1,-,-,-,keep2,-,branch⟩ := turn
  have input := (prior.keep keep1.memo).keep keep2.memo
  split at branch
  · obtain ⟨slots,table,d,u,fb,-,rfl,i,g,Y,hy,-,-,call,-,-,keep⟩ := branch
    obtain ⟨out,Z,hz,other,-,chain⟩ := charged _ (List.mem_singleton_self _)
    cases Result.ok_injective (other.symm.trans call)
    obtain ⟨after,checked⟩ := attemptsMemo word input chain
    refine ⟨after.keep keep.memo,?_⟩
    intro v mem
    cases List.mem_singleton.mp mem
    exact ⟨input,_,_,_,call,after,checked⟩
  · obtain ⟨rfl,rfl⟩ := branch
    exact ⟨input,by simp⟩

theorem prefixMemo (word : Usize.max = 2^64-1) {M X hx N visits}
    (prior : MemoHistory W) (path : ClosePrefix PrivateKeep W h M X hx N visits)
    (charged : ∀ v ∈ visits, VisitStorage w v) :
    MemoHistory X ∧ ∀ v ∈ visits, RetainedVisit w v := by
  induction path with
  | start => exact ⟨prior,by simp⟩
  | next _ _ _ _ _ _ _ turn ih =>
    have before := ih fun v hv => charged v (List.mem_append_left _ hv)
    have step := turnMemo (w := w) word before.1 turn fun v hv =>
      charged v (List.mem_append_right _ hv)
    exact ⟨step.1,fun v hv => (List.mem_append.mp hv).elim (before.2 v) (step.2 v)⟩

/-- The same launch, execution trace and paid sequence, with the retained
memo at the pass boundaries and at every attempt in that sequence. -/
def RetainedPass (ctx : eval.context.Ctx) (w : Lemma.Ir.World) (entry : Place)
    (W : eval.query.world.World) (h : eval.heap.Heap) (raw : eval.outcome.Place)
    (kind : eval.query.machine.Closure) (X : eval.query.world.World) (hx : eval.heap.Heap)
    (cl : eval.query.machine.Closed) (out : List Place) : Prop :=
  MemoHistory W ∧ MemoHistory X ∧
  PassEvidence (fun v => VisitStorage w v ∧ RetainedVisit w v) ctx w entry W h raw kind X hx cl out

theorem RetainedPass.storage {ctx entry raw kind X hx cl out}
    (run : RetainedPass ctx w entry W h raw kind X hx cl out) :
    PassStorage ctx w entry W h raw kind X hx cl out := by
  obtain ⟨-,-,V,hv,M,slots,t,final,calls,start,loop,rep,seq,trace,paid,all⟩ := run
  exact ⟨V,hv,M,slots,t,final,calls,start,loop,rep,seq,trace,paid,fun v hv =>
    ⟨(all v hv).1,(all v hv).2.1⟩⟩

theorem retainedPass (word : Usize.max = 2^64-1) {ctx entry raw kind X hx cl out}
    (prior : MemoHistory W) (run : PassStorage ctx w entry W h raw kind X hx cl out) :
    RetainedPass ctx w entry W h raw kind X hx cl out := by
  obtain ⟨V,hv,M,slots,t,final,calls,start,loop,rep,seq,trace,paid,all⟩ := run
  have initial : MemoHistory V := by
    obtain ⟨cs,ids,pl,kt,b,W1,h1,-,-,-,-,-,keep1,keep2,-⟩ := start
    exact (prior.keep keep1.memo).keep keep2.memo
  have path := prefixMemo (w := w) word initial trace.choose_spec.1 (fun v hv => (all v hv).2)
  exact ⟨prior,path.1,V,hv,M,slots,t,final,calls,start,loop,rep,seq,trace,paid,
    fun v hv => ⟨(all v hv).1,(all v hv).2,path.2 v hv⟩⟩

end Lemma.Machine.GlobalBytes
