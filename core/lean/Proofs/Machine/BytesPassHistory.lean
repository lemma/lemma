module
public import Proofs.Machine.BytesCloseLoop
public import Proofs.Machine.BytesEnsureHistory

/-! A single creation history across launches, ordinary visits, suspended
global attempts and the two successive calls of close. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link.QueryWorld Lemma.Link.QueryClose Lemma.Link.QueryTop

namespace Lemma.Machine.GlobalBytes

variable {W V X : eval.query.world.World} {h hv hx : eval.heap.Heap}

structure CreatedSpan (W : eval.query.world.World) (h : eval.heap.Heap)
    (V : eval.query.world.World) (hv : eval.heap.Heap) : Prop where
  start : CanonHistory W
  finish : CanonHistory V
  steps : IndexSteps (indices W) (indices V)
  keep : PrivateKeep W h V hv
  path : PrivatePath CreatedEnsure W h V hv

theorem spanHistory (word : Usize.max = 2^64-1) (prior : CanonHistory W)
    (paid : PaidSpan W h V hv) : CreatedSpan W h V hv := by
  obtain ⟨keep,path⟩ := paid
  suffices IndexSteps (indices W) (indices V) ∧ PrivatePath CreatedEnsure W h V hv from
    ⟨prior,this.1.keep prior,this.1,keep,this.2⟩
  clear keep
  induction path with
  | extend eq => exact ⟨.refl,.extend eq⟩
  | copy call src =>
    exact ⟨⟨⟨.refl,.refl⟩,.refl,.copy call src trivial⟩,.copy call src⟩
  | call call tag =>
    have run := ensureHistory word prior tag
    exact ⟨run.2.2.2.1,.call call run⟩
  | trans _ _ left right =>
    obtain ⟨a,p⟩ := left prior
    obtain ⟨b,q⟩ := right (a.keep prior)
    exact ⟨a.trans b,.trans p q⟩

def CreatedAttempt (c : Lemma.Ir.Ctx) (d l : Usize) (W : eval.query.world.World)
    (h : eval.heap.Heap) (r : AttemptResult) : Prop :=
  RetainedAttempt c d l W h r ∧ CanonHistory W ∧ CanonHistory r.2.1 ∧
    IndexSteps (indices W) (indices r.2.1)

theorem retryHistory (word : Usize.max = 2^64-1) {c d l out}
    (prior : CanonHistory W)
    (calls : CheckedAttempts PaidEnsure (RetainedAttempt c d l) d l W h X hx out) :
    IndexSteps (indices W) (indices X) ∧
      CheckedAttempts CreatedEnsure (CreatedAttempt c d l) d l W h X hx out := by
  induction calls with
  | start => exact ⟨.refl,.start⟩
  | retry _ ctx call run ensure keep trace ih =>
    have before := ih.1.keep prior
    have attempt := globalSteps word run.1.1
    have suspended := attempt.keep before
    have resumed := ensureHistory word suspended trace
    exact ⟨(ih.1.trans attempt).trans resumed.2.2.2.1,
      .retry ih.2 ctx call ⟨run,before,suspended,attempt⟩ ensure keep resumed⟩
  | finish _ ctx call run ih =>
    have before := ih.1.keep prior
    have attempt := globalSteps word run.1.1
    exact ⟨ih.1.trans attempt,.finish ih.2 ctx call ⟨run,before,attempt.keep before,attempt⟩⟩

variable {w : Lemma.Ir.World}

def CreatedVisit (w : Lemma.Ir.World) (v : GlobalVisitInput) : Prop :=
  ∃ g Y hy, v.world.global_reads v.heap v.definition v.member = ok (g,Y,hy) ∧
    CheckedAttempts CreatedEnsure (CreatedAttempt w.ctx v.definition v.member)
      v.definition v.member v.world v.heap Y hy (some g)

theorem turnHistory (word : Usize.max = 2^64-1) {M node id result calls}
    (prior : CanonHistory W) (turn : VisitTurn M W h node id result calls PaidSpan)
    (paid : ∀ v ∈ calls, PaidVisit w v) :
    IndexSteps (indices W) (indices result.2.1) ∧
    VisitTurn M W h node id result calls CreatedSpan ∧ ∀ v ∈ calls, CreatedVisit w v := by
  obtain ⟨p,r,V,hv,N,h1,P,X,hx,slot,recordCall,first,given,givenWork,loop,second,scan,branch⟩ := turn
  have a := spanHistory word prior first
  have b := spanHistory word a.finish second
  have pre := a.steps.trans b.steps
  split at branch
  · rename_i yes
    obtain ⟨slots,table,d,u,fb,pos,rfl,i,g,Y,hy,frame,defn,call,out,storage,keep⟩ := branch
    obtain ⟨_,_,_,other,chain⟩ := paid _ (List.mem_singleton_self _)
    cases Result.ok_injective (other.symm.trans call)
    obtain ⟨changes,checked⟩ := retryHistory word b.finish chain
    have tail := spanHistory word (changes.keep b.finish) keep
    refine ⟨(pre.trans changes).trans tail.steps,
      ⟨p,r,V,hv,N,h1,P,X,hx,slot,recordCall,a,given,givenWork,loop,b,scan,?_⟩,?_⟩
    · rw [ite_eq_left yes]
      exact ⟨slots,table,d,u,fb,pos,rfl,i,g,Y,hy,frame,defn,call,out,storage,tail⟩
    intro v mem
    cases List.mem_singleton.mp mem
    exact ⟨_,_,_,call,checked⟩
  · rename_i no
    obtain ⟨rfl,rfl⟩ := branch
    refine ⟨pre,⟨p,r,V,hv,N,h1,P,X,hx,slot,recordCall,a,given,givenWork,loop,b,scan,?_⟩,by simp⟩
    rw [ite_eq_right no]
    exact ⟨rfl,rfl⟩

theorem prefixHistory (word : Usize.max = 2^64-1) {M N visits}
    (prior : CanonHistory W) (path : ClosePrefix PaidSpan W h M X hx N visits)
    (paid : ∀ v ∈ visits, PaidVisit w v) :
    IndexSteps (indices W) (indices X) ∧ ClosePrefix CreatedSpan W h M X hx N visits ∧
    ∀ v ∈ visits, CreatedVisit w v := by
  induction path with
  | start => exact ⟨.refl,.start,by simp⟩
  | next _ body sub slot resize pop call turn ih =>
    obtain ⟨before,pre,old⟩ := ih fun v hv => paid v (List.mem_append_left _ hv)
    obtain ⟨steps,visit,new⟩ := turnHistory (w := w) word (before.keep prior) turn fun v hv =>
      paid v (List.mem_append_right _ hv)
    exact ⟨before.trans steps,.next pre body sub slot resize pop call visit,
      fun v hv => (List.mem_append.mp hv).elim (old v) (new v)⟩

/-- The resize and visit history starts at the result of the entry route.
The empty machine and that first state split the very same write sequence
as the later visits. Each global input retains all of its retry attempts. -/
def MachinePass (w : Lemma.Ir.World) (W : eval.query.world.World) (h : eval.heap.Heap)
    (raw : eval.outcome.Place) (kind : eval.query.machine.Closure)
    (X : eval.query.world.World) (hx : eval.heap.Heap) (cl : eval.query.machine.Closed) : Prop :=
  ∃ V hv M visits last first,
    CloseLoopEntry W h raw kind V hv M CreatedSpan ∧
    closeLoopAt V hv M = ok (tup X (hx,cl)) ∧
    ClosePrefix CreatedSpan V hv M X hx last visits ∧
    last.work.val = [] ∧ last.out = cl ∧
    (∀ v ∈ visits, CreatedVisit w v) ∧
    Writes (emptyMachine kind first) M ∧ Writes M last ∧
    LoopStorage first (emptyMachine kind first) last

structure CreatedPass (ctx : eval.context.Ctx) (w : Lemma.Ir.World) (entry : Lemma.Ir.Place)
    (W : eval.query.world.World) (h : eval.heap.Heap) (raw : eval.outcome.Place)
    (kind : eval.query.machine.Closure) (X : eval.query.world.World) (hx : eval.heap.Heap)
    (cl : eval.query.machine.Closed) (out : List Lemma.Ir.Place) : Prop where
  start : CanonHistory W
  finish : CanonHistory X
  steps : IndexSteps (indices W) (indices X)
  initialSlots : SlotHistory W.table.records.val
  finalSlots : SlotHistory X.table.records.val
  prefixes : RecordPrefixes W.table.records.val X.table.records.val
  stored : StoredPath W.table.records.val X.table.records.val
  machine : MachinePass w W h raw kind X hx cl
  trace : PrivatePass ctx w entry W h raw kind X hx cl out CreatedSpan (CreatedVisit w)

theorem passHistory (word : Usize.max = 2^64-1) {ctx entry raw kind cl out}
    (prior : CanonHistory W) (slotsAtStart : SlotHistory W.table.records.val)
    (capacity : Lemma.Link.VecFits X.table.records.val.length Lemma.Ir.Room.bRecord)
    (limits : CloseLimits cl) (run : PrivatePass ctx w entry W h raw kind X hx cl out) :
    CreatedPass ctx w entry W h raw kind X hx cl out := by
  obtain ⟨V,hv,M,slots,t,final,calls,start,loop,rep,seq,⟨last,path,empty,done⟩,paid⟩ := run
  obtain ⟨cs,ids,pl,kt,b,W1,h1,push,new,init,key,starts,keep1,keep2,route⟩ := start
  have a := spanHistory word prior keep1
  have b1 := spanHistory word a.finish keep2
  obtain ⟨steps,trace,visits⟩ := prefixHistory word b1.finish path paid
  have path := (a.steps.trans b1.steps).trans steps
  obtain ⟨lastSlots,stored⟩ := recordHistory word path.records slotsAtStart
  have launch : CloseLoopEntry W h raw kind V hv M CreatedSpan :=
    ⟨cs,ids,pl,kt,b,W1,h1,push,new,init,key,starts,a,b1,route⟩
  obtain ⟨first,fresh,enter⟩ := launchWrites launch
  have rest := prefixWrites trace
  obtain ⟨vals,ps,ac,mach⟩ := done.2.1
  have space := loopStorage word fresh (m := emptyMachine kind first) rfl rfl rfl rfl
    (by simp [MemberStarts]) (enter.trans rest) mach (done.1.symm ▸ limits)
  exact ⟨prior,steps.keep b1.finish,path,slotsAtStart,lastSlots,
    recordPrefixes word slotsAtStart capacity,stored,
    ⟨V,hv,M,calls,last,first,launch,loop,trace,empty,done.1,visits,enter,rest,space⟩,
    V,hv,M,slots,t,final,calls,launch,
    loop,rep,seq,⟨last,trace,empty,done⟩,visits⟩

end Lemma.Machine.GlobalBytes
