module
public import Proofs.Machine.BytesComputeReads
public import Proofs.Machine.BytesClassHistory

/-! Storage along actual private calls of the two close passes. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Room
open Lemma.Link.QueryWorld Lemma.Link.QueryGraphKnown Lemma.Link.QueryClose Lemma.Link.QueryTop
open Lemma.Link.RoomUnit Lemma.Link.RoomLedger Lemma.Link.HeapSpec Lemma.Ir.Demand

namespace Lemma.Machine.GlobalBytes

def physicalCheck (limit : Nat) : PrivateCheck where
  canon := PaidCanon
  image W h i c q := MaterialSpace RenameSpace W h i c q ∧ ImageHistory W q.1
  work := ComputeWork readCosts
  reads := FundedReads
  computed := SmallRecord
  heap := PrefixBytes
  stack xs := xs.Nodup ∧ xs.length ≤ limit ∧ GraphRoom xs.length idBytes
  places n := n ≤ limit ∧ ∀ k, k ≤ n → GraphRoom k placeBytes

/-- The same cap covers every retained stack allocation, across pops and
reorders, and every asked or wanted allocation, across resets. -/
def PaidEnsure : EnsureCheck := fun W h p id V hv =>
  ∃ limit, GraphRoom limit idBytes ∧ GraphRoom limit placeBytes ∧ limit ≤ roomCap / bRecord ∧
    (∀ X, W.id p = ok (id,X) → X.classes = W.classes ∧ X.reached = W.reached ∧
      X.renamer = W.renamer ∧ (CanonStart W → CanonStart X) ∧ (CanonHistory W → CanonHistory X)) ∧
    EnsureRun (physicalCheck limit) W h p id V hv

variable {P : Program} {A : Annotations} {N : Nat}

theorem stackSpace (plan : P.queryRoom A N ≤ roomCap) {xs} (run : (ledgerCheck P A N).stack xs) :
    (physicalCheck (Pid P A N)).stack xs := by
  have bytes := recordVecFits ((RoomCount.queryRoom_terms P A N).2.2.1.trans plan)
  exact ⟨run.1,run.2,graphRoom (VecFits.mono bytes run.2 (by decide)) (by decide)⟩

theorem placesSpace (plan : P.queryRoom A N ≤ roomCap) {n} (run : (ledgerCheck P A N).places n) :
    (physicalCheck (Pid P A N)).places n := by
  have bytes := recordVecFits ((RoomCount.queryRoom_terms P A N).2.2.1.trans plan)
  exact ⟨run,fun _ le => graphRoom (VecFits.mono bytes (le.trans run) (by decide)) (by decide)⟩

theorem sharedSpace (plan : P.queryRoom A N ≤ roomCap) {h} (run : (ledgerCheck P A N).heap h) :
    PrefixBytes h := by
  obtain ⟨nodes,wf,small,cells⟩ := run
  exact prefixBytes wf small (VecFits.mono (ledgerIndexFits plan) cells le_rfl)

theorem advanceSpace (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap)
    {W h id q} (run : AdvanceRun (ledgerCheck P A N) W h id q) :
    AdvanceRun (physicalCheck (Pid P A N)) W h id q := by
  cases run with
  | hit eq => exact .hit eq
  | suspend test slot call visit => exact .suspend test slot call (paidCanon word plan (visit plan))
  | @decide V hv q test ready heap branch =>
    refine .decide (V := V) test ?_ (sharedSpace plan heap) ?_
    · rcases ready with same | ⟨u,n,eq,visit⟩
      · exact .inl same
      exact .inr ⟨u,n,eq,paidCanon word plan (visit plan)⟩
    cases branch with
    | wait c ne f p => exact .wait c ne f p
    | inverse c ne f call run =>
      have image := inverseSpace word plan run
      exact .inverse c ne f call ⟨image,materialHistory image⟩
    | compute c p call paid asked slot size bound reads work chain eq =>
      refine .compute c p call (sharedSpace plan paid) asked slot size (placesSpace plan bound) reads
        (work readCosts (readFunding word plan)) ⟨P,A,N,plan,chain⟩ ?_
      unfold ComputedAt at eq ⊢
      split <;> rename_i result <;> rw [result] at eq
      · exact eq
      obtain ⟨t,set,small,rest⟩ := eq
      exact ⟨t,set,small plan,rest⟩

theorem mapPush {src dst : PrivateCheck} (charge : ∀ xs, src.stack xs → dst.stack xs)
    {more W st k V a j} (path : PushPrefix src more W st k V a j) :
    PushPrefix dst more W st k V a j := by
  induction path with
  | start => exact .start
  | next _ slot call pad top size ih => exact .next ih slot call pad top (charge _ size)

theorem pushSpace (plan : P.queryRoom A N ≤ roomCap) {more W st k V a j}
    (path : PushPrefix (ledgerCheck P A N) more W st k V a j) :
    PushPrefix (physicalCheck (Pid P A N)) more W st k V a j :=
  mapPush (fun _ => stackSpace plan) path

theorem ensureTurnSpace (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap) (z step)
    (run : EnsureTurn (ledgerCheck P A N) z step) :
    EnsureTurn (physicalCheck (Pid P A N)) z step := by
  obtain ⟨heap,stack,branch⟩ := run
  refine ⟨sharedSpace plan heap,stackSpace plan stack,?_⟩
  cases step with
  | done t => exact branch
  | cont u =>
    obtain ⟨i,top,⟨r,V,hv⟩,sub,slot,call,advance,after⟩ := branch
    refine ⟨i,top,(r,V,hv),sub,slot,call,advanceSpace word plan advance,?_⟩
    cases r with
    | Ok => exact after
    | Err =>
      obtain ⟨more,X,a,j,copy,eq,cap,path,last⟩ := after
      exact ⟨more,X,a,j,copy,eq,placesSpace plan cap,pushSpace plan path,last⟩

theorem ensureSpace (word : Usize.max = 2^64-1) {W h p id V hv}
    (run : Recorded W h p id V hv) : PaidEnsure W h p id V hv := by
  obtain ⟨P,A,N,plan,X,st,lookup,push,eq,path⟩ := run
  have bytes := recordVecFits ((RoomCount.queryRoom_terms P A N).2.2.1.trans plan)
  refine ⟨Pid P A N,graphRoom (VecFits.mono bytes le_rfl (by decide)) (by decide),
    graphRoom (VecFits.mono bytes le_rfl (by decide)) (by decide),
    (Nat.le_div_iff_mul_le (by decide)).mpr ((RoomCount.queryRoom_terms P A N).2.2.1.trans plan),
    ?_,X,st,lookup,push,eq,
    chargeSteps path (ensureTurnSpace word plan)⟩
  intro Y call
  obtain ⟨cl,re,rn⟩ := idUnchanged call
  refine ⟨cl,re,rn,?_,ImageHistory.keep ⟨cl,re,by rw [rn]; exact .refl⟩⟩
  unfold CanonStart
  rw [cl,re,rn]
  exact fun fresh => fresh

def PaidSpan : SpanCheck := fun W h V hv => PrivateKeep W h V hv ∧ PrivatePath PaidEnsure W h V hv

theorem spanSpace (word : Usize.max = 2^64-1) {W h V hv}
    (run : PrivateKeep W h V hv) : PaidSpan W h V hv := by
  refine ⟨run,?_⟩
  have path := run.path
  clear run
  induction path with
  | extend eq => exact .extend eq
  | copy call src => exact .copy call src
  | call call tag => exact .call call (ensureSpace word tag)
  | trans _ _ left right => exact .trans left right

theorem visitTurnSpace (word : Usize.max = 2^64-1) {M W h node id result calls}
    (turn : VisitTurn M W h node id result calls) :
    VisitTurn M W h node id result calls PaidSpan := by
  obtain ⟨p,r,V,hv,N,h1,P,X,hx,slot,recordCall,keep1,given,givenWork,loop,keep2,scan,branch⟩ := turn
  refine ⟨p,r,V,hv,N,h1,P,X,hx,slot,recordCall,spanSpace word keep1,given,givenWork,loop,spanSpace word keep2,scan,?_⟩
  split <;> rename_i eq
  · rw [ite_eq_left eq] at branch
    obtain ⟨slots,table,d,u,fb,pos,seq,i,g,Y,hy,frame,defn,call,out,storage,keep⟩ := branch
    exact ⟨slots,table,d,u,fb,pos,seq,i,g,Y,hy,frame,defn,call,out,storage,spanSpace word keep⟩
  rwa [ite_eq_right eq] at branch

theorem closeSpace (word : Usize.max = 2^64-1) {W h M X hx N visits}
    (path : ClosePrefix PrivateKeep W h M X hx N visits) :
    ClosePrefix PaidSpan W h M X hx N visits := by
  induction path with
  | start => exact .start
  | next _ body sub slot resize pop call turn ih => exact .next ih body sub slot resize pop call (visitTurnSpace word turn)

theorem retrySpace (word : Usize.max = 2^64-1) {check d l W h X hx out}
    (calls : CheckedAttempts Recorded check d l W h X hx out) :
    CheckedAttempts PaidEnsure check d l W h X hx out := by
  induction calls with
  | start => exact .start
  | retry _ ctx call run ensure keep trace ih =>
    exact .retry ih ctx call run ensure keep (ensureSpace word trace)
  | finish _ ctx call run ih => exact .finish ih ctx call run

def PaidVisit (w : Lemma.Ir.World) (v : GlobalVisitInput) : Prop :=
  ∃ g Y hy, v.world.global_reads v.heap v.definition v.member = ok (g,Y,hy) ∧
    CheckedAttempts PaidEnsure (RetainedAttempt w.ctx v.definition v.member)
      v.definition v.member v.world v.heap Y hy (some g)

def PrivatePass (ctx : eval.context.Ctx) (w : Lemma.Ir.World) (entry : Place)
    (W : eval.query.world.World) (h : eval.heap.Heap) (raw : eval.outcome.Place)
    (kind : eval.query.machine.Closure) (X : eval.query.world.World) (hx : eval.heap.Heap)
    (cl : eval.query.machine.Closed) (out : List Place)
    (span : SpanCheck := PaidSpan) (check : GlobalVisitInput → Prop := PaidVisit w) : Prop :=
  ∃ V hv M slots t final visits, CloseLoopEntry W h raw kind V hv M span ∧
    closeLoopAt V hv M = ok (tup X (hx,cl)) ∧
    WorldRep ctx.program.exprs.nodes.val hv V w true slots t ∧
    VisitSequence ctx.program.exprs.nodes.val ctx w true entry slots t out final visits ∧
    CloseTrace V hv M X hx cl visits span ∧
    ∀ v ∈ visits, check v

theorem privatePass (word : Usize.max = 2^64-1) {ctx w entry W h raw kind X hx cl out}
    (run : RetainedPass ctx w entry W h raw kind X hx cl out) :
    PrivatePass ctx w entry W h raw kind X hx cl out := by
  obtain ⟨-,-,V,hv,M,slots,t,final,calls,start,loop,rep,seq,⟨last,path,empty,done⟩,-,all⟩ := run
  obtain ⟨cs,ids,pl,kt,b,W1,h1,push,new,init,key,starts,keep1,keep2,route⟩ := start
  refine ⟨V,hv,M,slots,t,final,calls,
    ⟨cs,ids,pl,kt,b,W1,h1,push,new,init,key,starts,spanSpace word keep1,spanSpace word keep2,route⟩,
    loop,rep,seq,⟨last,closeSpace word path,empty,done⟩,?_⟩
  intro v mem
  obtain ⟨-,g,Y,hy,call,-,chain⟩ := (all v mem).2.2
  exact ⟨g,Y,hy,call,retrySpace word chain⟩

end Lemma.Machine.GlobalBytes
