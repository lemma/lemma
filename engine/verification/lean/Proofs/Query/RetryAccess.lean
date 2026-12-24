module
public import Proofs.Query.DispatchChecked
public import Proofs.Query.RetryBuffers
public import Proofs.Bounds.Retry

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Link.QuerySearch Lemma.Ir Lemma.Ir.AbsStep Lemma.Machine
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Execution
open Lemma.Link.QueryTable Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.eval eval.query.astep Lemma.Link.PlanRoom Lemma.Link.HeapSpec
open Lemma.Link.WorldEnsure Lemma.Ir.RecordJoin eval.query.world

variable {M : Type} {host : storage.Storage M} {m : Lemma.Ir.Execution.Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event}
    {word place dense witness entry flag record row stride : Usize}
    {w : Late.World} {w₀ : Ir.World} {S : Start} {P I N W L K U bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec} {id : Usize} {π : Place}
    {pi : outcome.Place} {wd : eval.query.world.World} {heap : heap.Heap} {ps : List Place}
    {known : paths.Followed}

open Lemma.plan.occurrences.Direct.Insts

/-- Only the initial batch and continuing turns can precede another
    dispatch. A completed answer cannot incur a further search charge. -/
inductive RetryPrefix (nodes : List ir.program.Node) (c : Ctx) (w : Late.World)
    (R E : Place → ARec) (id : Usize) (π : Place) (pi : outcome.Place)
    (wd : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (known : paths.Followed) (P : Nat) :
    eval.query.world.World → eval.heap.Heap → ReadReps → Prop where
  | start {requests : Slice outcome.Place} {rr t rs ms} :
      requests.val.length ≤ P →
      try_give_reps Lemma_irEvalQueryWorldReadBuffer wd requests rr () = ok (.Ok ms,t,rs,()) →
      Run nodes c w R E id.val π wd heap ps known t heap rs none →
      RetryPrefix nodes c w R E id π pi wd heap ps known P t heap rs
  | advance {t h a u k b} :
      RetryPrefix nodes c w R E id π pi wd heap ps known P t h a →
      Run nodes c w R E id.val π wd heap ps known t h a none →
      run_astep_loop.body Lemma_irEvalQueryWorldRunBuffer id pi t h () a none =
        ok (.cont (u,k,(),b,none)) →
      Run nodes c w R E id.val π wd heap ps known u k b none →
      left ps b none < left ps a none →
      RetryPrefix nodes c w R E id π pi wd heap ps known P u k b

/-- Each continuation before a fresh dispatch has increased the number
of distinct places asked for. The initial read pays only for its own list. -/
theorem RetryPrefix.cost_priced (mode : RetryMode) {dst : eval.query.world.World} {h : eval.heap.Heap} {rr : ReadReps}
    (path : RetryPrefix nodes c w R E id π pi wd heap ps known P dst h rr)
    (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K)
    {C : Caps} {ctx : eval.context.Ctx}
    (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (A : At nodes c w R E id.val π pi wd heap ps) (hm : Late.MadeP w c.ann S π)
    (made : MadeAll w c.ann S wd ps) (hk : KnownOk nodes heap w π known)
    (met : known.met.val.length ≤ P) (hw : Held C ctx wd heap) :
    ∃ i, askedAt wd id.val + i ≤ askedAt dst id.val ∧
      askedAt dst id.val ≤ (w₀.asked c.ann S π).ncard ∧
      Fit C ctx wd heap (P + i * mode.rate w₀ c.ann S C e P N π) dst h := by
  induction path with
  | start len call valid =>
    obtain ⟨_,_,cap⟩ := run_given hs B A hm valid
    obtain ⟨_,_,_,_,mv,_⟩ := valid
    have copies := (eval_query_world_try_give_reps hw _ _).out call
    exact ⟨0,Move.askedAt mv,cap,copies.2.mono (by omega)⟩
  | advance path before call after less ih =>
    obtain ⟨i,hi,_,prior⟩ := ih
    obtain ⟨l₁,eq₁,_⟩ := run_given hs B A hm before
    obtain ⟨l₂,eq₂,cap⟩ := run_given hs B A hm after
    have step := (run_body hS hrep hδ hs B hC he A hm made hk met prior.caps before).out call
    dsimp only at step
    unfold left at less
    refine ⟨i+1,by omega,cap,?_⟩
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact prior.trans (step.mono (mode.floor hC B e π))

theorem RetryPrefix.cost {dst : eval.query.world.World} {h : eval.heap.Heap} {rr : ReadReps}
    (path : RetryPrefix nodes c w R E id π pi wd heap ps known P dst h rr)
    (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K)
    {C : Caps} {ctx : eval.context.Ctx}
    (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (A : At nodes c w R E id.val π pi wd heap ps) (hm : Late.MadeP w c.ann S π)
    (made : MadeAll w c.ann S wd ps) (hk : KnownOk nodes heap w π known)
    (met : known.met.val.length ≤ P) (hw : Held C ctx wd heap) :
    ∃ i, askedAt wd id.val + i ≤ askedAt dst id.val ∧
      askedAt dst id.val ≤ (w₀.asked c.ann S π).ncard ∧
      Fit C ctx wd heap (P + i * runLen C e P N) dst h :=
  RetryPrefix.cost_priced .uniform path hS hrep hδ hs B hC he A hm made hk met hw

/-- Appending an entire batch needs the capacity for the final count. The two
    destination vectors can have unrelated spare capacities. -/
structure RetryHost (host : storage.Storage M) (m : Lemma.Ir.Execution.Machine)
    (live : M → List Event → Prop) (word entry place flag record row stride : Usize) where
  records : RecordHost host m live word entry place flag record row
  reps : SlotsAt query.table.Rep host m live stride
  fresh : FreshHost outcome.Place host m live place
  batch : ∀ {s events}, live s events → ∀ (dst : alloc.vec.Vec outcome.Place)
    (src : Slice outcome.Place), ∃ cap, AtCapacity cap host m live place s events dst
      (dst.val.length + src.val.length - 1)

/-- The entry charges each finished source once in the place table.
    Appending a missing batch can add at most one slot per newly asked place. -/
structure RetryLayout (m : Lemma.Ir.Execution.Machine) (place flag record row stride : Usize)
    (wd : eval.query.world.World) (ps : List Place) (R : Place → ARec) (P bound : Nat) : Prop where
  arrays : RecordLayout m place flag record row bound
  bytes : bound * stride.val < 2 ^ (m.bits - 1)
  copies : ReadBudget wd ps R bound
  room : ps.length + P ≤ bound

variable {a : ListHost host m live word place dense witness}
    {b : DispatchHost host m live word place dense witness entry π}

/-- A fresh operand batch is a list of distinct places made by this
    rule. It is bounded by the made places, also on suspension. -/
theorem retry_asks (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K)
    (hm : Late.MadeP w c.ann S π) {h : eval.heap.Heap} {gv : List Place}
    {more : alloc.vec.Vec outcome.Place} {q : outcome.Place}
    (ask : AskErr nodes w c.ann gv π h (alloc.vec.Vec.new outcome.Place) more (.Need q)) :
    more.val.length + 1 ≤ P := by
  obtain ⟨σ,σs,tl,_,eq,rep,nd,each⟩ := ask
  have count := made_length hs B nd (fun ρ mem =>
    within_made hs hm (each ρ mem).2.1.1 (each ρ mem).2.1.2.2)
  simpa [eq,alloc.vec.Vec.new,rep.length_eq] using count

set_option maxHeartbeats 1000000 in
theorem checked_turn_access (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (A : At nodes c w R E id.val π pi wd heap ps)
    (hcut : ∀ e l ds ty, π.expr = .project e l ds ty → ¬ w.CutAt π.frame e)
    (hk : KnownOk nodes heap w π known)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K)
    (hm : Late.MadeP w c.ann S π) (made : MadeAll w c.ann S wd ps)
    (buffers : RetryHost host m live word entry place flag record row stride)
    (layout : RetryLayout m place flag record row stride wd ps R P bound)
    (fresh : FreshHost outcome.Place host m live b.strict.place)
    (limits : ∀ {t h qs rr gv}, RetryPrefix nodes c w R E id π pi wd heap ps known P t h rr →
      Move nodes c w id.val wd heap ps t h qs 0 →
      At nodes c w R E id.val π pi t h qs → WorldEnsure.Fit h 0 →
      ReadRepsRep nodes h rr gv R → gv.length ≤ ps.length → rr.followed = known →
      StepAt w w₀ c.ann S t.ctx rr h gv R pi π N W L K →
      DispatchLayout a b w t.ctx rr h gv R (alloc.vec.Vec.new outcome.Place) N L U)
    (prior : List Event) :
    TurnAccess (RunBuffer.Blanket host) (ScanActive m live prior) (ScanDenied m prior ())
      bound nodes c w R E id π pi wd heap ps known
      (RetryPrefix nodes c w R E id π pi wd heap ps known P) := by
  have width := buffers.records.width
  have arr := layout.arrays
  constructor
  · intro s t h qs n rr gv active reached move stable atPlace fit reps good short len followed finished
    subst n
    obtain ⟨xs,ax,here,paid⟩ := active
    have same := atPlace.known.core.nodesEq
    have sets : ∀ ρ ∈ gv, Late.MadeP w c.ann S ρ := by
      intro ρ mem
      obtain ⟨p,done,rep⟩ := finished ρ mem
      exact (made.move A.known.core move).of done rep
    have dispatch := checked_abstract_step (hS.qworld atPlace.known.table)
      (repsAt_of hS hrep hδ atPlace fit reps good len) (loc := pi) (π := π)
      (by rw [same]; exact atPlace.rep) atPlace.good
      (by rw [same,followed]; exact hk.mono move.step.heap) hs hm sets B.toRuleBounds
      b a fresh arr.start (limits reached move atPlace fit reps short followed) here paid fit
      (by simp [alloc.vec.Vec.new]) hcut
    rw [same] at dispatch
    simp only [DispatchBuffer.Blanket.dispatch]
    refine spec_bind dispatch ?_
    rintro ⟨run,h1,more,last⟩ ⟨ys,ay,result⟩
    simp only [uncurry,spec_ok]
    rcases result with ⟨alive,pass,replay,post⟩ | ⟨reason,eq,stop,_⟩
    · refine .inl ⟨ScanActive.extend ax ⟨ys,ay,alive,pass⟩,replay,post,?_⟩
      intro q err
      have count := retry_asks hs B hm (post.2.1 _ err)
      change more.val.length + 1 ≤ P at count
      have := layout.room
      have := move.step.len
      omega
    · exact .inr ⟨reason,eq,ScanDenied.extend ax ⟨ys,ay,stop⟩⟩
  · rintro s p dst ⟨xs,ax,here,paid⟩ push size
    obtain ⟨ys,ay,next,run⟩ := SlotsAt.write_bounded buffers.records.places width here paid
      (v := alloc.vec.Vec.new _) p (by simp [alloc.vec.Vec.new]; omega) arr.room arr.places
    rcases run with ⟨out,call,eq,alive,pass⟩ | ⟨reason,call,stop⟩
    · rw [push,ok.injEq] at eq
      subst out
      exact .inl ⟨next,call,ScanActive.extend ax ⟨ys,ay,alive,pass⟩⟩
    · exact .inr ⟨reason,next,_,call,ScanDenied.extend ax ⟨ys,ay,stop⟩⟩
  · rintro s v more dst ⟨xs,ax,here,paid⟩ ext size small
    obtain ⟨cap,space⟩ := buffers.batch here v more
    obtain ⟨ys,ay,next,run⟩ := checked_extend_places width here paid v more space small
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ size) arr.places)
    rcases run with ⟨out,call,alive,pass,eq⟩ | ⟨reason,call,stop⟩
    · rw [ext,ok.injEq] at eq
      subst out
      exact .inl ⟨next,call,ScanActive.extend ax ⟨ys,ay,alive,pass⟩⟩
    · exact .inr ⟨reason,next,_,call,ScanDenied.extend ax ⟨ys,ay,stop⟩⟩
  · rintro s t h qs n rr gv places rs ⟨xs,ax,here,paid⟩ move O hp reps distinct enough len few
    refine spec_mono (buffers.records.checked_give_loop buffers.reps here paid O arr
      (layout.copies.move A.known.core move) reps
      (places := places) (i := 0#usize) (miss := alloc.vec.Vec.new outcome.Place)
      (by simpa using hp) distinct few len (by simp [alloc.vec.Vec.new]; omega) layout.bytes) ?_
    rintro ⟨run,out,buf,last⟩ ⟨ys,ay,result⟩
    rcases result with ⟨alive,pass,eq⟩ | ⟨reason,eq,stop,_⟩
    · refine .inl ⟨ScanActive.extend ax ⟨ys,ay,alive,pass⟩,?_⟩
      obtain ⟨⟨direct,t1,rs1,⟨⟩⟩,call,same⟩ := (bind_eq_ok ..).mp eq
      simp only [uncurry,ok.injEq,Prod.mk.injEq] at same
      obtain ⟨rfl,rfl,rfl⟩ := same
      exact call
    · exact .inr ⟨reason,eq,ScanDenied.extend ax ⟨ys,ay,stop⟩⟩
  · rintro s parts dst ⟨xs,ax,here,paid⟩ copy size
    obtain ⟨ys,ay,next,run⟩ := checked_snapshot buffers.fresh width here paid parts
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ size) arr.places)
    rcases run with ⟨out,call,alive,pass,eq⟩ | ⟨reason,call,stop⟩
    · rw [copy,ok.injEq] at eq
      subst out
      exact .inl ⟨next,call,ScanActive.extend ax ⟨ys,ay,alive,pass⟩⟩
    · exact .inr ⟨reason,next,call,ScanDenied.extend ax ⟨ys,ay,stop⟩⟩

end Lemma.Size
