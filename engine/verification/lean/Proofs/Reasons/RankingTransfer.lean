module
public import Proofs.Reasons.TypingEnqueue
public import Proofs.Reasons.RankOperands
public import Proofs.Reasons.TypingTransfer
public import Proofs.Reasons.RankingDiscovery

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.DiscoveryWriter

open DiscoveryWrite plan.ranking_reasons plan.reports Lemma.Proofs

abbrev RankQueue := alloc.vec.Vec Walked
abbrev RankFailures := alloc.vec.Vec plan.ranking_reasons.Found
variable {M : Type} {w : DiscoveryWriter M} {xs : List DiscoveryWrite}
    {queue result : RankQueue}

def transfers (depth : Nat) (n : List (Nat × BinderRequest)) := n.map fun count => enqueue depth count.1 count.2

def Moves (w : DiscoveryWriter M) (queue result : RankQueue) (depth : Nat) (n : List (Nat × BinderRequest))
    (action : M → Result (core.result.Result Unit eval.storage.Stop × M × RankQueue)) : Prop :=
  ∃ trace, Interleaves trace (transfers depth n) ∧
  ∀ xs, queue.val.length = pendingCount xs →
    w.ObservedFor Walked plan.ranking_reasons.Found (xs ++ trace) →
    ∀ state, w.live state (w.history xs) → Passed w.machine (w.history xs) →
      let seen := w.history (xs ++ trace)
      ∃ next, (action state = ok (.Ok (),next,result) ∧ w.live next seen ∧ Passed w.machine seen) ∨
        ∃ reason buffer, action state = ok (.Err reason,next,buffer) ∧ WriteStop w.machine seen reason

theorem Moves.empty (depth : Nat) (w : DiscoveryWriter M) (queue : RankQueue) :
    w.Moves queue queue depth [] (fun s => ok (.Ok (),s,queue)) := by
  refine ⟨[],Interleaves.empty,?_⟩
  intro xs count obs state here passed
  simp only [List.append_nil]
  exact ⟨state,.inl ⟨rfl,here,passed⟩⟩

private theorem enqueue_checked {host : eval.storage.Storage M} {s ready next : M} {sc : plan.typing.Scope}
    {source : Walked} {q : RankQueue} {i : Usize} {kid : Child} {ops : RankPairs}
    (scope : ReportBuffer.Blanket.child_scope host s source.item.scope kid.binder = ok (.Ok sc,ready))
    (call : ReportBuffer.Blanket.rank_ops host ready source.item.ops.deref kid.operand = ok (.Ok ops,next)) :
    enqueue_child (ReportBuffer.Blanket host) s q source i (some kid) =
      pathSlot host next q source.path i (fun path => ⟨⟨kid.expr,kid.ann,sc,ops⟩,path,source.named⟩) := by
  simp only [enqueue_child,pathSlot,scope,call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  apply congrArg (Std.bind _)
  funext x
  rcases x with ⟨r,next⟩
  cases r with
  | Err => simp [uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  | Ok path =>
    simp [uncurry]
    let wk : Walked := ⟨⟨kid.expr,kid.ann,sc,ops⟩,path,source.named⟩
    refine Eq.trans ?_ (Std.bind_pure (ReportBuffer.Blanket.rank_position host next q wk))
    apply congrArg (Std.bind _)
    funext y
    rcases y with ⟨r,st,v⟩
    cases r <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

/-- The binder scope, operand buffer, path and queue entry form one ordered operation.
A refusal at any stage stops the walk before another child is considered. -/
theorem Moves.cons {n : List (Nat × BinderRequest)} {kid : Child} {ops : RankPairs} {mid : RankQueue}
    {source : Walked} {index : Usize} {path : alloc.vec.Vec Usize}
    {later : M → RankQueue → Result (core.result.Result Unit eval.storage.Stop × M × RankQueue)}
    (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits)
    {sc : plan.typing.Scope} {types : List Ir.Ty}
    (parent : List.Forall₂ TyRep source.item.scope.binders.val types)
    (definition : sc.definition = source.item.scope.definition)
    (binders : sc.binders.val = kid.binder.toList ++ source.item.scope.binders.val)
    (copied : plan.ranking.copy_ops (alloc.vec.Vec.new _) source.item.ops.deref kid.operand = ok ops)
    (contents : ops.val = kid.operand.toList ++ source.item.ops.val)
    (extended : source.path.push index = ok path)
    (push : queue.push ⟨⟨kid.expr,kid.ann,sc,ops⟩,path,source.named⟩ = ok mid)
    (tail : w.Moves mid result (source.path.val.length + 1) n (fun s => later s mid)) :
    w.Moves queue result (source.path.val.length + 1) ((ops.val.length,⟨types,sc.binders.val.length⟩) :: n) (fun state => do
      let (status,next,v) ← enqueue_child (ReportBuffer.Blanket w.host) state queue source index (some kid)
      match status with
      | .Err reason => ok (.Err reason,next,v)
      | .Ok () => later next v) := by
  obtain ⟨trace,layout,go⟩ := tail
  let slot := enqueue (source.path.val.length + 1) ops.val.length ⟨types,sc.binders.val.length⟩
  refine ⟨[slot] ++ trace,Interleaves.queued.append layout,?_⟩
  intro xs count obs state here passed
  have length := Replay.vec_push_ok_val push
  have size := mid.property
  rw [length,List.length_append,List.length_singleton] at size
  have split := (List.append_assoc xs [slot] trace).symm
  rw [split] at obs
  have depth := path.property
  rw [Replay.vec_push_ok_val extended,List.length_append,List.length_singleton] at depth
  have observed := obs xs (.enqueue (source.path.val.length + 1) ops.val.length ⟨types,sc.binders.val.length⟩) ⟨_,rfl⟩
  have scopeCall := (observed.1.1 (by omega)).child width here passed source.item.scope kid.binder
    sc.binders binders
  have nscope : sc.binders.val.length = kid.binder.toList.length + types.length := by
    rw [binders,List.length_append,parent.length_eq]
  have same : plan.typing.Scope.mk source.item.scope.definition sc.binders = sc := by
    rw [← definition]
  rw [same,w.binders.sizes.scope_eq parent,← nscope] at scopeCall
  obtain ⟨ready,⟨scope,⟨liveScope,passedScope⟩⟩ | ⟨reason,refused,stop⟩⟩ := scopeCall
  case inr =>
    refine ⟨ready,.inr ⟨reason,queue,?_,?_⟩⟩
    · simp [enqueue_child,refused,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rw [split,history,events_append,events_append]
      simp only [slot,events,List.append_nil,← List.append_assoc]
      exact ((((WriteStop.append stop _).append _).append _).append _)
  obtain ⟨allocated,grant | denied⟩ := checked_rank_ops (storage := w.host) (bytes := 2 * w.word.val) source.item.ops ops kid.operand
    copied contents observed.1.2 liveScope passedScope width
  case inr =>
    obtain ⟨reason,refused,stop⟩ := denied
    refine ⟨allocated,.inr ⟨reason,queue,?_,?_⟩⟩
    · simp [enqueue_child,scope,refused,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rw [split,history,events_append, events_append]
      simp only [slot,events,List.append_nil,← List.append_assoc]
      exact ((stop.append _).append _).append _
  obtain ⟨successOps,liveOps,passedOps⟩ := grant
  have step := checked_path_slot physical queue source.path index
    (fun p => ⟨⟨kid.expr,kid.ann,sc,ops⟩,p,source.named⟩) (by omega) (by omega)
    liveOps passedOps width (observed.2 queue count)
  have slotHistory := w.history_operands (xs := xs) (source.path.val.length + 1) ops.val.length ⟨types,sc.binders.val.length⟩
  simp only [BinderRequest.events] at slotHistory
  rw [count,← slotHistory] at step
  have enqueued := enqueue_checked (kid := kid) (source := source) (q := queue) (i := index) scope successOps
  simp only [enqueued]
  obtain ⟨next,⟨p,v,ext,put,success,alive,pass⟩ | ⟨reason,denied,stop⟩⟩ := step
  · rw [extended,ok.injEq] at ext
    subst p
    rw [push,ok.injEq] at put
    subst v
    have slots : mid.val.length = pendingCount (xs ++ [enqueue (source.path.val.length + 1) ops.val.length ⟨types,sc.binders.val.length⟩]) := by
      rw [length,List.length_append,List.length_singleton,count]
      rw [pending_append]
      rfl
    simpa only [split,success,bind_ok,uncurry] using go _ slots obs next alive pass
  · obtain ⟨suffix,history⟩ := w.history_prefix (xs := xs ++ [enqueue (source.path.val.length + 1) ops.val.length ⟨types,sc.binders.val.length⟩])
      (ys := xs ++ ([slot] ++ trace)) (by rw [split]; exact ⟨_,rfl⟩)
    exact ⟨next,.inr ⟨reason,queue,by simp [denied],history ▸ stop.append suffix⟩⟩

end Lemma.Link.SC.DiscoveryWriter
