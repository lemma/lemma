module
public import Proofs.Reasons.TypingVisit
public import Proofs.Reasons.TypingDiscovery

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.DiscoveryWriter

open HeapSpec DiscoveryWrite plan.typing_reasons plan.reports Classical

variable {M : Type} {w : DiscoveryWriter M} {types : List Ir.Ty} {source : Pending}
    {rp : ir.program.Program} {d i j root : Usize}
    {members : eval.table.KeyTable} {q expanded doneQ : PendingQueue} {found final : FailedPaths}
    {items : List Pending} {b : Bool} {xs : List DiscoveryWrite}

abbrev DiscoveryResult (M : Type) := Result (core.result.Result FailedPaths eval.storage.Stop × M)

abbrev Reached (w : DiscoveryWriter M) := w.ReachedFor Pending (alloc.vec.Vec Usize × Bool)

abbrev beginWalk (w : DiscoveryWriter M) (members : eval.table.KeyTable)
    (rp : ir.program.Program) (d root : Usize) (state : M) :=
  no_type_paths (ReportBuffer.Blanket w.host) state members rp d root

abbrev resumeWalk (w : DiscoveryWriter M) (members : eval.table.KeyTable)
    (rp : ir.program.Program)
    (found : FailedPaths) (q : PendingQueue) (i : Usize) (state : M) :=
  no_type_paths_loop (ReportBuffer.Blanket w.host) state members rp found q i

private theorem unfold_walk (s : M) :
    w.resumeWalk members rp found q i s = (do
      let action ← no_type_paths_loop.body (ReportBuffer.Blanket w.host) members rp s found q i
      match action with
      | .cont t => w.resumeWalk members rp t.2.1 t.2.2.1 t.2.2.2 t.1
      | .done result => ok result) := by
  unfold resumeWalk no_type_paths_loop
  rw [loop.eq_def]
  congr 1
  funext a
  cases a <;> rfl

theorem start (width : w.machine.bits = Usize.numBits)
    (contents : q.val = [{expr := root,scope := ⟨d,alloc.vec.Vec.new _⟩,path := alloc.vec.Vec.new _,alive := true}]) :
    w.Reached [.enqueue 0] (w.beginWalk members rp d root)
      (w.resumeWalk members rp (alloc.vec.Vec.new _) q 0#usize) := by
  intro obs state here passed
  obtain ⟨mid,⟨v,push,success,alive,pass⟩ | ⟨reason,denied,stop⟩⟩ :=
    w.root {expr := root,scope := ⟨d,alloc.vec.Vec.new _⟩,path := alloc.vec.Vec.new _,alive := true}
      obs state here passed width
  · have eq : v = q := by
      apply alloc.vec.Vec.ext
      rw [contents,Replay.vec_push_ok_val push]
      rfl
    subst v
    exact ⟨mid,.inl ⟨by simp only [beginWalk,no_type_paths,bind_ok,success,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch],alive,pass⟩⟩
  · refine ⟨mid,.inr ⟨reason,?_,stop⟩⟩
    simp [beginWalk,no_type_paths,bind_ok,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

variable {run : M → DiscoveryResult M}

theorem Reached.advance (old : w.Reached xs run (w.resumeWalk members rp found q i))
    (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) (more : i < q.len) (inc : i + 1#usize = ok j)
    (ready : ExpansionReady members rp source)
    {node : ir.program.Node} {used : Bool}
    (nodeAt : rp.exprs.nodes.val[source.expr.val]? = some node)
    (checked : Checks (fun inst state => name_used inst state members rp source.scope node) used)
    (hit : q.val[i.val]? = some source)
    (rep : List.Forall₂ TyRep source.scope.binders.val types)
    (room : source.scope.binders.val.length < Usize.max)
    (expansion : expand directReports () members rp q i = ok (.Ok b,(),expanded))
    (pushed : expanded.val = q.val ++ items)
    (direct : visit_pending directReports members rp q i ((),found) =
      ok (.Ok (),doneQ,(),final))
    (count : q.val.length = pendingCount xs)
    (length : found.val.length = failureCount xs) :
    ∃ steps, Interleaves steps (visitWrites types items b) ∧
      w.Reached (xs ++ steps) run (w.resumeWalk members rp final doneQ j) := by
  obtain ⟨steps,related,perform⟩ :=
    visit physical width ready nodeAt checked hit rep room expansion pushed direct count length
  refine ⟨_,related,?_⟩
  intro obs state here passed
  obtain ⟨s,⟨step,alive,pass⟩ | ⟨reason,denied,stop⟩⟩ :=
    old (obs.prefix ⟨_,rfl⟩) state here passed
  · rw [step,unfold_walk]
    obtain ⟨next,⟨success,live,granted⟩ | ⟨reason,buffer,paths,failed,stop⟩⟩ :=
      perform obs s alive pass
    · refine ⟨next,.inl ⟨?_,live,granted⟩⟩
      simp only [no_type_paths_loop.body,more,ite_true,success,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,inc]
    · refine ⟨next,.inr ⟨reason,?_,stop⟩⟩
      simp [no_type_paths_loop.body,more,failed,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  · obtain ⟨suffix,history⟩ := w.history_prefix (xs := xs) (ys := xs ++ steps) ⟨_,rfl⟩
    exact ⟨s,.inr ⟨reason,denied,history ▸ stop.append suffix⟩⟩

theorem Reached.finish (old : w.Reached xs run (w.resumeWalk members rp found q i))
    (endOfQueue : ¬ i < q.len) :
    w.Reached xs run (fun s => ok (.Ok found,s)) := by
  have done : w.resumeWalk members rp found q i = fun s => ok (.Ok found,s) := by
    funext s
    rw [unfold_walk]
    simp [no_type_paths_loop.body,endOfQueue]
  rwa [done] at old

theorem writes_of_rep {dl : Nat} {children : List (TItem × List Nat)}
    (rep : List.Forall₂ (PendRep rp dl) items children) :
    writes types items = children.map (fun x => enqueue x.2.length 0 ⟨types,x.1.Γ.binders.length⟩) := by
  induction rep with
  | nil => rfl
  | @cons item x tail rest first _ ih =>
    have len : item.path.val.length = x.2.length := List.Forall₂.length_eq first.2.2.2.1
    have length := first.2.1.2.length_eq
    unfold writes at *
    rw [List.map_cons,List.map_cons,ih,len,length]

theorem writes_step {P : Program} {dl : Nat} {L : List (TItem × List Nat)}
    {n : Nat} {x : TItem × List Nat}
    (hit : L[n]? = some x) (rep : List.Forall₂ (PendRep rp dl) items (TItem.kidItems P x))
    (flag : b = true ↔ TItem.kidItems P x ≠ []) :
    enqueue 0 :: typingWrites P ((L ++ TItem.kidItems P x).take (n+1)) =
      (enqueue 0 :: typingWrites P (L.take n)) ++ visitWrites x.1.Γ.binders items b := by
  have inside := (List.getElem?_eq_some_iff.mp hit).1
  rw [List.take_append_of_le_length (by omega),List.take_add_one,hit,visitWrites,writes_of_rep rep]
  cases b with
  | true =>
    have nonempty : x.1.kids P ≠ [] := fun h => flag.mp rfl ((kidItems_eq_nil_iff P x).mpr h)
    simp [typingWrites,nonempty]
  | false =>
    have empty : TItem.kidItems P x = [] := by by_contra h; cases flag.mpr h
    simp [typingWrites,(kidItems_eq_nil_iff P x).mp empty,empty]

def Delivered (members : eval.table.KeyTable) (rp : ir.program.Program) (d root : Usize)
    (found : FailedPaths) : Prop :=
  ∀ {M : Type} (w : DiscoveryWriter M), FreshHost Usize w.host w.machine w.live w.word →
    w.machine.bits = Usize.numBits →
    ∃ steps, (∀ s : DiscoveryStorage, s.word ≤ 8 → s.entry ≤ 128 → s.failure ≤ 128 →
    Addressable 64 (events s 0 0 steps)) ∧
    w.Reached steps (w.beginWalk members rp d root) (fun s => ok (.Ok found,s))

end Lemma.Link.SC.DiscoveryWriter
