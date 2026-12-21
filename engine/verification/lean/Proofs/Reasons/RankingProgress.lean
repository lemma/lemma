module
public import Proofs.Reasons.RankingVisit

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.DiscoveryWriter

open DiscoveryWrite plan.ranking_reasons plan.reports

variable {M : Type} {w : DiscoveryWriter M}
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {i j : Usize}
    {members roots : eval.table.KeyTable} {q result : RankQueue} {found final : RankFailures}
    {root : Walked} {xs steps : List DiscoveryWrite}

abbrev ReachedRank (w : DiscoveryWriter M) := w.ReachedFor Walked RankFailure

abbrev beginRank (w : DiscoveryWriter M) (members roots : eval.table.KeyTable)
    (rp : ir.program.Program) (ra : ir.annotations.Annotations) (root : Walked) (s : M) :=
  discover_rank (ReportBuffer.Blanket w.host) s members roots rp ra root

abbrev resumeRank (w : DiscoveryWriter M) (members roots : eval.table.KeyTable)
    (rp : ir.program.Program) (ra : ir.annotations.Annotations) (found : RankFailures)
    (q : RankQueue) (i : Usize) (s : M) :=
  discover_rank_loop (ReportBuffer.Blanket w.host) s members roots rp ra found q i

private theorem unfold_rank (s : M) :
    w.resumeRank members roots rp ra found q i s = (do
      let action ← discover_rank_loop.body (ReportBuffer.Blanket w.host) members roots rp ra s found q i
      match action with
      | .cont t => w.resumeRank members roots rp ra t.2.1 t.2.2.1 t.2.2.2 t.1
      | .done result => ok result) := by
  unfold resumeRank discover_rank_loop
  rw [loop.eq_def]
  congr 1
  funext a
  cases a <;> rfl

theorem start_rank (width : w.machine.bits = Usize.numBits) (contents : q.val = [root]) :
    w.ReachedRank [.enqueue 0] (w.beginRank members roots rp ra root)
      (w.resumeRank members roots rp ra (alloc.vec.Vec.new _) q 0#usize) := by
  intro obs state here passed
  obtain ⟨mid,⟨v,push,success,alive,pass⟩ | ⟨reason,denied,stop⟩⟩ :=
    transfer (xs := []) (alloc.vec.Vec.new Walked) root
      (by simp [alloc.vec.Vec.new]; scalar_tac) rfl obs state
      (by simpa [history,events] using here) (by simpa [history,events] using passed) width
  · have eq : v = q := by
      apply alloc.vec.Vec.ext
      rw [contents,Replay.vec_push_ok_val push]
      rfl
    subst v
    change ReportBuffer.Blanket.rank_position w.host state (alloc.vec.Vec.new _) root =
      ok (.Ok (),mid,q) at success
    exact ⟨mid,.inl ⟨by simp only [beginRank,discover_rank,success,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch],alive,pass⟩⟩
  · change ReportBuffer.Blanket.rank_position w.host state (alloc.vec.Vec.new _) root =
      ok (.Err reason,mid,alloc.vec.Vec.new _) at denied
    refine ⟨mid,.inr ⟨reason,?_,stop⟩⟩
    simp [beginRank,discover_rank,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

variable {run : M → Result (core.result.Result RankFailures eval.storage.Stop × M)}

theorem advance_rank (old : w.ReachedRank xs run (w.resumeRank members roots rp ra found q i))
    (more : i < q.len) (inc : i + 1#usize = ok j)
    (count : q.val.length = pendingCount xs)
    (length : found.val.length = failureCount xs)
    (visit : w.RankVisitOk q result found final steps (fun s =>
      visit_rank (ReportBuffer.Blanket w.host) members roots rp ra q i (s,found))) :
    w.ReachedRank (xs ++ steps) run (w.resumeRank members roots rp ra final result j) := by
  intro obs state here passed
  obtain ⟨s,⟨step,alive,pass⟩ | ⟨reason,denied,stop⟩⟩ :=
    old (obs.prefix ⟨_,rfl⟩) state here passed
  · rw [step,unfold_rank]
    obtain ⟨next,⟨success,live,granted⟩ | ⟨reason,buffer,paths,failed,stop⟩⟩ :=
      visit xs count length obs s alive pass
    · refine ⟨next,.inl ⟨?_,live,granted⟩⟩
      simp only [discover_rank_loop.body,more,ite_true,success,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,inc]
    · refine ⟨next,.inr ⟨reason,?_,stop⟩⟩
      simp [discover_rank_loop.body,more,failed,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  · obtain ⟨suffix,history⟩ := w.history_prefix (xs := xs) (ys := xs ++ steps) ⟨_,rfl⟩
    exact ⟨s,.inr ⟨reason,denied,history ▸ stop.append suffix⟩⟩

theorem finish_rank (old : w.ReachedRank xs run (w.resumeRank members roots rp ra found q i))
    (endOfQueue : ¬ i < q.len) :
    w.ReachedRank xs run (fun s => ok (.Ok found,s)) := by
  have done : w.resumeRank members roots rp ra found q i = fun s => ok (.Ok found,s) := by
    funext s
    rw [unfold_rank]
    simp [discover_rank_loop.body,endOfQueue]
  rwa [done] at old

end Lemma.Link.SC.DiscoveryWriter
