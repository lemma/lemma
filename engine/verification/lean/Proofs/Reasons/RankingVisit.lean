module
public import Proofs.Reasons.RankingChildrenWrite
public import Proofs.Reasons.RankingChecks

import Proofs.Heap.Bind
@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.DiscoveryWriter

open DiscoveryWrite plan.ranking_reasons plan.reports Lemma.Proofs

abbrev RankFailure := plan.ranking_reasons.Found
abbrev RankVisit (M : Type) := Result (core.result.Result Unit eval.storage.Stop × RankQueue × M × RankFailures)

variable {M : Type} {w : DiscoveryWriter M}
    {members roots : eval.table.KeyTable} {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {q kids result : RankQueue} {found final : RankFailures} {i : Usize} {wk : Walked}

def failureAt (members roots : eval.table.KeyTable) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (wk : Walked) (all : Bool) : ReadCall (Option RankFailure) :=
  fun inst state => do
    if all then
      let (status,mid) ← plan.ranking.ranked_from inst state members roots rp ra wk.item
      match status with
      | .Err reason => ok (.Err reason,mid)
      | .Ok true => ok (.Ok none,mid)
      | .Ok false =>
        let (r,next) ← secondary inst mid members roots rp ra wk
        match r with
        | .Ok flag => ok (.Ok (some ⟨wk.path,flag⟩),next)
        | .Err reason => ok (.Err reason,next)
    else ok (.Ok none,state)

def inspectRank (members roots : eval.table.KeyTable) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (wk : Walked) (stack : RankQueue) (k : Usize) :
    ReadCall (Option RankFailure) :=
  fun inst state => do
    let (r,mid) ← ranked_children inst state members roots rp ra stack.deref k
    match r with
    | .Err reason => ok (.Err reason,mid)
    | .Ok all => failureAt members roots rp ra wk all inst mid

def finishRank (inst : ReportBuffer M) (state : M) (q : RankQueue) (found : RankFailures)
    (f : Option RankFailure) : RankVisit M := do
  let (r,s,v) ← match f with
    | none => ok (core.result.Result.Ok (),state,found)
    | some value => inst.rank_failure state found value
  ok (r,q,s,v)

theorem visit_rank_eq (inst : ReportBuffer M) (s next : M) (out : RankFailures)
    (hit : q.val[i.val]? = some wk)
    (read : children inst s members (q.set i (released wk)) rp ra wk = ok (.Ok (),next,result))
    : visit_rank inst members roots rp ra q i (s,out) = (do
      let (r,t) ← inspectRank members roots rp ra wk result q.len inst next
      match r with
      | .Err reason => ok (.Err reason,result,t,out)
      | .Ok f => finishRank inst t result out f) := by
  have len : (q.set i (released wk)).len = q.len := by
    apply UScalar.eq_of_val_eq
    simp [alloc.vec.Vec.set_val_eq]
  unfold released at len read
  simp only [len,visit_rank,alloc.vec.Vec.index_mut_slice_index,vec_idx_mut i hit,
    take_walked,core.mem.swap,uncurry,read,inspectRank,Std.bind_assoc,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  apply congrArg (Std.bind _)
  funext x
  obtain ⟨r,t⟩ := x
  cases r with
  | Err => simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok all =>
    cases all with
    | false => simp [failureAt,finishRank,uncurry]
    | true =>
      simp only [failureAt,ite_true,Std.bind_assoc,uncurry,bind_ok]
      apply congrArg (Std.bind _)
      funext y
      obtain ⟨status,mid⟩ := y
      cases status with
      | Err => simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok ranked =>
        cases ranked with
        | true => simp [finishRank,uncurry]
        | false =>
          simp only [Bool.false_eq_true,ite_false,Std.bind_assoc,uncurry,bind_ok]
          apply congrArg (Std.bind _)
          funext z
          obtain ⟨flag,last⟩ := z
          cases flag with
          | Err => simp [uncurry,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
          | Ok =>
            simp only [uncurry,bind_ok,finishRank]
            apply congrArg (Std.bind _)
            funext x
            obtain ⟨r,next,v⟩ := x
            cases r <;> simp [uncurry,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

def visitSlots (f : Option RankFailure) (depth : Nat) (n : List (Nat × BinderRequest)) :=
  transfers depth n ++ (f.toList.map fun _ => DiscoveryWrite.found)

def RankVisitOk (w : DiscoveryWriter M) (q result : RankQueue) (found final : RankFailures)
    (steps : List DiscoveryWrite) (run : M → RankVisit M) : Prop :=
  ∀ xs, q.val.length = pendingCount xs → found.val.length = failureCount xs →
    w.ObservedFor Walked RankFailure (xs ++ steps) →
    ∀ state, w.live state (w.history xs) → Passed w.machine (w.history xs) →
      let seen := w.history (xs ++ steps)
      ∃ next, (run state = ok (.Ok (),result,next,final) ∧ w.live next seen ∧ Passed w.machine seen) ∨
        ∃ reason buffer paths, run state = ok (.Err reason,buffer,next,paths) ∧
          WriteStop w.machine seen reason

theorem finish_checked (width : w.machine.bits = Usize.numBits)
    (space : found.val.length < Usize.max) {f : Option RankFailure}
    (insert : final.val = found.val ++ f.toList)
    {depth : Nat} {n : List (Nat × BinderRequest)} (hit : q.val[i.val]? = some wk)
    (moves : w.Moves (q.set i (released wk)) result depth n (fun s =>
      children (ReportBuffer.Blanket w.host) s members (q.set i (released wk)) rp ra wk))
    (flag : Checks (inspectRank members roots rp ra wk result q.len) f) :
    ∃ steps, Interleaves steps (visitSlots f depth n) ∧
    w.RankVisitOk q result found final steps
      (fun s => visit_rank (ReportBuffer.Blanket w.host) members roots rp ra q i (s,found)) := by
  obtain ⟨trace,related,go⟩ := moves
  have hits : Interleaves (f.toList.map fun _ => DiscoveryWrite.found)
      (f.toList.map fun _ => DiscoveryWrite.found) := by
    cases f
    · exact Interleaves.empty
    · exact Interleaves.foundSlot
  obtain ⟨scratch,layout,check⟩ := flag.selects w
  refine ⟨_,related.append (layout.append hits),?_⟩
  intro xs count length obs state here passed
  simp only [← List.append_assoc] at obs ⊢
  obtain ⟨mid,⟨read,alive,pass⟩ | ⟨reason,v,denied,stop⟩⟩ :=
    go xs (by simp [alloc.vec.Vec.set_val_eq,count]) (obs.prefix ⟨_,(List.append_assoc _ _ _).symm⟩) state here passed
  · rw [visit_rank_eq _ _ _ _ hit read]
    obtain ⟨ready,⟨call,live,success⟩ | ⟨reason,refused,stop⟩⟩ :=
      check (xs ++ trace) (obs.prefix ⟨_,rfl⟩) mid alive pass
    case inr =>
      obtain ⟨suffix,history⟩ := w.history_prefix (xs := xs ++ trace ++ scratch)
        (ys := xs ++ trace ++ scratch ++ (f.toList.map fun _ => DiscoveryWrite.found)) ⟨_,rfl⟩
      exact ⟨ready,.inr ⟨reason,result,found,by simp [refused,uncurry],history ▸ stop.append suffix⟩⟩
    simp only [call,bind_ok,uncurry_apply_pair]
    cases f with
    | none =>
      have same : final = found := alloc.vec.Vec.ext _ _ (by simpa using insert)
      subst final
      exact ⟨ready,.inl ⟨by simp [finishRank],by simpa using live,by simpa using success⟩⟩
    | some value =>
      have len : found.val.length = failureCount (xs ++ trace ++ scratch) := by
        rw [DiscoveryWrite.failure_append,layout.failed,show failureCount [] = 0 from rfl,Nat.add_zero]
        rw [DiscoveryWrite.failure_append,related.failed,show failureCount (transfers depth n) = 0 from
          failure_enqueue (fun _ => depth) Prod.fst Prod.snd n,Nat.add_zero,length]
      obtain ⟨next,⟨v,push,success,live,okRun⟩ | ⟨reason,refused,stop⟩⟩ :=
        record found value space len obs ready live success width
      · have eq : v = final := alloc.vec.Vec.ext _ _ (by rw [insert,Replay.vec_push_ok_val push]; rfl)
        subst v
        change ReportBuffer.Blanket.rank_failure w.host ready found value = ok (.Ok (),next,final) at success
        exact ⟨next,.inl ⟨by simp [finishRank,success],live,okRun⟩⟩
      · change ReportBuffer.Blanket.rank_failure w.host ready found value = ok (.Err reason,next,found) at refused
        exact ⟨next,.inr ⟨reason,result,found,by simp [finishRank,refused],stop⟩⟩
  · obtain ⟨suffix,history⟩ := w.history_prefix (xs := xs ++ trace)
      (ys := xs ++ trace ++ scratch ++ (f.toList.map fun _ => DiscoveryWrite.found))
      ⟨_,(List.append_assoc _ _ _).symm⟩
    refine ⟨mid,.inr ⟨reason,v,found,?_,history ▸ stop.append suffix⟩⟩
    unfold released at denied
    simp [visit_rank,alloc.vec.Vec.index_mut_slice_index,vec_idx_mut i hit,
      take_walked,core.mem.swap,denied,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

end Lemma.Link.SC.DiscoveryWriter
