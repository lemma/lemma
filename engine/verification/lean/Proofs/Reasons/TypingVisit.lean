module
public import Proofs.Reasons.TypingExpansion

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.DiscoveryWriter

open HeapSpec DiscoveryWrite plan.typing_reasons plan.reports

variable {M : Type} {w : DiscoveryWriter M} {types : List Ir.Ty} {source : Pending}
    {rp : ir.program.Program} {i : Usize}
    {members : eval.table.KeyTable} {q expanded doneQ : PendingQueue} {found final : FailedPaths}
    {items : List Pending} {b : Bool} {xs : List DiscoveryWrite}

def pendingName (members : eval.table.KeyTable) (rp : ir.program.Program)
    (source : Pending) (node : ir.program.Node) (expanded : Bool) : ReadCall Bool :=
  fun inst state =>
    if expanded then ok (.Ok true,state)
    else if source.alive then name_used inst state members rp source.scope node
    else ok (.Ok true,state)

theorem pendingName_checked {node : ir.program.Node} {used : Bool}
    (call : Checks (fun inst state => name_used inst state members rp source.scope node) used)
    (b : Bool) :
    Checks (fun inst state => pendingName members rp source node b inst state) (if b then true else if source.alive then used else true) := by
  cases b
  · by_cases h : source.alive = true
    · simpa only [pendingName,Bool.false_eq_true,ite_false,h,ite_true] using call
    · exact Checks.constant _ (by intros; simp [pendingName,h])
  · exact Checks.constant _ (by intros; rfl)

theorem pending_visit_eq {node : ir.program.Node} (inst : ReportBuffer M) (s mid : M)
    (expansion : expand inst s members rp q i = ok (.Ok b,mid,expanded))
    (hit : expanded.val[i.val]? = some source)
    (nodeAt : rp.exprs.nodes.val[source.expr.val]? = some node)
    (found : FailedPaths) :
    visit_pending inst members rp q i (s,found) = (do
      let (r,t) ← pendingName members rp source node b inst mid
      match r with
      | .Err reason => ok (.Err reason,expanded,t,found)
      | .Ok used =>
        if b then ok (.Ok (),expanded,t,found)
        else
          let (item,back) ← alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexUsizeSlice Pending) expanded i
          let (result,next,final) ← inst.failure t found (item.path,!used)
          ok (result,back {item with path := alloc.vec.Vec.new Usize},next,final)) := by
  simp only [visit_pending,expansion,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases b with
  | true => simp [pendingName,uncurry]
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    rw [Meas.vindex_eq _ _ (List.getElem?_eq_some_iff.mp hit).1,
      (List.getElem?_eq_some_iff.mp hit).2,bind_ok,
      Meas.vindex_eq _ _ (List.getElem?_eq_some_iff.mp nodeAt).1,
      (List.getElem?_eq_some_iff.mp nodeAt).2,bind_ok]
    by_cases h : source.alive = true
    · simp only [pendingName,h,ite_true,Bool.false_eq_true,ite_false]
      apply congrArg (Std.bind _)
      funext pair
      obtain ⟨r,t⟩ := pair
      cases r with
      | Ok used => cases used <;> simp [uncurry,core.mem.swap]
      | Err => simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · simp only [pendingName,h,ite_false,Bool.false_eq_true,uncurry,bind_ok]
      rfl

def visitWrites (types : List Ir.Ty) (items : List Pending) (b : Bool) : List DiscoveryWrite :=
  writes types items ++ if b then [] else [.found]

theorem visit (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits)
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
    (w.Observed (xs ++ steps) → ∀
      (state : M), w.live state (w.history xs) → Passed w.machine (w.history xs) →
    let seen := w.history (xs ++ steps)
    let run := visit_pending (ReportBuffer.Blanket w.host) members rp q i (state,found)
    ∃ next, (run = ok (.Ok (),doneQ,next,final) ∧ w.live next seen ∧ Passed w.machine seen) ∨
      ∃ reason buffer paths, run = ok (.Err reason,buffer,next,paths) ∧ WriteStop w.machine seen reason) := by
  obtain ⟨v,entries,eq,append,trace,related,go⟩ :=
    pushes_expand physical width members rp q i ready hit rep room _ expanded expansion
  cases eq
  rw [pushed,List.append_cancel_left_eq] at append
  subst entries
  have last : Interleaves (if b then [] else [.found]) (if b then [] else [.found]) := by
    cases b
    · exact Interleaves.foundSlot
    · exact Interleaves.empty
  have position : expanded.val[i.val]? = some source := by
    rw [pushed,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1,hit]
  have flag := pendingName_checked checked b
  obtain ⟨scratch,layout,check⟩ := flag.scratch w Pending (alloc.vec.Vec Usize × Bool)
  refine ⟨_,related.append (layout.append last),?_⟩
  intro obs state here passed
  simp only [← List.append_assoc] at obs ⊢
  obtain ⟨mid,⟨step,alive,pass⟩ | ⟨reason,buffer,denied,failed⟩⟩ :=
    go xs count (obs.prefix ⟨_,(List.append_assoc _ _ _).symm⟩) state here passed
  · rw [pending_visit_eq _ _ _ expansion position nodeAt] at direct
    rw [pending_visit_eq _ _ _ step position nodeAt]
    obtain ⟨active,⟨read,healthy,granted⟩ | ⟨reason,refused,stop⟩⟩ :=
      check (xs ++ trace) (obs.prefix ⟨_,rfl⟩) mid alive pass
    case inr =>
      obtain ⟨suffix,history⟩ := w.history_prefix (xs := xs ++ trace ++ scratch)
        (ys := xs ++ trace ++ scratch ++ if b then [] else [.found]) ⟨_,rfl⟩
      exact ⟨active,.inr ⟨reason,expanded,found,by simp [refused,uncurry],history ▸ stop.append suffix⟩⟩
    simp only [flag.1,uncurry,bind_ok] at direct
    simp only [read,uncurry,bind_ok]
    cases b with
    | true =>
      simp only [ite_true,ok.injEq,Prod.mk.injEq,true_and] at direct
      obtain ⟨rfl,rfl⟩ := direct
      simp only [ite_true,List.append_nil]
      exact ⟨active,.inl ⟨rfl,healthy,granted⟩⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false] at direct ⊢
      let secondary := !(if source.alive then used else true)
      obtain ⟨⟨item,back⟩,taken,tail⟩ := (bind_eq_ok ..).mp direct
      simp only [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.failure,
        Std.bind_assoc] at tail
      obtain ⟨output,push,last⟩ := (bind_eq_ok ..).mp tail
      simp only [bind_ok,uncurry] at last
      cases ok_injective last
      have size := final.property
      rw [Replay.vec_push_ok_val push,List.length_append,List.length_singleton] at size
      have count' : found.val.length = failureCount (xs ++ trace ++ scratch) := by
        rw [DiscoveryWrite.failure_append,layout.failed,show failureCount [] = 0 from rfl,Nat.add_zero]
        rw [DiscoveryWrite.failure_append,related.failed,length]
        exact (Nat.add_zero _).symm.trans (congrArg (failureCount xs + ·)
          (failure_enqueue (fun item : Pending => item.path.val.length) (fun _ => 0)
            (fun item => ⟨types,item.scope.binders.val.length⟩) items).symm)
      obtain ⟨next,⟨v,put,success,live,pass'⟩ | ⟨reason,denied,stop⟩⟩ :=
        record found (item.path,secondary) (by omega) count' obs active healthy granted width
      · rw [push,ok.injEq] at put
        subst v
        change ReportBuffer.Blanket.failure w.host active found (item.path,secondary) = ok (.Ok (),next,final) at success
        refine ⟨next,.inl ⟨?_,live,pass'⟩⟩
        dsimp only [secondary] at success
        simp only [taken,bind_ok,uncurry,success]
      · refine ⟨next,.inr ⟨reason,back {item with path := alloc.vec.Vec.new Usize},found,?_,stop⟩⟩
        change ReportBuffer.Blanket.failure w.host active found (item.path,secondary) = ok (.Err reason,next,found) at denied
        dsimp only [secondary] at denied
        simp only [taken,bind_ok,uncurry,denied]
  · obtain ⟨suffix,history⟩ := w.history_prefix (xs := xs ++ trace)
      (ys := xs ++ trace ++ scratch ++ if b then [] else [.found]) ⟨_,(List.append_assoc _ _ _).symm⟩
    refine ⟨mid,.inr ⟨reason,buffer,found,?_,history ▸ failed.append suffix⟩⟩
    simp [visit_pending,denied,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

end Lemma.Link.SC.DiscoveryWriter
