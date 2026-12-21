module
public import Proofs.Reasons.RankWriter
public import Proofs.Reasons.TypingWriter

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

variable {M : Type} {w : Writer M} {rp : ir.program.Program} {ra : ir.annotations.Annotations}
  {sh : plan.Shared} {all : alloc.vec.Vec plan.reports.Spot}

private theorem dispatch_unfold (inst : plan.reports.ReportBuffer M)
    (state : M) (out : ReportsVec) (i : Usize) :
    plan.reports_into_loop inst rp ra sh all state out i = (do
      let action ← plan.reports_into_loop.body inst rp ra sh all state out i
      match action with
      | .cont q => plan.reports_into_loop inst rp ra sh all q.1 q.2.1 q.2.2
      | .done x => ok x) := by
  unfold plan.reports_into_loop
  rw [loop.eq_def]
  congr 1
  funext action
  cases action <;> rfl

def traversal (w : Writer M) (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (sh : plan.Shared) (all : alloc.vec.Vec plan.reports.Spot) (out : ReportsVec)
    (i : Usize) (state : M) :=
  plan.reports_into_loop (plan.reports.ReportBuffer.Blanket w.host) rp ra sh all state out i

/-- At each spot, any certified suffix suffices for the run from the start.
This retains prefix observations even if a later spot is refused. -/
def Through (P : Program) (A : Annotations) (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (sh : plan.Shared) (all : alloc.vec.Vec plan.reports.Spot) (out : ReportsVec) (i : Usize) : Prop :=
  ∀ {M : Type} (w : Writer M), w.Covers rp ra P A → FreshHost Usize w.host w.machine w.live w.word →
    w.machine.bits = Usize.numBits → ∀ v, w.Follows out v (w.traversal rp ra sh all out i) →
    w.Follows (alloc.vec.Vec.new plan.reports.Report) v
      (plan.reports_into (plan.reports.ReportBuffer.Blanket w.host) rp ra sh all)

variable {P : Program} {A : Annotations}

theorem Through.advance {out one two three : ReportsVec}
    {i j : Usize} {spot : plan.reports.Spot}
    (before : Through P A rp ra sh all out i) (more : i < all.len)
    (found : all.val[i.val]? = some spot)
    {S : Spot} (hin : PlanInputs rp ra P A) (indexes : ReportIndexes rp ra P A sh)
    (hAll : AnnRepAll ra A) (hs : SpotRep spot S) (hS : InProg P S)
    (skip : ∃ b, DiscoveryWriter.Checks (fun inst state => plan.holds inst state rp ra sh spot .Scope) b ∧
      (Accepted P A → b = true))
    (scope : plan.reasons.scope_reasons directReports rp ra sh spot out () = ok (.Ok one,()))
    (typed : plan.reasons.typing_reasons directReports rp ra sh spot one () = ok (.Ok two,()))
    (ranked : plan.reasons.ranking_reasons directReports rp ra sh spot two () = ok (.Ok three,()))
    (inc : j.val = i.val + 1) : Through P A rp ra sh all three j := by
  intro M w ready physical width v tail
  apply before w ready physical width v
  obtain ⟨x,eq,beginning⟩ := tracks_scope physical width sh spot out hin indexes hs hS ready skip _ scope
  cases eq
  obtain ⟨z,eq,second⟩ := tracks_typing physical width sh spot one hin indexes hs ready _ typed
  cases eq
  obtain ⟨y,eq,third⟩ := tracks_ranking physical width sh spot two hin indexes hAll hs hS ready _ ranked
  cases eq
  let finish := fun state => Std.bind (plan.reasons.ranking_reasons (plan.reports.ReportBuffer.Blanket w.host)
      rp ra sh spot two state) fun pair =>
    match pair.1 with
    | .Ok reports => w.traversal rp ra sh all reports j pair.2
    | .Err reason => ok (.Err reason,pair.2)
  have last : w.Follows two v finish := by
    apply third.thenRun tail
    · intro state next checked
      simp only [finish,checked,bind_ok]
    · intro state next reason denied
      simp only [finish,denied,bind_ok]
  let middle := fun state => Std.bind (plan.reasons.typing_reasons (plan.reports.ReportBuffer.Blanket w.host)
      rp ra sh spot one state) fun pair =>
    match pair.1 with
    | .Ok reports => Std.bind (plan.reasons.ranking_reasons (plan.reports.ReportBuffer.Blanket w.host)
        rp ra sh spot reports pair.2) fun lastPair =>
      match lastPair.1 with
      | .Ok final => w.traversal rp ra sh all final j lastPair.2
      | .Err reason => ok (.Err reason,lastPair.2)
    | .Err reason => ok (.Err reason,pair.2)
  have after : w.Follows one v middle := by
    apply second.thenRun last
    · intro state next call
      simp only [middle,call,bind_ok,finish]
    · intro state next reason call
      simp only [middle,call,bind_ok]
  obtain ⟨k,add,step⟩ := HeapSpec.usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have same : k = j := by scalar_tac
  subst k
  apply beginning.thenRun after
  · intro state next checked
    unfold traversal
    rw [dispatch_unfold]
    simp only [plan.reports_into_loop.body,more,ite_true,alloc.vec.Vec.index_slice_index,
      vec_idx i found,bind_ok,checked,uncurry,core.result.Result.Insts.CoreOpsTry.branch,add,middle]
    rw [Std.bind_assoc]
    apply congrArg (Std.bind _)
    funext pair
    rcases pair with ⟨result,s⟩
    cases result with
    | Err => simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok =>
      simp only [uncurry,bind_ok]
      rw [Std.bind_assoc]
      apply congrArg (Std.bind _)
      funext value
      rcases value with ⟨result,final⟩
      cases result <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,traversal]
  · intro state next reason denied
    unfold traversal
    rw [dispatch_unfold]
    simp [plan.reports_into_loop.body,more,alloc.vec.Vec.index_slice_index,
      vec_idx i found,bind_ok,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem Through.finish {out : ReportsVec} {i : Usize} (before : Through P A rp ra sh all out i)
    (last : ¬ i < all.len) (w : Writer M) (ready : w.Covers rp ra P A)
    (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) :
    w.Follows (alloc.vec.Vec.new plan.reports.Report) out
      (plan.reports_into (plan.reports.ReportBuffer.Blanket w.host) rp ra sh all) := by
  apply before w ready physical width out
  unfold traversal
  conv => arg -1; ext state; rw [dispatch_unfold]
  simp only [plan.reports_into_loop.body,last,ite_false,bind_ok]
  exact w.stays out

end Lemma.Link.SC.Writer
