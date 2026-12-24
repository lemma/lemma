module
public import Proofs.Machine.RunPlace
public import Proofs.Machine.ExplainResume

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Lemma.Ir.Execution

/-- A queue visit starts with an empty scheduling stack. The host and the
allocation prefix continue from the preceding visit, including the buffers
used to discover this place. The memo and the naming and read trail are
retained across visits. -/
def TotalVisitPost {M : Type} (host : eval.storage.Storage M) (m : Execution.Machine)
    (initial : M) (prior : List Event) (named : NamedModel) (ctx : eval.context.Ctx)
    (c : Ctx) (E : List Entry) (heap : eval.heap.Heap) (es : List Entry) (π : Place)
    (trail : eval.machine.Trail) (rates : RunRates) (W : Nat)
    (r : core.result.Result M eval.storage.Stop × eval.heap.Heap × eval.outcome.Memo ×
      eval.machine.Trail)
    (running : M → eval.stacks.PlaceStack → List Event → Prop :=
      StackHistory host (m.after prior) initial true) : Prop :=
  match r.1 with
  | .Err reason => VisitStop host (m.after prior) initial E W reason ∧
      (Stopped W reason ∨ ExplainFailure m prior reason)
  | .Ok next => RunPost named ctx c E heap es π trail rates r.2 ∧
      ∃ stack events, running next stack events ∧
        Passed m (prior ++ events) ∧ stack.top.val = 0

variable {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine}
    {initial : M} {prior : List Event}

theorem checked_total_visit_live (passed : Passed m prior)
    {live : M → List Event → Prop}
    {running : M → eval.stacks.PlaceStack → List Event → Prop}
    (physical : VisitSupply host (m.after prior) initial live running)
    (here : live initial []) (width : m.bits = Usize.numBits)
    (named : NamedModel) {ctx : eval.context.Ctx} {c : Ctx}
    {E es0 : List Entry} {π0 : Place} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {root : eval.outcome.Place} (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E) {W : Nat} (hW : WorkFor c E W)
    (trail : eval.machine.Trail) (hkey : trail.key.val = c.prog.maxKey)
    (hbud : heap.cells.val.length + c.requestPaths + rates.entry * (E.length - es0.length) +
      rates.push * E.length + (rates.supplied - supSum c es0) ≤ W + named.size trail.named)
    (henv : AnswerEnv ctx heap c memo es0)
    (hsub : ∀ e ∈ es0, ∃ e' ∈ E, e'.place = e.place)
    (hroot : PlaceRep ctx.program.exprs.nodes.val heap root π0)
    (hπ0 : ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π0)
    (hkept : trail.keep = true → KeptRep ctx.program.exprs.nodes.val heap trail.reads es0)
    (hninv : named.Inv ctx c heap (Memo.ofEntries es0) trail.named) :
    eval.machine.TotalHost.Blanket.visit host initial ctx heap memo trail root ⦃ r =>
      TotalVisitPost host m initial prior named ctx c E heap es0 π0 trail rates W r running ⦄ := by
  unfold eval.machine.TotalHost.Blanket.visit
  obtain ⟨stack,fresh,-,empty,items⟩ := spec_imp_exists stack_new
  rw [fresh,bind_ok]
  let model := checkedVisitLive physical width E W
  have ready : StackOk stack E.length := by
    refine ⟨?_,?_⟩ <;> simp [empty,items]
  refine spec_bind (run_on_stack_spec named hdet hE hEall hDB hNum hHas valid hW trail hkey hbud
    henv hsub hroot hπ0 hkept hninv model.work model.blocked model.step model.size
    (fun _ => model.operands) ⟨stack, initial⟩ ⟨[], physical.active.mpr ⟨StackHistory.start fresh,here⟩⟩ ready empty) ?_
  rintro ⟨result,h,table,kept,final⟩ post
  cases result with
  | Err reason =>
    have failed : VisitStop host (m.after prior) initial E W reason := post
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨failed,failed.from_prefix passed⟩
  | Ok =>
    obtain ⟨run,⟨events,hist⟩,_,top⟩ := post
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
    exact ⟨run,final.stack,events,hist,passed.after_iff.mp (physical.active.mp hist).1.passed,top⟩

theorem checked_total_visit (passed : Passed m prior)
    (physical : VisitHost host (m.after prior) initial) (width : m.bits = Usize.numBits)
    (named : NamedModel) {ctx : eval.context.Ctx} {c : Ctx}
    {E es0 : List Entry} {π0 : Place} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {root : eval.outcome.Place} (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E) {W : Nat} (hW : WorkFor c E W)
    (trail : eval.machine.Trail) (hkey : trail.key.val = c.prog.maxKey)
    (hbud : heap.cells.val.length + c.requestPaths + rates.entry * (E.length - es0.length) +
      rates.push * E.length + (rates.supplied - supSum c es0) ≤ W + named.size trail.named)
    (henv : AnswerEnv ctx heap c memo es0)
    (hsub : ∀ e ∈ es0, ∃ e' ∈ E, e'.place = e.place)
    (hroot : PlaceRep ctx.program.exprs.nodes.val heap root π0)
    (hπ0 : ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π0)
    (hkept : trail.keep = true → KeptRep ctx.program.exprs.nodes.val heap trail.reads es0)
    (hninv : named.Inv ctx c heap (Memo.ofEntries es0) trail.named) :
    eval.machine.TotalHost.Blanket.visit host initial ctx heap memo trail root ⦃ r =>
      TotalVisitPost host m initial prior named ctx c E heap es0 π0 trail rates W r ⦄ :=
  checked_total_visit_live passed physical.supply trivial width named hdet hE hEall hDB hNum
    hHas valid hW trail hkey hbud henv hsub hroot hπ0 hkept hninv

end Lemma.Machine
