module
public import Proofs.Machine.RunPlaced

/-! `run_total`, the machine for every place of the request: the queue starts with the roots, and
the loop over the queue runs each place and the places that it gives. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- The cells and the queue of a run for every place of the request are within the work. -/
theorem machineWork_total (c : Ctx) (E : List Entry) {cells roots : Nat}
    (h : cells ≤ c.requestCost + c.requestPaths + rootMembers c + 1) (hr : roots ≤ rootMembers c) :
    cells + c.requestPaths + (ratesOf c E).entry * E.length + (ratesOf c E).supplied +
      (ratesOf c E).push * E.length + 6 * E.length + 2 * (E.length * E.length) + roots ≤
        machineWork c E := by
  simp only [ratesOf, machineWork, answerWork, Nat.add_mul]
  omega

/-- Start the traversal with the original root vector and a fresh processed index. -/
theorem run_total_spec (named : NamedModel) {ctx : eval.context.Ctx} {c : Ctx}
    {E : List Entry} (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hEP : ∀ π, PlacedIn c E π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E) {W : Nat} (hW : WorkFor c E W)
    (hTF : ∀ es : List Entry, IsAnswer c es → ClaimedPlaced c es → ∀ e ∈ es, ∀ w,
      e.outcome = .val w → InstDefinedIn c w)
    {heap0 : eval.heap.Heap} {memo0 : eval.outcome.Memo}
    (henv0 : AnswerEnv ctx heap0 c memo0 [])
    {roots : alloc.vec.Vec eval.outcome.Place} {psR : List Place}
    (hroots : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap0) roots.val psR)
    (hrootsP : ∀ π ∈ psR, c.RootPlace π) (hrootsC : ∀ π, c.RootPlace π → π ∈ psR)
    (hbud : heap0.cells.val.length + c.requestPaths + rates.entry * E.length + rates.supplied +
      rates.push * E.length + 6 * E.length + 2 * (E.length * E.length) + psR.length ≤ W)
    {M : Type} {ops : eval.machine.TotalHost M} (model : QueueModel ops E W)
    (host : M) (live : model.live host) :
    eval.machine.run_total ops ctx heap0 memo0 roots host ⦃ r =>
      match r.1 with
      | .Err s => model.blocked s
      | .Ok final => model.live final ∧ PlacedPost ctx c E heap0 heap0.cells.val.length rates r.2 ⦄ := by
  unfold eval.machine.run_total
  have hml : memo0.entries.val.length = 0 := by
    have := List.Forall₂.length_eq henv0.2.2.2.2.2.1.1
    simpa using this
  step as ⟨b, hb⟩
  have hbt : b = true := by
    rw [hb]
    simpa [alloc.vec.Vec.is_empty] using hml
  subst hbt
  simp only [massert_True, bind_ok]
  step with trail_new_spec named henv0.1 (Memo.ofEntries []) true as
    ⟨trail, hkeep, hreads, hkey, hninv, hsz⟩
  obtain ⟨kt,empty,hkt0⟩ := spec_imp_exists tableHolds_new
  obtain ⟨⟨result,next⟩,call,post⟩ := spec_imp_exists (model.start live empty)
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] using post
  | Ok table =>
  obtain ⟨ready,rfl⟩ := post
  simp only [bind_ok]
  refine run_placed_loop_spec named (ctx := ctx) hdet hE hEall hEP hDB hNum hHas valid hW hTF
    (heap0 := heap0) (base := heap0.cells.val.length) (psR := psR) hrootsC hbud heap0 memo0 roots
    trail table 0#usize ?_ model next ready
  refine ⟨by simp, [], psR, [], [], HeapSpec.heapExtends_refl _, by dsimp only; omega,
    List.nodup_nil, by simp, by simp, henv0, by rw [hreads]; simp [KeptRep, alloc.vec.Vec.new],
    by simp, fun i e h => by simp at h, hroots,
    ⟨[], List.Forall₂.nil, by simpa using hkt0⟩, List.nodup_nil, ?_, by simp, by simp, by simp,
    fun π h => h, ?_, by simp, hkeep, hkey, hninv⟩
  · intro π hπ; exact PlacedIn.root (hrootsP π hπ)
  · have := List.Forall₂.length_eq hroots; simp [this]

end Lemma.Machine
