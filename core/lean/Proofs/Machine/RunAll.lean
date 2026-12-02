module
public import Proofs.Machine.RunLoop1

/-! Package M (the machine): `run` from the roots, without and with the sweep. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem run_eval_spec (hS : StepRefines) {ctx : eval.context.Ctx} {c : Ctx} {L : Limits}
    {E : List Entry} (hdet : Determinism c) (hE : IsAnswer c E) (hEall : ∀ i e, E[i]? = some e → Swept c (Memo.ofEntries E) e.place ∨ ReadLater E i)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E) (hCost : CostOk c E) (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u) (hPC : PlaceCostOk c E) (hPairs : PairsOk c E) (hB : E.length < Usize.max)
    {heap0 : eval.heap.Heap} {memo0 : eval.outcome.Memo}
    (henv0 : StepEnv ctx heap0 c L memo0 [])
    (hbud0 : heap0.cells.val.length + 2 * ((2 ^ 32 + 2 ^ 24 + 16 + 2 ^ 31) * E.length + 2 ^ 42) + (16 + 2 ^ 30) * E.length +
      2 ^ 45 ≤ Usize.max)
    {roots : Slice eval.outcome.Place} {psR : List Place}
    (hroots : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap0.cells.val) roots.val psR)
    (hrootsP : ∀ π ∈ psR, c.RootPlace π)
    (hrootsE : ∀ π ∈ psR, ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π) :
    eval.machine.run ctx heap0 memo0 roots false ⦃ r =>
      ∃ es : List Entry, HeapExtends heap0 r.1 ∧
        r.1.cells.val.length ≤ heap0.cells.val.length + (2 ^ 32 + 2 ^ 24 + 16 + 2 ^ 31) * es.length +
          2 * pairsSum es ∧
        StepEnv ctx r.1 c L r.2 es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧
        (∀ π ∈ psR, HasEntry es π) ∧ Claimed c.RootPlace es ⦄ := by
  unfold eval.machine.run
  have h0 := run_loop0_spec hS hdet hE hEall hDB hNum hCost hHas hPC hPairs hB henv0 hbud0 hroots hrootsP hrootsE
  step with h0 as ⟨heap1, memo1, queue, hr⟩
  obtain ⟨es, hext, hgrow, henv, hsub, hhas, hcl, -⟩ := hr
  simp only [Bool.false_eq_true, ite_false, spec_ok]
  exact ⟨es, hext, hgrow, henv, hsub, hhas, hcl⟩

theorem run_sweep_spec (hS : StepRefines) {ctx : eval.context.Ctx} {c : Ctx} {L : Limits}
    {E : List Entry} (hdet : Determinism c) (hE : IsAnswer c E) (hEall : ∀ i e, E[i]? = some e → Swept c (Memo.ofEntries E) e.place ∨ ReadLater E i)
    (hEL : ∀ π, Swept c (Memo.ofEntries E) π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E) (hCost : CostOk c E) (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u) (hPC : PlaceCostOk c E) (hPairs : PairsOk c E) (hB : E.length < Usize.max)
    (hE30 : E.length ≤ 2 ^ 30) (hsv : SweptValSpec ctx c E)
    (hTF : ∀ es : List Entry, IsAnswer c es → ClaimedSwept c es → ∀ e ∈ es, ∀ w,
      e.outcome = .val w → InstDefinedIn c w)
    {heap0 : eval.heap.Heap} {memo0 : eval.outcome.Memo}
    (henv0 : StepEnv ctx heap0 c L memo0 [])
    {roots : Slice eval.outcome.Place} {psR : List Place} (hpsR : psR.length ≤ 2 ^ 32)
    (hroots : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap0.cells.val) roots.val psR)
    (hrootsP : ∀ π ∈ psR, c.RootPlace π) (hrootsC : ∀ π, c.RootPlace π → π ∈ psR)
    (hrootsE : ∀ π ∈ psR, ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π)
    (hbud : heap0.cells.val.length + 2 * ((2 ^ 32 + 2 ^ 24 + 16 + 2 ^ 31) * E.length + 2 ^ 42) + (16 + 2 ^ 30) * E.length +
      E.length + E.length * E.length + 2 ^ 45 ≤ Usize.max) :
    eval.machine.run ctx heap0 memo0 roots true ⦃ r => Loop1Post ctx c L E heap0 r ⦄ := by
  unfold eval.machine.run
  have h0 := run_loop0_spec hS hdet hE hEall hDB hNum hCost hHas hPC hPairs hB henv0 (by omega) hroots hrootsP hrootsE
  step with h0 as ⟨heap1, memo1, queue, hr⟩
  obtain ⟨es, hext, hgrow, henv, hsub, hhas, hcl, hq⟩ := hr
  simp only [ite_true]
  have hcs : ClaimedSwept c es := by
    intro i e he
    rcases hcl i e he with h | h
    · exact Or.inl (.root h)
    · exact Or.inr h
  refine run_loop1_spec hS hdet hE hEall hEL hDB hNum hCost hHas hPC hPairs hB hE30 hsv hTF hpsR hrootsC hbud
    heap1 memo1 queue (alloc.vec.Vec.new eval.outcome.Place) 0#usize ?_
  refine ⟨by simp, es, psR, [], hext, by simpa using hgrow, henv, hsub, hcs, hq,
    by simp [alloc.vec.Vec.new], List.nodup_nil, ?_, by simp, by simp, by simp, fun π h => h, ?_⟩
  · intro π hπ; exact Swept.root (hrootsP π hπ)
  · have := List.Forall₂.length_eq hq; simp [this]

end Lemma.Machine
