module
public import Proofs.Machine.Start

/-! Package M (the machine): `eval` and `sweep` refine their laws. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem hasEntry_idx {E : List Entry} {π : Place} (h : HasEntry E π) :
    ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π := by
  obtain ⟨e, he, hp⟩ := h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  exact ⟨i, e, hi, hp⟩

theorem eval_proof (hS : StepRefines) (hdet : ∀ c, Determinism c) (hP : PairsBound) :
    EvalRefines := by
  intro ctx heap c L hrep hwf hinit hrepr hδ hset
  obtain ⟨E, hEl, hE30, hDB, hNum, hCost, hPO, hHas, hPC⟩ := reference (hdet c) hP hrepr hset
  have hmax := usizeMax_of hrepr
  obtain ⟨roots, heap1, psR, hrp, hext, hwf1, hcs1, hlen1, hpsR, hF, hiff⟩ :=
    start_roots hrep hwf hinit hrepr hset
  have henv0 := start_env hrep hwf hrepr hδ hset hext hwf1 hcs1 hlen1
  have hrun := run_eval_spec hS (hdet c) hEl.1 hEl.2.2.2 hDB hNum hCost hHas hPC hPO (by omega) henv0 (by omega)
    (roots := alloc.vec.Vec.deref roots) (psR := psR) (by simpa [alloc.vec.Vec.deref] using hF) (fun π h => (hiff π).mpr h)
    (fun π h => hasEntry_idx (hEl.2.1 π (Swept.root ((hiff π).mpr h))))
  obtain ⟨⟨h2, m2⟩, hr, es, hext2, hgrow, henv, hsub, hhas, hcl⟩ := spec_imp_exists hrun
  have hev : eval.eval ctx heap = ok (m2, h2) := by
    unfold eval.eval
    rw [hrp]
    simp [eval.outcome.Memo.new, hr]
  rw [hev]
  have hwfr : WfHeap ctx.program.exprs.nodes.val h2.cells.val := henv.2.1.2.2.1
  refine ⟨m2, h2, rfl, hwfr, ⟨es, henv.2.2.2.2.2.1⟩, ?_⟩
  intro es' hes'
  have := memoRep_fun henv.2.2.2.2.2.1 hes'
  subst this
  refine ⟨henv.2.2.2.2.2.2.1, fun π hπ => hhas π ((hiff π).mp hπ), ?_, hcl⟩
  have h1 := entries_le hEl.1 henv.2.2.2.2.2.2.1 hsub
  have h2 := hEl.2.2.1
  omega

/-- The run of `sweep`: the answer of reference, and what the run ends with. -/
theorem sweep_run (hS : StepRefines) (hdet : ∀ c, Determinism c) (hP : PairsBound) {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} {L : Limits} (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap)
    (hinit : InitialHeap heap) (hrepr : c.Representable) (hδ : c.δ = δRust)
    (hset : Setup c c.ann L) :
    ∃ (E : List Entry) (m2 : eval.outcome.Memo) (h2 : eval.heap.Heap) (es : List Entry),
      (SweepLaw c (c.prog.bound c.ann L.rows) E ∧ E.length ≤ 2 ^ 30 ∧
        (∀ e ∈ E, e.outcome.DimBounded) ∧ NumsFit E ∧ CostOk c E ∧ PairsOk c E ∧
        PlacesInProgram c E ∧ PlaceCostOk c E) ∧
      eval.sweep ctx heap = ok (m2, h2) ∧ HeapExtends heap h2 ∧
      h2.cells.val.length ≤ 2 ^ 40 + 2 ^ 32 + 1 + (2 ^ 32 + 2 ^ 24 + 16 + 2 ^ 31) * es.length +
        E.length * E.length + 2 * pairsSum es ∧
      StepEnv ctx h2 c L m2 es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧ ClaimedSwept c es ∧
      ∀ π, Swept c (Memo.ofEntries es) π → HasEntry es π := by
  obtain ⟨E, hEl, hE30, hDB, hNum, hCost, hPO, hHas, hPC⟩ := reference (hdet c) hP hrepr hset
  have hmax := usizeMax_of hrepr
  obtain ⟨roots, heap1, psR, hrp, hext, hwf1, hcs1, hlen1, hpsR, hF, hiff⟩ :=
    start_roots hrep hwf hinit hrepr hset
  have henv0 := start_env hrep hwf hrepr hδ hset hext hwf1 hcs1 hlen1
  have hEE : E.length * E.length ≤ 2 ^ 60 := by
    calc E.length * E.length ≤ 2 ^ 30 * 2 ^ 30 := Nat.mul_le_mul hE30 hE30
      _ = 2 ^ 60 := by norm_num
  have hrun := run_sweep_spec hS (hdet c) hEl.1 hEl.2.2.2 hEl.2.1 hDB hNum hCost hHas hPC hPO (by omega) hE30
    (sweptValSpec_proof ctx c E) (instDefined_answer hset) henv0
    (roots := alloc.vec.Vec.deref roots) (psR := psR) (by omega)
    (by simpa [alloc.vec.Vec.deref] using hF) (fun π h => (hiff π).mpr h)
    (fun π h => (hiff π).mp h)
    (fun π h => hasEntry_idx (hEl.2.1 π (Swept.root ((hiff π).mpr h)))) (by omega)
  obtain ⟨⟨h2, m2⟩, hr, es, hext2, hgrow, henv, hsub, hcl, hhas⟩ := spec_imp_exists hrun
  have hev : eval.sweep ctx heap = ok (m2, h2) := by
    unfold eval.sweep
    rw [hrp]
    simp [eval.outcome.Memo.new, hr]
  exact ⟨E, m2, h2, es, ⟨hEl, hE30, hDB, hNum, hCost, hPO, hHas, hPC⟩, hev, List.IsPrefix.trans hext hext2,
    (by
      have : h2.cells.val.length ≤ heap1.cells.val.length +
          (2 ^ 32 + 2 ^ 24 + 16 + 2 ^ 31) * es.length + E.length * E.length + 2 * pairsSum es := hgrow
      omega), henv, hsub, hcl, hhas⟩

theorem sweep_proof (hS : StepRefines) (hdet : ∀ c, Determinism c) (hP : PairsBound) :
    SweepRefines := by
  intro ctx heap c L hrep hwf hinit hrepr hδ hset
  obtain ⟨E, m2, h2, es, ⟨hEl, hE30, hDB, hNum, hCost, hPO, hHas, hPC⟩, hev, hext, hgrow, henv, hsub, hcl, hhas⟩ :=
    sweep_run hS hdet hP hrep hwf hinit hrepr hδ hset
  rw [hev]
  have hwfr : WfHeap ctx.program.exprs.nodes.val h2.cells.val := henv.2.1.2.2.1
  refine ⟨m2, h2, rfl, hwfr, ⟨es, henv.2.2.2.2.2.1⟩, ?_⟩
  intro es' hes'
  have := memoRep_fun henv.2.2.2.2.2.1 hes'
  subst this
  refine ⟨henv.2.2.2.2.2.2.1, hhas, ?_, hcl⟩
  have h1 := entries_le hEl.1 henv.2.2.2.2.2.2.1 hsub
  have h2 := hEl.2.2.1
  omega

end Lemma.Machine
