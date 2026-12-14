module
public import Proofs.Machine.Start
public import Proofs.Machine.SuppliedSum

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

/-- The root run retains its reference answer and the environment for replaying reads. -/
theorem eval_run (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hinit : InitialHeap heap)
    (hrepr : c.Representable) (hδ : c.δ = δRust) (hset : Setup c c.ann L) :
    ∃ (E : List Entry) (m : eval.outcome.Memo) (h : eval.heap.Heap) (es : List Entry),
      (SweepLaw c (c.prog.bound c.ann L.rows) E ∧ E.length ≤ 2 ^ 30 ∧
        (∀ e ∈ E, e.outcome.DimBounded) ∧ NumsFit E ∧ CostOk c E ∧
        PlacesInProgram c E ∧ PlaceCostOk c E) ∧
      eval.eval ctx heap = ok (m, h) ∧
      (∃ roots ps, eval.eval_with_roots ctx heap = ok ((m, roots), h) ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) roots.val ps ∧
        ∀ π, c.RootPlace π ↔ π ∈ ps) ∧
      AnswerEnv ctx h c L m es ∧
      (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧ EvalLaw c (c.prog.bound c.ann L.rows) es := by
  obtain ⟨E, hEl, hE30, hDB, hNum, hCost, hHas, hPC⟩ := reference (hdet c) hrepr hset
  have hSh := shapeCostOk_answer hset hEl.1 hEl.placedIn
  have hSupE := supSum_le hset hrepr hEl.1 hEl.placedIn
  have hmax := usizeMax_of hrepr
  obtain ⟨roots, heap1, psR, hrp, hext, hwf1, hcs1, hlen1, hpsR, hF, hiff⟩ :=
    start_roots hrep hwf hinit hrepr hset
  obtain ⟨m0, hm0, hm0e, hm0x, hm0s⟩ := spec_imp_exists Lemma.Bytes.memo_new_slots_spec
  have henv0 := start_env hrep hwf hrepr hδ hset hext hwf1 hcs1 hlen1 hm0e hm0x hm0s
  have hrun := run_eval_spec hS hC (hdet c) hEl.1 hEl.placedIn hDB hNum hCost hHas hPC hSh hSupE (by omega) henv0 (by omega)
    (roots := alloc.vec.Vec.deref roots) (psR := psR) (by simpa [alloc.vec.Vec.deref] using hF) (fun π h => (hiff π).mpr h)
    (fun π h => hasEntry_idx (hEl.2.1 π (Swept.root ((hiff π).mpr h))))
  obtain ⟨⟨h2, m2⟩, hr, es, hext2, hgrow, henv, hsub, hhas, hcl⟩ := spec_imp_exists hrun
  have hroots : eval.eval_with_roots ctx heap = ok ((m2, roots), h2) := by
    unfold eval.eval_with_roots
    rw [hrp]
    simp [MemoSpec.memo_capacity_eq, hm0, hr]
  have hev : eval.eval ctx heap = ok (m2, h2) := by simp [eval.eval, hroots]
  refine ⟨E, m2, h2, es, ⟨hEl, hE30, hDB, hNum, hCost, hHas, hPC⟩, hev,
    ⟨roots, psR, hroots, placesMono hext2 hF, hiff⟩, henv, hsub,
    henv.2.2.2.2.2.2.1, fun π hπ => hhas π ((hiff π).mp hπ), ?_, hcl⟩
  exact le_trans (entries_le hEl.1 henv.2.2.2.2.2.2.1 hsub) hEl.2.2.1

theorem eval_proof (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) :
    EvalRefines := by
  intro ctx heap c L hrep hwf hinit hrepr hδ hset
  obtain ⟨E, memo, h, es, -, hev, -, henv, -, hlaw⟩ := eval_run hS hC hdet hrep hwf hinit hrepr hδ hset
  have hm := henv.2.2.2.2.2.1
  refine ⟨memo, h, hev, henv.2.1.2.2.1, ⟨es, hm⟩, fun es' hm' => ?_⟩
  rwa [← memoRep_fun hm hm']

/-- The run of `sweep`: the answer of reference, and what the run ends with. An entry adds at most
`2^29 + 2^27 + 2^22 + 28` cells (`RunInv`: `16 + 4 * longest`, its shape and its place on the stack)
and the cost of the supplied value it reads, which add up to `supSum` (at most `2^40`,
`supSum_le`). -/
theorem sweep_run_cells (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} {L : Limits} (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap)
    (hinit : InitialHeap heap) (hrepr : c.Representable) (hδ : c.δ = δRust)
    (hset : Setup c c.ann L) :
    ∃ (E : List Entry) (m2 : eval.outcome.Memo) (h2 : eval.heap.Heap) (es : List Entry),
      (SweepLaw c (c.prog.bound c.ann L.rows) E ∧ E.length ≤ 2 ^ 30 ∧
        (∀ e ∈ E, e.outcome.DimBounded) ∧ NumsFit E ∧ CostOk c E ∧
        PlacesInProgram c E ∧ PlaceCostOk c E) ∧
      eval.sweep ctx heap = ok (m2, h2) ∧ HeapExtends heap h2 ∧
      h2.cells.val.length ≤ 2 ^ 40 + 2 ^ 32 + 1 + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es.length +
        supSum c es + E.length * E.length ∧
      AnswerEnv ctx h2 c L m2 es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧ ClaimedSwept c es ∧
      ∀ π, Swept c (Memo.ofEntries es) π → HasEntry es π := by
  obtain ⟨E, hEl, hE30, hDB, hNum, hCost, hHas, hPC⟩ := reference (hdet c) hrepr hset
  have hSh := shapeCostOk_answer hset hEl.1 hEl.placedIn
  have hSupE := supSum_le hset hrepr hEl.1 hEl.placedIn
  have hmax := usizeMax_of hrepr
  obtain ⟨roots, heap1, psR, hrp, hext, hwf1, hcs1, hlen1, hpsR, hF, hiff⟩ :=
    start_roots hrep hwf hinit hrepr hset
  obtain ⟨m0, hm0, hm0e, hm0x, hm0s⟩ := spec_imp_exists Lemma.Bytes.memo_new_slots_spec
  have henv0 := start_env hrep hwf hrepr hδ hset hext hwf1 hcs1 hlen1 hm0e hm0x hm0s
  have hEE : E.length * E.length ≤ 2 ^ 60 := by
    calc E.length * E.length ≤ 2 ^ 30 * 2 ^ 30 := Nat.mul_le_mul hE30 hE30
      _ = 2 ^ 60 := by norm_num
  have hrun := run_sweep_spec hS hC (hdet c) hEl.1 hEl.placedIn hEl.2.1 hDB hNum hCost hHas hPC hSh hSupE (by omega) hE30
    (sweptValSpec_proof ctx c E) (instDefined_answer hset) henv0
    (roots := alloc.vec.Vec.deref roots) (psR := psR) (by omega)
    (by simpa [alloc.vec.Vec.deref] using hF) (fun π h => (hiff π).mpr h)
    (fun π h => (hiff π).mp h)
    (fun π h => hasEntry_idx (hEl.2.1 π (Swept.root ((hiff π).mpr h)))) (by omega)
  obtain ⟨⟨h2, m2⟩, hr, es, hext2, hgrow, henv, hsub, hcl, hhas⟩ := spec_imp_exists hrun
  have hev : eval.sweep ctx heap = ok (m2, h2) := by
    unfold eval.sweep
    rw [hrp]
    simp [MemoSpec.memo_capacity_eq, hm0, hr]
  exact ⟨E, m2, h2, es, ⟨hEl, hE30, hDB, hNum, hCost, hHas, hPC⟩, hev, HeapSpec.heapExtends_trans hext hext2,
    (by
      have : h2.cells.val.length ≤ heap1.cells.val.length +
          (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es.length + supSum c es + E.length * E.length := hgrow
      omega), henv, hsub, hcl, hhas⟩

/-- The run of `sweep`, with the bound on the cells that it had for `longest = 2^30 - 1`. -/
theorem sweep_run (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} {L : Limits} (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap)
    (hinit : InitialHeap heap) (hrepr : c.Representable) (hδ : c.δ = δRust)
    (hset : Setup c c.ann L) :
    ∃ (E : List Entry) (m2 : eval.outcome.Memo) (h2 : eval.heap.Heap) (es : List Entry),
      (SweepLaw c (c.prog.bound c.ann L.rows) E ∧ E.length ≤ 2 ^ 30 ∧
        (∀ e ∈ E, e.outcome.DimBounded) ∧ NumsFit E ∧ CostOk c E ∧
        PlacesInProgram c E ∧ PlaceCostOk c E) ∧
      eval.sweep ctx heap = ok (m2, h2) ∧ HeapExtends heap h2 ∧
      h2.cells.val.length ≤ 2 ^ 40 + 2 ^ 32 + 1 + (2 ^ 32 + 2 ^ 24 + 16 + 2 ^ 31) * es.length +
        E.length * E.length ∧
      AnswerEnv ctx h2 c L m2 es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧ ClaimedSwept c es ∧
      ∀ π, Swept c (Memo.ofEntries es) π → HasEntry es π := by
  obtain ⟨E, m2, h2, es, hE, hev, hext, hgrow, rest⟩ :=
    sweep_run_cells hS hC hdet hrep hwf hinit hrepr hδ hset
  have hS2 := supSum_le_mul hE.2.2.2.2.2.2 rest.2.1
  exact ⟨E, m2, h2, es, hE, hev, hext, by omega, rest⟩

theorem sweep_proof (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) :
    SweepRefines := by
  intro ctx heap c L hrep hwf hinit hrepr hδ hset
  obtain ⟨E, m2, h2, es, ⟨hEl, hE30, hDB, hNum, hCost, hHas, hPC⟩, hev, hext, hgrow, henv, hsub, hcl, hhas⟩ :=
    sweep_run hS hC hdet hrep hwf hinit hrepr hδ hset
  rw [hev]
  have hwfr : WfHeap ctx.program.exprs.nodes.val h2 := henv.2.1.2.2.1
  refine ⟨m2, h2, rfl, hwfr, ⟨es, henv.2.2.2.2.2.1⟩, ?_⟩
  intro es' hes'
  have := memoRep_fun henv.2.2.2.2.2.1 hes'
  subst this
  refine ⟨henv.2.2.2.2.2.2.1, hhas, ?_, hcl⟩
  have h1 := entries_le hEl.1 henv.2.2.2.2.2.2.1 hsub
  have h2 := hEl.2.2.1
  omega

/-- The run of `total`: the answer of reference, and what the run ends with. An entry adds at most
`2^29 + 2^27 + 2^22 + 28` cells (`RunInv`: `16 + 4 * longest`, its shape and its place on the stack)
and the cost of the supplied value it reads, which add up to `supSum` (at most `2^40`,
`supSum_le`). -/
theorem total_run_cells (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} {L : Limits} (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap)
    (hinit : InitialHeap heap) (hrepr : c.Representable) (hδ : c.δ = δRust)
    (hset : Setup c c.ann L) :
    ∃ (E : List Entry) (m2 : eval.outcome.Memo) (h2 : eval.heap.Heap) (es : List Entry),
      (TotalLaw c (c.prog.bound c.ann L.rows) E ∧ E.length ≤ 2 ^ 30 ∧
        (∀ e ∈ E, e.outcome.DimBounded) ∧ NumsFit E ∧ CostOk c E ∧
        PlacesInProgram c E ∧ PlaceCostOk c E) ∧
      eval.total ctx heap = ok (m2, h2) ∧ HeapExtends heap h2 ∧
      h2.cells.val.length ≤ 2 ^ 40 + 2 ^ 32 + 1 + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es.length +
        supSum c es + 3 * E.length + 2 * (E.length * E.length) ∧
      AnswerEnv ctx h2 c L m2 es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧ ClaimedPlaced c es ∧
      ∀ π, PlacedIn c es π → HasEntry es π := by
  obtain ⟨E, hEl, hE30, hDB, hNum, hCost, hHas, hPC⟩ := reference_total (hdet c) hrepr hset
  have hSh := shapeCostOk_answer hset hEl.1 hEl.placedIn
  have hSupE := supSum_le hset hrepr hEl.1 hEl.placedIn
  have hmax := usizeMax_of hrepr
  obtain ⟨roots, heap1, psR, hrp, hext, hwf1, hcs1, hlen1, hpsR, hF, hiff⟩ :=
    start_roots hrep hwf hinit hrepr hset
  obtain ⟨m0, hm0, hm0e, hm0x, hm0s⟩ := spec_imp_exists Lemma.Bytes.memo_new_slots_spec
  have henv0 := start_env hrep hwf hrepr hδ hset hext hwf1 hcs1 hlen1 hm0e hm0x hm0s
  have hEE : E.length * E.length ≤ 2 ^ 60 := by
    calc E.length * E.length ≤ 2 ^ 30 * 2 ^ 30 := Nat.mul_le_mul hE30 hE30
      _ = 2 ^ 60 := by norm_num
  have hrun := run_total_spec hS hC (hdet c) hEl.1 hEl.placedIn hEl.cover hDB hNum hCost hHas hPC hSh hSupE
    (by omega) (instDefined_placed hset) henv0
    (roots := alloc.vec.Vec.deref roots) (psR := psR) (by omega)
    (by simpa [alloc.vec.Vec.deref] using hF) (fun π h => (hiff π).mpr h)
    (fun π h => (hiff π).mp h) (by omega)
  obtain ⟨⟨h2, m2⟩, hr, es, hext2, hgrow, henv, hsub, hcl, hhas⟩ := spec_imp_exists hrun
  have hev : eval.total ctx heap = ok (m2, h2) := by
    unfold eval.total
    rw [hrp]
    simp [MemoSpec.memo_capacity_eq, hm0, hr]
  exact ⟨E, m2, h2, es, ⟨hEl, hE30, hDB, hNum, hCost, hHas, hPC⟩, hev,
    HeapSpec.heapExtends_trans hext hext2,
    (by
      have : h2.cells.val.length ≤ heap1.cells.val.length +
          (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es.length + supSum c es + 3 * E.length +
            2 * (E.length * E.length) := hgrow
      omega), henv, hsub, hcl, hhas⟩

/-- The run of `total`, with the bound on the cells that it had for `longest = 2^30 - 1`. -/
theorem total_run (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} {L : Limits} (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap)
    (hinit : InitialHeap heap) (hrepr : c.Representable) (hδ : c.δ = δRust)
    (hset : Setup c c.ann L) :
    ∃ (E : List Entry) (m2 : eval.outcome.Memo) (h2 : eval.heap.Heap) (es : List Entry),
      (TotalLaw c (c.prog.bound c.ann L.rows) E ∧ E.length ≤ 2 ^ 30 ∧
        (∀ e ∈ E, e.outcome.DimBounded) ∧ NumsFit E ∧ CostOk c E ∧
        PlacesInProgram c E ∧ PlaceCostOk c E) ∧
      eval.total ctx heap = ok (m2, h2) ∧ HeapExtends heap h2 ∧
      h2.cells.val.length ≤ 2 ^ 40 + 2 ^ 32 + 1 + (2 ^ 32 + 2 ^ 24 + 16 + 2 ^ 31) * es.length +
        3 * E.length + 2 * (E.length * E.length) ∧
      AnswerEnv ctx h2 c L m2 es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧ ClaimedPlaced c es ∧
      ∀ π, PlacedIn c es π → HasEntry es π := by
  obtain ⟨E, m2, h2, es, hE, hev, hext, hgrow, rest⟩ :=
    total_run_cells hS hC hdet hrep hwf hinit hrepr hδ hset
  have hS2 := supSum_le_mul hE.2.2.2.2.2.2 rest.2.1
  exact ⟨E, m2, h2, es, hE, hev, hext, by omega, rest⟩

theorem total_proof (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) :
    TotalRefines := by
  intro ctx heap c L hrep hwf hinit hrepr hδ hset
  obtain ⟨E, m2, h2, es, ⟨hEl, hE30, hDB, hNum, hCost, hHas, hPC⟩, hev, hext, hgrow, henv,
    hsub, hcl, hhas⟩ := total_run hS hC hdet hrep hwf hinit hrepr hδ hset
  rw [hev]
  have hwfr : WfHeap ctx.program.exprs.nodes.val h2 := henv.2.1.2.2.1
  refine ⟨m2, h2, rfl, hwfr, ⟨es, henv.2.2.2.2.2.1⟩, ?_⟩
  intro es' hes'
  have := memoRep_fun henv.2.2.2.2.2.1 hes'
  subst this
  have hA := henv.2.2.2.2.2.2.1
  refine totalLaw_of_cover hA hcl hhas ?_
  have h1 := entries_le hEl.1 hA hsub
  have h2 := hEl.2.2.1
  omega

end Lemma.Machine
