module
public import Proofs.Encode.IntakeBounds
public import Proofs.Encode.Numbers

/-! `intake` and `IntakeRefines`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

open Classical in
theorem intake_spec {nodes : List ir.program.Node} (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) {P : Program} {A : Annotations}
    (hca : CtxAgree ctx P A) {req : Key → Option ReqVal}
    (hr : RequestRep heap ctx.request req)
    (rows : Usize) :
    eval.intake ctx heap rows ⦃ r => r.2 = heap ∧ (r.1 = true ↔
      AllGood P A heap ctx.request req ∧
        (∑ t ∈ (Finset.range ctx.request.entries.val.length).filter
          (FirstEntry ctx.request.entries.val), entWt ctx.request t) ≤ rows.val) ⦄ := by
  unfold eval.intake eval.intake.intake
  refine spec_bind (intake_loop_spec ctx.program ctx.annotations ctx.tables ctx.request.values
    ctx.request.entries ctx.request.first heap hw hca hr) ?_
  rintro ⟨h1, ok1, total⟩ ⟨rfl, hT, hF⟩
  simp only [] at hT hF ⊢
  cases ok1 with
  | false =>
    show (ok (false, h1) : Result (Bool × eval.heap.Heap)) ⦃ _ ⦄
    simp only [spec_ok]
    exact ⟨trivial, fun h => by simp at h, fun ⟨hall, _⟩ => (hF rfl hall).elim⟩
  | true =>
    obtain ⟨hall, hsum⟩ := hT rfl
    have hc := cast_usize_u128' rows
    simp only [lift, Std.bind_ok]
    show (ok (decide (total ≤ UScalar.cast .U128 rows), h1) : Result (Bool × eval.heap.Heap)) ⦃ _ ⦄
    simp only [spec_ok]
    refine ⟨trivial, ?_⟩
    constructor
    · intro h
      refine ⟨hall, ?_⟩
      have : total ≤ UScalar.cast .U128 rows := by simpa using h
      rw [← hsum]
      have h2 : total.val ≤ (UScalar.cast .U128 rows).val := this
      omega
    · rintro ⟨_, hle⟩
      rw [← hsum] at hle
      simp only [decide_eq_true_eq]
      show total.val ≤ (UScalar.cast .U128 rows).val
      omega

/-- `intake` accepts exactly the requests that the Lean accepts, for a planned program. -/
theorem intake_preserves {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {rows : Usize} {L : Limits} (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap)
    (hN : rows.val = L.rows) (hplan : Planned c.prog c.ann L) :
    ∃ b, eval.intake ctx heap rows = .ok (b, heap) ∧ (b = true ↔ c.Intake L.rows) := by
  obtain ⟨hprog, hann, hreq⟩ := hrep
  obtain ⟨hwp, hwa, hwh, hwr, hwt⟩ := hwf
  have hca : CtxAgree ctx c.prog c.ann :=
    ⟨hprog, hwt, hplan.haccepted.hshaped, hplan.haccepted.hscope.1, Encode.partsBelow_of_wf hwp.1⟩
  obtain ⟨⟨b, heap'⟩, heq, hb, hpost⟩ := spec_imp_exists (intake_spec ctx heap hwh hca hreq rows)
  change heap' = heap at hb
  subst heap'
  refine ⟨b, heq, ?_⟩
  rw [hpost]
  rw [hN]
  rw [intake_iff hwh hreq L.rows]
  rfl

theorem intake_of_plan {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {rl : plan.reports.Limits} {L : Limits} (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap)
    (hlim : LimitsRep rl L) (hplan : Planned c.prog c.ann L) :
    ∃ b heap', eval.intake ctx heap rl.rows = .ok (b, heap') ∧ (b = true ↔ c.Intake L.rows) := by
  obtain ⟨b,call,result⟩ := intake_preserves hrep hwf hlim.2.1 hplan
  exact ⟨b,heap,call,result⟩

theorem intakeRefines : IntakeRefines :=
  fun _ _ _ _ _ hrep hwf _ hlim _ hplan => intake_of_plan hrep hwf hlim hplan

end Lemma.Link.Encode
