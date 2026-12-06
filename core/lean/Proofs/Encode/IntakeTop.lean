module
public import Proofs.Encode.IntakeBounds

/-! `intake` and `IntakeRefines`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

open Classical in
theorem intake_spec {nodes : List ir.program.Node} (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) {P : Program} {A : Annotations}
    (hca : CtxAgree ctx P A) {req : Key → Option ReqVal}
    (hr : RequestRep heap ctx.request req) (hplat : Usize.max = 2 ^ 64 - 1)
    (rows : Usize) :
    eval.intake ctx heap rows ⦃ r => r.2 = heap ∧ (r.1 = true ↔
      AllGood P A heap ctx.request req ∧
        (∑ t ∈ (Finset.range ctx.request.entries.val.length).filter
          (FirstEntry ctx.request.entries.val), entWt ctx.request t) ≤ rows.val) ⦄ := by
  unfold eval.intake eval.intake.intake
  refine spec_bind (intake_loop_spec ctx.program ctx.annotations ctx.tables ctx.request.values
    ctx.request.entries ctx.request.first heap hw hca hr hplat) ?_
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

theorem usize_max_64 (hp : Platform64) : Usize.max = 2 ^ 64 - 1 := by
  have h : System.Platform.numBits = 64 := hp
  have h2 : UScalarTy.Usize.numBits = 64 := h
  simp [Usize.max, Usize.numBits, h2]

/-- `intake` accepts exactly the requests that the Lean accepts, for a planned program. -/
theorem intakeRefines : IntakeRefines := by
  intro ctx heap c rl L hrep hwf hrepr hlim hL hplan
  obtain ⟨hprog, hann, hreq⟩ := hrep
  obtain ⟨hwp, hwa, hwh, hwr, hwt⟩ := hwf
  have hplat := usize_max_64 hrepr.1.1
  have hca : CtxAgree ctx c.prog c.ann :=
    ⟨hprog, hwt, hplan.haccepted.hshaped, hplan.haccepted.hscope.1, Encode.partsBelow_of_wf hwp.1⟩
  obtain ⟨⟨b, heap'⟩, heq, hb, hpost⟩ := spec_imp_exists (intake_spec ctx heap hwh hca hreq hplat rl.rows)
  refine ⟨b, heap', heq, ?_⟩
  rw [hpost]
  have hN : rl.rows.val = L.rows := hlim.2.1
  rw [hN]
  rw [intake_iff hwh hreq L.rows]
  rfl

end Lemma.Link.Encode
