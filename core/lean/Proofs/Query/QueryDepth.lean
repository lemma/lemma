module
public import Proofs.Plan.BoundSum
public import Proofs.Plan.BoundFramesAll
public import Proofs.Plan.ReportsShared
public import Proofs.Plan.OccDef
public import Proofs.Reasons.TypingDecisions

/-! Part C11 of goal 5: **`eval::depth_limit`**, the depth of the world of `query` and `must`: the
bound of the program (`plan::bound_of`, `Program.bound`), which the plan keeps within `longest`
(`Planned.hlimit`), so the assert of `depth_limit` holds and the cast keeps the value. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryTop

open Lemma.Link Lemma.Ir

/-- **`plan::bound_of`** is the bound of the program, capped at `planCap`. -/
theorem bound_of_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : PlanInputs rp ra P A) (rows : Usize) (hrows : rows.val < nameLimit) :
    ∃ b, plan.bound_of rp ra rows = ok b ∧ b.val = Nat.min (P.bound A rows.val) planCap := by
  have hL : LimitsRep { steps := 0#usize, rows } ⟨0, rows.val⟩ :=
    ⟨⟨rfl, by unfold nameLimit; norm_num⟩, ⟨rfl, hrows⟩⟩
  obtain ⟨sh, hsh, hshr⟩ := shared_new_spec rp ra P A ⟨0, rows.val⟩ _ hin hL
    Produce.definitionOccurrences_proof tyDec_facts Decide.framesOfAll_proof
  obtain ⟨b, hb, hbv⟩ := Decide.programBound_proof rp ra P A (alloc.vec.Vec.deref sh.occs)
    (alloc.vec.Vec.deref sh.frames) rows.val hin (by simpa using occsRep_zipIdx hshr.occs)
    (by simpa using hshr.frames)
  refine ⟨b, ?_, hbv⟩
  unfold plan.bound_of
  rw [hsh, bind_ok]
  exact hb

/-- **`eval::depth_limit`**: the bound of the program, when it is within `longest`. -/
theorem depth_limit_spec {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (hin : PlanInputs ctx.program ctx.annotations P A) (rows : Usize) (hrows : rows.val < nameLimit)
    (hl : P.bound A rows.val ≤ longest) :
    eval.depth_limit ctx rows ⦃ i => i.val = P.bound A rows.val ⦄ := by
  obtain ⟨b, hb, hbv⟩ := bound_of_spec hin rows hrows
  have hcap : longest < planCap := by unfold longest planCap; norm_num
  have hbv' : b.val = P.bound A rows.val := by rw [hbv]; exact Nat.min_eq_left (le_trans hl hcap.le)
  have hcastL : (UScalar.cast .U128 plan.bound.LONGEST).val = longest := by
    rw [cast_usize_u128]
    simp [plan.bound.LONGEST, longest]
  have hle : ¬ (b > UScalar.cast .U128 plan.bound.LONGEST) := by
    show ¬ (b.val > (UScalar.cast .U128 plan.bound.LONGEST).val)
    rw [hcastL, hbv']
    omega
  unfold eval.depth_limit
  rw [hb, bind_ok]
  simp only [lift, bind_ok, massert, hle, ite_true, not_false_eq_true]
  rw [spec_ok]
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  · exact hbv'
  · have h2 : 32 ≤ UScalarTy.Usize.numBits := by
      cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
    have h3 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) h2
    have h4 : b.val < 2 ^ 32 := by rw [hbv']; unfold longest at hl; omega
    omega

end Lemma.Link.QueryTop
