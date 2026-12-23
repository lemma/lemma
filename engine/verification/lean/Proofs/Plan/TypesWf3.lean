module
public import Proofs.Plan.TypesWf2

/-! The loop of `ty_wf` over the parts of a key. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Tt_ty_wf_loop (program : ir.program.Program) (ps : alloc.vec.Vec ir.syntax.KeyPart)
    (W : ir.syntax.KeyPart → Prop)
    (hW : ∀ kp ∈ ps.val, plan.types.key_part_wf program kp ⦃ b => b = true ↔ W kp ⦄)
    (ok1 : Bool) :
    plan.types.ty_wf_loop program ps ok1 0#usize ⦃ r => r = true ↔
      (ok1 = true ∧ ∀ k (hk : k < ps.val.length),
        W ps.val[k]) ⦄ := by
  unfold plan.types.ty_wf_loop plan.types.ty_wf_loop.body
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => ps.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ ps.val.length ∧
      (q.1 = true ↔ (ok1 = true ∧ ∀ k (hk : k < q.2.val) (hk' : k < ps.val.length),
        W ps.val[k])))
  · rintro ⟨ok2, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    split_ifs with hok hl
    · have hs : i.val < ps.val.length := by simpa using hl
      step as ⟨kp, hkp⟩
      have hkpm : kp ∈ ps.val := by rw [hkp]; exact List.getElem_mem hs
      step with hW kp hkpm as ⟨ok3, hok3⟩
      step as ⟨i2, hi2⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi2]
      constructor
      · intro h4
        refine ⟨(h.mp hok).1, fun k hk hk' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · exact (h.mp hok).2 k hlt hk'
        · subst heq
          rw [← hkp]
          exact hok3.mp h4
      · rintro ⟨h4, h5⟩
        have := h5 i.val (by omega) hs
        rw [← hkp] at this
        exact hok3.mpr this
    · simp only [spec_ok]
      have : i.val = ps.val.length := by have := hl; simp at this; omega
      rw [this] at h
      constructor
      · intro hx
        obtain ⟨h1, h2⟩ := h.mp hok |> fun h' => h'
        exact ⟨h1, fun k hk => h2 k hk hk⟩
      · rintro ⟨h1, h2⟩
        exact h.mpr ⟨h1, fun k _ hk' => h2 k hk'⟩
    · simp only [spec_ok]
      constructor
      · intro hx; exact absurd hx hok
      · rintro ⟨h1, h2⟩
        exfalso; apply hok
        exact h.mpr ⟨h1, fun k _ hk' => h2 k hk'⟩
  · refine ⟨by simp, ?_⟩
    simp

end Lemma.Link
