module
public import Proofs.Plan.PremisesOpen

/-! One pass of the rule `row` over the matrix of open members (`open_pass`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

theorem PremIte (b k : Bool) :
    (if b = true then (ok true : Result Bool) else ok k) = ok (b || k) := by
  cases b <;> simp

theorem PremPassInner_spec (rp : ir.program.Program) (hw : PremWf rp) (Inv : Nat → Nat → Prop)
    (hcl : ∀ d i target, Inv d i → PremRowsAt rp d i = some target → ∀ t, PremGv rp target t →
      Inv target t)
    (o0 : List (alloc.vec.Vec Bool)) (cur : Slice (alloc.vec.Vec Bool)) (ch : Bool) (d : Usize)
    (rd : ir.program.Definition) (hrd : rp.definitions.val[d.val]? = some rd)
    (hP : PremPass rp Inv o0 cur.val ch) :
    plan.premises.open_pass_loop0_loop0 rp.exprs rp.definitions rp.measures rp.root cur ch d
      0#usize ⦃ r => PremPass rp Inv o0 r.1.val r.2 ∧
        (r.2 = false → ∀ i, i < rd.members.val.length → PremCl rp o0 d.val i) ∧
        (ch = true → r.2 = true) ⦄ := by
  unfold plan.premises.open_pass_loop0_loop0 plan.premises.open_pass_loop0_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : Slice (alloc.vec.Vec Bool) × Bool × Usize) =>
      rd.members.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ rd.members.val.length ∧ PremPass rp Inv o0 q.1.val q.2.1 ∧
      (q.2.1 = false → ∀ i, i < q.2.2.val → PremCl rp o0 d.val i) ∧ (ch = true → q.2.1 = true))
  · rintro ⟨c, k, m⟩ ⟨hm, hPc, hcls, hchk⟩
    simp only at hm hPc hcls hchk ⊢
    have hdb : d.val < rp.definitions.length := by
      simpa [alloc.vec.Vec.length] using (PremIndex_of_getElem? hrd).1
    step as ⟨d1, hd1⟩
    have e1 : d1 = rd := by rw [hd1]; exact (PremIndex_of_getElem? hrd).2
    subst e1
    by_cases hlt : m < d1.members.len
    · have hms : m.val < d1.members.val.length := hlt
      obtain ⟨rm, hrm⟩ : ∃ rm, d1.members.val[m.val]? = some rm :=
        ⟨_, List.getElem?_eq_getElem hms⟩
      simp only [hlt, ↓reduceIte]
      obtain ⟨v, hv, hvl⟩ := hPc.1.2 d.val d1 hrd
      step as ⟨v2, hv2⟩
      have hv2' : v2 = v := by rw [hv2]; exact (PremIndex_of_getElem? hv).2
      subst hv2'
      step as ⟨b, hb⟩
      have hbon : b = true ↔ PremOn c.val d.val m.val := by
        constructor
        · intro hbt
          exact ⟨v2, hv, by rw [List.getElem?_eq_getElem (by omega), ← hb]; exact congrArg some hbt⟩
        · rintro ⟨w, hw, hw2⟩
          rw [hv] at hw
          have : w = v2 := (Option.some.inj hw).symm
          subst this
          rw [List.getElem?_eq_getElem (by omega)] at hw2
          rw [hb]; exact Option.some.inj hw2
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        step as ⟨m1, hm1⟩
        have e2 : m1 = rm := by rw [hm1]; exact (PremIndex_of_getElem? hrm).2
        subst e2
        step with PremRowsOf_spec m1.ty as ⟨o, ho⟩
        have hon := hbon.mp hbt
        cases o with
        | none =>
          simp only
          step as ⟨m', hm'⟩
          refine ⟨by scalar_tac, hPc, ?_, hchk, by scalar_tac⟩
          intro hk i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp (hm' ▸ hi) with hlt' | heq
          · exact hcls hk i hlt'
          · subst heq
            intro _ target hrows
            simp [PremRowsAt, hrd, hrm, ho.symm] at hrows
        | some target =>
          simp only
          have hshape := hPc.1
          step with PremOpenTarget_spec rp hw c target hPc.1 as ⟨r, hpost⟩
          obtain ⟨b1, op2⟩ := r
          simp only [PremIte]
          step as ⟨m', hm'⟩
          have hrows : PremRowsAt rp d.val m.val = some target.val := by
            simp [PremRowsAt, hrd, hrm, ho.symm]
          have hpp := PremPass_target hcl hPc hon hrows hpost
          refine ⟨by scalar_tac, ?_, ?_, fun hc => by simp [hchk hc], by scalar_tac⟩
          · cases b1 <;> simpa using hpp
          · intro hk i hi
            have hk' : (b1 || k) = false := by simpa using hk
            have hb1 : b1 = false := (Bool.or_eq_false_iff.mp hk').1
            have hk0 : k = false := (Bool.or_eq_false_iff.mp hk').2
            rcases Nat.lt_succ_iff_lt_or_eq.mp (hm' ▸ hi) with hlt' | heq
            · exact hcls hk0 i hlt'
            · subst heq
              intro hon0 tg htg t hgt
              rw [hrows] at htg
              have : tg = target.val := (Option.some.inj htg).symm
              subst this
              have hfull := hpost.2.2.2.1 t hgt
              have hpp' : PremPass rp Inv o0 op2.val false := by rw [← hk']; exact hpp
              exact PremPass_nochange hpp' _ _ hfull
      · have hbf : b = false := Bool.eq_false_iff.mpr hbt
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        step as ⟨m', hm'⟩
        refine ⟨by omega, hPc, ?_, hchk, by omega⟩
        intro hk i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hm' ▸ hi) with hlt' | heq
        · exact hcls hk i hlt'
        · subst heq
          intro hon0
          exact absurd (hbon.mpr (hPc.2.1 _ _ hon0)) hbt
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : m.val = d1.members.val.length := by
        have : ¬ m.val < d1.members.val.length := hlt
        omega
      exact ⟨hPc, fun hk i hi => hcls hk i (by omega), hchk⟩
  · exact ⟨by simp, hP, fun _ i hi => by simp at hi, id⟩

/-- Every member of every definition below `n` has the rule `row` for `o`. -/
def PremClBelow (rp : ir.program.Program) (o : List (alloc.vec.Vec Bool)) (n : Nat) : Prop :=
  ∀ d, d < n → ∀ rd : ir.program.Definition, rp.definitions.val[d]? = some rd →
    ∀ i, i < rd.members.val.length → PremCl rp o d i

theorem PremOpenPass_spec (rp : ir.program.Program) (hw : PremWf rp) (Inv : Nat → Nat → Prop)
    (hcl : ∀ d i target, Inv d i → PremRowsAt rp d i = some target → ∀ t, PremGv rp target t →
      Inv target t)
    (o : Slice (alloc.vec.Vec Bool)) (hP : PremPass rp Inv o.val o.val false) :
    plan.premises.open_pass rp o ⦃ r => PremPass rp Inv o.val r.2.val r.1 ∧
      (r.1 = false → PremClBelow rp o.val rp.definitions.val.length) ⦄ := by
  unfold plan.premises.open_pass plan.premises.open_pass_loop0 plan.premises.open_pass_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : Slice (alloc.vec.Vec Bool) × Bool × Usize) =>
      rp.definitions.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ rp.definitions.val.length ∧ PremPass rp Inv o.val q.1.val q.2.1 ∧
      (q.2.1 = false → PremClBelow rp o.val q.2.2.val))
  · rintro ⟨c, k, d⟩ ⟨hd, hPc, hcls⟩
    simp only at hd hPc hcls ⊢
    by_cases hlt : d < alloc.vec.Vec.len rp.definitions
    · have hds : d.val < rp.definitions.val.length := hlt
      obtain ⟨rd, hrd⟩ : ∃ rd, rp.definitions.val[d.val]? = some rd :=
        ⟨_, List.getElem?_eq_getElem hds⟩
      simp only [hlt, ↓reduceIte]
      step with PremPassInner_spec rp hw Inv hcl o.val c k d rd hrd hPc as ⟨c', k', hr, hr2, hr3⟩
      step as ⟨d', hd'⟩
      refine ⟨by omega, hr, ?_, by omega⟩
      intro hk n hn rd' hrd' i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp (hd' ▸ hn) with hlt' | heq
      · have hk0 : k = false := by
          by_contra hkt
          have hkt' : k = true := by simpa using hkt
          rw [hr3 hkt'] at hk; exact absurd hk (by simp)
        exact hcls hk0 n hlt' rd' hrd' i hi
      · subst heq
        rw [hrd] at hrd'
        have := Option.some.inj hrd'
        subst this
        exact hr2 hk i hi
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : d.val = rp.definitions.val.length := by
        have : ¬ d.val < rp.definitions.val.length := hlt
        omega
      exact ⟨hPc, fun hk => by rw [← this]; exact hcls hk⟩
  · exact ⟨by simp, hP, fun _ n hn => by simp at hn⟩

end Lemma.Link
