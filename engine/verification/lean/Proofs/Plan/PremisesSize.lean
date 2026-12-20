module
public import Proofs.Plan.PremisesAssemble
public import Proofs.Math.Rationals

/-! `size_ok`: `Program.SizeOk`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

theorem PremNumber_inv {nodes : List ir.program.Node} {i : Nat} {q : ℚ}
    (h : ExprRep nodes i (.number q)) :
    ∃ r, nodes[i]? = some (ir.program.Node.Number r) ∧ Rational.Wf r ∧ Rational.toQ r = q := by
  cases h; simp_all

theorem PremLiteralPositive_spec {rp : ir.program.Program} (e : Usize) (x : Expr)
    (he : ExprRep rp.exprs.nodes.val e.val x) :
    plan.premises.literal_positive rp e ⦃ r => r = true ↔ ∀ q, x = .number q → 0 < q ⦄ := by
  obtain ⟨n0, hn0⟩ := Lemma.Link.ExprRep.node he
  have hnb := (PremIndex_of_getElem? hn0).1
  unfold plan.premises.literal_positive
  step as ⟨n, hn⟩
  have hn' : n = n0 := by rw [hn]; exact (PremIndex_of_getElem? hn0).2
  subst hn'
  cases n with
  | Number a =>
    obtain ⟨hx, hv⟩ : x = .number (Rational.toQ a) ∧ Rational.Wf a := by
      cases he <;> simp_all
    step with is_zero_rational_spec hv as ⟨b, hb⟩
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte, spec_ok]
      constructor
      · intro hh; exact absurd hh (by simp)
      · intro hh
        have := hh _ hx
        have h0 : Rational.value a = 0 := hb.mp hbt
        have : (0 : ℚ) < Rational.toQ a := this
        exact absurd h0 (ne_of_gt this)
    · have hbf : b = false := Bool.eq_false_iff.mpr hbt
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      step with is_negative_spec hv as ⟨b1, hb1⟩
      constructor
      · intro hh q hq
        rw [hx] at hq
        simp only [Expr.number.injEq] at hq
        subst hq
        have hne : Rational.value a ≠ 0 := fun h => hbt (hb.mpr h)
        have hnn : ¬ Rational.value a < 0 := fun h => by
          have := hb1.mpr h; simp [this] at hh
        exact lt_of_le_of_ne (not_lt.mp hnn) (Ne.symm hne)
      · intro hh
        have hpos : (0 : ℚ) < Rational.toQ a := hh _ hx
        have : ¬ b1 = true := fun h => absurd (hb1.mp h) (not_lt.mpr hpos.le)
        simpa using this
  | _ =>
    simp only [spec_ok]
    refine ⟨fun _ q hq => ?_, fun _ => trivial⟩
    subst hq
    obtain ⟨r, hr, _⟩ := PremNumber_inv he
    rw [hn0] at hr
    simp at hr


theorem PremReadsLoop_spec (rp : ir.program.Program) (occ : alloc.vec.Vec plan.occurrences.Occurrence)
    (hocc : ∀ (k : Nat) (o : plan.occurrences.Occurrence), occ.val[k]? = some o →
      ∃ n, rp.exprs.nodes.val[o.expr.val]? = some n) :
    plan.premises.reads_no_given_loop rp.exprs rp.definitions rp.measures rp.root occ true 0#usize ⦃ r =>
      r = true ↔ ∀ (k : Nat) (o : plan.occurrences.Occurrence), occ.val[k]? = some o →
        ¬ PremGivenAt rp o.expr.val ⦄ := by
  unfold plan.premises.reads_no_given_loop plan.premises.reads_no_given_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => occ.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ occ.val.length ∧ (q.1 = true ↔ ∀ (k : Nat)
      (o : plan.occurrences.Occurrence), k < q.2.val → occ.val[k]? = some o →
        ¬ PremGivenAt rp o.expr.val))
  · rintro ⟨ok1, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    by_cases hok : ok1 = true
    · simp only [hok, ↓reduceIte]
      by_cases hlt : i < alloc.vec.Vec.len occ
      · have hs : i.val < occ.val.length := hlt
        simp only [hlt, ↓reduceIte]
        step as ⟨o, ho⟩
        have hoo : occ.val[i.val]? = some o := by rw [ho, List.getElem?_eq_getElem hs]
        obtain ⟨n, hn⟩ := hocc _ o hoo
        step with PremIsGiven_spec rp o.expr n hn as ⟨b, hb⟩
        have hgiven : b = true ↔ PremGivenAt rp o.expr.val := by
          rw [hb]
          constructor
          · rintro ⟨u, f, rfl⟩; exact ⟨u, f, hn⟩
          · rintro ⟨u, f, h1⟩
            rw [hn] at h1
            exact ⟨u, f, Option.some.inj h1⟩
        have hok' := h.mp hok
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi']
        constructor
        · intro hh k o' hk hk'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt' | heq
          · exact hok' k o' hlt' hk'
          · subst heq
            rw [hoo] at hk'
            have := Option.some.inj hk'
            subst this
            intro hg
            have := hgiven.mpr hg
            simp [this] at hh
        · intro hh
          have : ¬ b = true := fun hb' => hh i.val o (by omega) hoo (hgiven.mp hb')
          simpa using this
      · simp only [hlt, ↓reduceIte, spec_ok]
        have : i.val = occ.val.length := by
          have : ¬ i.val < occ.val.length := hlt
          omega
        constructor
        · intro _ k o hk
          exact h.mp hok k o (by have := (PremIndex_of_getElem? hk).1; omega) hk
        · intro _; trivial
    · have hokf : ok1 = false := Bool.eq_false_iff.mpr hok
      simp only [hokf, Bool.false_eq_true, ↓reduceIte, spec_ok]
      constructor
      · intro hh; exact absurd hh (by simp)
      · intro hh
        apply absurd _ hok
        rw [h]
        intro k o hk hk'
        exact hh k o hk'
  · refine ⟨by simp, by simp, ?_⟩
    simp

end Lemma.Link
