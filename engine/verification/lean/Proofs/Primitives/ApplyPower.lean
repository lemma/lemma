module
public import Proofs.Primitives.PrimitiveStorage

/-! A dimensionless base uses the approximation protocol. A dimensioned base
requires a whole exponent and scales its dimension before exact exponentiation. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Ir.Execution

namespace Lemma.Proofs

/-- A power of a number. The result is bounded where it is a value, which excludes the exponents
that leave `i64`. -/
theorem powered_spec {width : Nat} {a n : math.rationals.Rational} (ha : Rational.Valid a)
    (hn : Rational.Valid n) (d : Slice (Usize × I64)) (hd : DimShape d.val)
    (size : d.val.length ≤ width)
    (hb : ∀ v, Ir.powered δRust (Rational.toQ a) (dimOf d.val) (Rational.toQ n) = some (.ok v) →
      ValueBounded v) :
    PrimitiveSpec False width (fun limbs dims state => primitives.try_powered limbs dims state a d n)
      (Ir.powered δRust (Rational.toQ a) (dimOf d.val) (Rational.toQ n)) := by
  by_cases hempty : d.val = []
  · have hD : dimOf d.val = 0 := by rw [hempty]; rfl
    obtain ⟨r, hr, hv, hres⟩ := approximate_power_ok ha hn
    have hlen : d.length = 0 := by simp [Slice.length, hempty]
    obtain ⟨out,finish,rep⟩ := spec_imp_exists (approximated_spec .Num r hv)
    unfold Ir.powered
    rw [ite_eq_left hD,hres]
    apply PrimitiveSpec.approximation (by simp) (Approximate.power_checked ha hn) hr rep
    · intro M limbs dims state t grant
      simp [primitives.try_powered,core.slice.Slice.is_empty,hlen,grant,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,finish]
    · intro M limbs dims state t reason denied
      simp [primitives.try_powered,core.slice.Slice.is_empty,hlen,denied,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  · have hD : dimOf d.val ≠ 0 := fun h => hempty ((dimOf_eq_zero_iff hd).mp h)
    have hlen : ¬ d.length = 0 := by simpa [Slice.length] using hempty
    obtain ⟨zi, hzi, hzib⟩ := rationals_is_integer_ok hn.wf
    simp only [primitives.try_powered, core.slice.Slice.is_empty, decide_eq_true_eq, hlen, ite_false,
      bind_ok, hzi]
    by_cases hint : ∃ m : ℤ, Rational.toQ n = m
    · obtain ⟨m, hm⟩ := hint
      have hzi' : zi = true := hzib.mpr ⟨m, hm⟩
      subst hzi'
      have hpow : Ir.powered δRust (Rational.toQ a) (dimOf d.val) (Rational.toQ n) =
          if Rational.toQ a = 0 ∧ m < 0 then some (.error .divisionByZero)
          else some (Ir.exact .num (m • dimOf d.val) (Rational.toQ a ^ m)) := by
        have hch : ∀ h : ∃ m' : ℤ, (m' : ℚ) = Rational.toQ n, h.choose = m :=
          fun h => Int.cast_injective (α := ℚ) (h.choose_spec.trans hm)
        unfold Ir.powered
        rw [ite_eq_right hD, dite_eq_left_of_eq_true (eq_true ⟨m, hm.symm⟩)]
        simp only [hch]
      rw [hpow]
      have hb' : ¬ (Rational.toQ a = 0 ∧ m < 0) →
          ∀ v, Ir.exact .num (m • dimOf d.val) (Rational.toQ a ^ m) = .ok v → ValueBounded v :=
        fun hnz v hv => hb v (by rw [hpow, ite_eq_right hnz]; exact congrArg some hv)
      obtain ⟨za, hza, hzab⟩ := rationals_is_zero_ok ha.wf
      obtain ⟨ng, hng, hngb⟩ := rationals_is_negative_ok hn.wf
      by_cases bad : Rational.toQ a = 0 ∧ m < 0
      · have : za = true := hzab.mpr bad.1
        have neg : ng = true := hngb.mpr (by rw [hm]; exact_mod_cast bad.2)
        rw [ite_eq_left bad]
        apply PrimitiveSpec.immediate (out := .Fault .DivisionByZero) (meaning := some (.error .divisionByZero)) trivial
        intro M limbs dims state
        simp [hza,hng,this,neg,primitives.by_zero]
      rw [ite_eq_right bad]
      have safe : za = true → ng = false := by
        intro h
        cases ng
        · rfl
        · have lt := hngb.mp rfl
          rw [hm] at lt
          exact (bad ⟨hzab.mp h,by exact_mod_cast lt⟩).elim
      have hz : Rational.toQ a ≠ 0 ∨ 0 ≤ m := by
        by_cases z : Rational.toQ a = 0
        · exact .inr (not_lt.mp fun lt => bad ⟨z,lt⟩)
        · exact .inl z
      obtain ⟨o, ho, hos⟩ := spec_imp_exists (small_integer_spec hn.wf hm)
      obtain ⟨e,ev,ex,writes,call⟩ := power_checked ha hn hm hz
      have hx := exactly_is ex
      have contra : ∀ p ∈ d.val, 2 ^ 40 < (m * p.2.val).natAbs → ¬ Ir.Fits (Rational.toQ a ^ m) :=
        fun p hp hbig hf => bound_contra hd m _ hp hbig
          (hb' bad _ (by unfold Ir.exact; rw [ite_eq_left hf]))
      simp only [hza, hng, bind_ok, ↓reduceIte, eq_self]
      rcases hos with ⟨x, rfl, hxv⟩ | ⟨rfl, hrange⟩
      · obtain ⟨sc, meaning,copy⟩ := dimension_scaled_checked hd x
        have shape : ∀ dv, sc = some dv → DimShape dv.val ∧ dimOf dv.val = m • dimOf d.val := by
          intro dv h
          rcases meaning with ⟨out,rfl,hs,hdo,_⟩ | ⟨rfl,_⟩
          · cases h
            exact ⟨hs, by rw [hdo,hxv]⟩
          · cases h
        have overflow : sc = none → ¬ Ir.Fits (Rational.toQ a ^ m) := by
          intro h
          rcases meaning with ⟨out,rfl,_⟩ | ⟨rfl,p,hp,hbig⟩
          · cases h
          · exact contra p hp (by rwa [hxv] at hbig)
        obtain ⟨out,finish,rep⟩ := spec_imp_exists (exact_spec .Num sc e hx _ shape overflow)
        apply PrimitiveSpec.operation (cost := fun stride => scaleDimension stride d.val.length x.val ++ ev)
          rep (fun stride => .power (by simp) size (by rw [hxv]; exact writes))
        intro M trace limbs dims state prior stride numbers dimensions live
        rw [← List.append_assoc]
        apply (copy dimensions live).thenCall
        · intro t grant here
          apply (call numbers here).map
          · intro u done
            cases za <;> simp [safe,ho,grant,done,finish,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
          · intro u reason denied
            cases za <;> simp [safe,ho,grant,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
        · intro t reason denied
          cases za <;> simp [safe,ho,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hempty
        have hp0 : p.2.val ≠ 0 := hd.2 p hp
        have hbig : 2 ^ 40 < (m * p.2.val).natAbs := by
          rw [Int.natAbs_mul]
          have h1 : 1 ≤ p.2.val.natAbs := Int.natAbs_pos.mpr hp0
          have h2 : 2 ^ 63 ≤ m.natAbs := by omega
          calc 2 ^ 40 < 2 ^ 63 := by norm_num
            _ ≤ m.natAbs := h2
            _ = m.natAbs * 1 := (mul_one _).symm
            _ ≤ _ := Nat.mul_le_mul_left _ h1
        obtain ⟨out,finish,rep⟩ := spec_imp_exists (exact_spec .Num none e hx _
          (fun dv h => by cases h) (fun _ => contra p hp hbig))
        apply PrimitiveSpec.operation (cost := fun _ => ev) rep
        · intro stride
          simpa [scaleDimension,freshEvents] using (OperationWrites.power (ordinary := False)
            (stride := stride) (n := 0) (exponent := m) (by simp) (Nat.zero_le width) writes)
        intro M trace limbs dims state prior stride numbers dimensions live
        apply (call numbers live).map
        · intro t grant
          cases za <;> simp [safe,ho,grant,finish,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        · intro t reason denied
          cases za <;> simp [safe,ho,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · have hzi' : zi = false := by
        cases zi
        · rfl
        · exact absurd (hzib.mp rfl) hint
      subst hzi'
      have hpow : Ir.powered δRust (Rational.toQ a) (dimOf d.val) (Rational.toQ n) = none := by
        unfold Ir.powered
        rw [ite_eq_right hD, dite_eq_right (fun ⟨m, hm⟩ => hint ⟨m, hm.symm⟩)]
      rw [hpow]
      simp only [Bool.false_eq_true,↓reduceIte]
      exact PrimitiveSpec.undefined

end Lemma.Proofs
