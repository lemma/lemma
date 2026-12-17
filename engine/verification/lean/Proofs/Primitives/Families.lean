module
public import Proofs.Primitives.Dimensions

/-! The functions of `engine/src/core/primitives.rs` that make a result from the exact and the
approximate functions of `engine/src/core/math`: each gives what `Specification.Ir.Primitives` says. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

theorem made_spec (k : primitives.Kind) {q : math.rationals.Rational}
    (d : alloc.vec.Vec (Usize × I64)) (hq : Rational.Valid q) (hd : DimShape d.val) :
    primitives.made k q d ⦃ r =>
      r.Rep (some (.ok (Ir.make (k.toSc (Rational.toQ q)) (dimOf d.val)))) ⦄ := by
  cases k <;> simp [primitives.made, primitives.Applied.Rep, primitives.Operand.Ok, primitives.Operand.toValue, primitives.Sc.Valid, primitives.Sc.IsNum,
    primitives.Sc.toIr, primitives.Kind.toSc, hq, hd, Ir.make, DimShape.nil]

theorem holds_spec (b : Bool) : primitives.holds b ⦃ r => r.Rep (some (.ok (.bool b))) ⦄ := by
  simp [primitives.holds, primitives.Applied.Rep, primitives.Operand.Ok, primitives.Operand.toValue, primitives.Sc.Valid, primitives.Sc.IsNum,
    primitives.Sc.toIr, Ir.make, DimShape.nil]

theorem plain_spec {q : math.rationals.Rational} (hq : Rational.Valid q) :
    primitives.plain q ⦃ r => r.Rep (some (.ok (.num (Rational.toQ q)))) ⦄ := by
  have := made_spec .Num (alloc.vec.Vec.new (Usize × I64)) hq (by simpa using DimShape.nil)
  simpa [primitives.plain, primitives.Kind.toSc, Ir.make, dimOf] using this

/-- A result of exact arithmetic. The dimension is none only where the specification has a value
beyond the bound, so a result that fits is excluded. -/
theorem exact_spec (k : primitives.Kind) (d : Option (alloc.vec.Vec (Usize × I64)))
    (x : math.rationals.Exact) {q : ℚ} (hx : Exact.Is q x) (D : Ir.Dimension)
    (hd : ∀ dv, d = some dv → DimShape dv.val ∧ dimOf dv.val = D) (hn : d = none → ¬ Ir.Fits q) :
    primitives.exact k d x ⦃ r => r.Rep (some (Ir.exact k.toSc D q)) ⦄ := by
  cases x with
  | TooLarge =>
    have h : ¬ Ir.Fits q := hx
    simp [primitives.exact, Ir.exact, h, primitives.Applied.Rep, primitives.Cause.Rep]
  | Value r =>
    obtain ⟨hr, hrq, hf⟩ := hx
    cases d with
    | none => exact absurd hf (hn rfl)
    | some dv =>
      obtain ⟨hs, hD⟩ := hd dv rfl
      have h := made_spec k dv hr hs
      subst hrq hD
      simp only [primitives.exact, Ir.exact, hf, ite_true]
      exact h

theorem quotient_spec (k : primitives.Kind) (d : Option (alloc.vec.Vec (Usize × I64)))
    {a b : math.rationals.Rational} (ha : Rational.Valid a) (hb : Rational.Valid b)
    (D : Ir.Dimension) (hd : ∀ dv, d = some dv → DimShape dv.val ∧ dimOf dv.val = D)
    (hn : d = none → ¬ Ir.Fits (Rational.toQ a / Rational.toQ b)) :
    primitives.quotient k d a b ⦃ r =>
      r.Rep (some (Ir.divided k.toSc D (Rational.toQ a / Rational.toQ b) (Rational.toQ b))) ⦄ := by
  obtain ⟨z, hz, hzb⟩ := rationals_is_zero_ok hb.wf
  simp only [primitives.quotient, hz]
  by_cases h0 : Rational.toQ b = 0
  · have : z = true := hzb.mpr h0
    subst this
    simp [primitives.by_zero, Ir.divided, h0, primitives.Applied.Rep, primitives.Cause.Rep]
  · have : z = false := by
      cases z
      · rfl
      · exact absurd (hzb.mp rfl) h0
    subst this
    obtain ⟨e, he, hx⟩ := rationals_divide_ok ha hb h0
    simp only [he, Bool.false_eq_true, ite_false, bind_ok]
    rw [divided_eq _ _ h0]
    exact exact_spec k d e hx D hd hn

theorem remainder_spec {a b : math.rationals.Rational} (ha : Rational.Valid a)
    (hb : Rational.Valid b) :
    primitives.remainder a b ⦃ r =>
      r.Rep (some (Ir.divided .num 0 (Rational.toQ a - Rational.toQ b *
        ⌊Rational.toQ a / Rational.toQ b⌋) (Rational.toQ b))) ⦄ := by
  obtain ⟨z, hz, hzb⟩ := rationals_is_zero_ok hb.wf
  simp only [primitives.remainder, hz, bind_ok]
  by_cases h0 : Rational.toQ b = 0
  · have : z = true := hzb.mpr h0
    subst this
    simp [primitives.by_zero, Ir.divided, h0, primitives.Applied.Rep, primitives.Cause.Rep]
  · have : z = false := by
      cases z
      · rfl
      · exact absurd (hzb.mp rfl) h0
    subst this
    obtain ⟨e, he, hx⟩ := rationals_modulo_ok ha hb h0
    simp only [he, Bool.false_eq_true, ite_false, bind_ok]
    rw [divided_eq _ _ h0]
    exact exact_spec .Num (some (alloc.vec.Vec.new (Usize × I64))) e hx 0
      (fun dv h => by cases h; exact ⟨DimShape.nil, rfl⟩) (fun h => by cases h)

/-- The cause of a step that is not greater than zero carries the step. -/
theorem step_fault_spec (k : primitives.Kind) (d : Slice (Usize × I64)) {step : math.rationals.Rational}
    (hs : Rational.Valid step) (hd : DimShape d.val) (hbd : DimBound d.val)
    (hk : k = .Ratio → d.val = []) :
    (do
      let dimension ←
        match k with
        | primitives.Kind.Num => primitives.copied d
        | primitives.Kind.Ratio => ok (alloc.vec.Vec.new (Usize × I64))
      let r ← math.rationals.Rational.Insts.CoreCloneClone.clone step
      let s ← primitives.scalar k r
      ok (primitives.Applied.Fault (primitives.Cause.StepNotPositive { sc := s, dimension })))
    ⦃ r => r.Rep (some (.error (.stepNotPositive (Ir.make (k.toSc (Rational.toQ step))
      (dimOf d.val))))) ⦄ := by
  cases k with
  | Num =>
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (copied_spec d)
    simp only [hv, rational_clone_eq, bind_ok, primitives.scalar]
    simp [primitives.Applied.Rep, primitives.Cause.Rep, primitives.Operand.Valid,
      primitives.Operand.Ok, primitives.Operand.toValue, primitives.Sc.Valid, primitives.Sc.IsNum,
      primitives.Sc.toIr, primitives.Kind.toSc, hs, hvv, hd, hbd]
  | Ratio =>
    have h0 := hk rfl
    simp only [rational_clone_eq, bind_ok, primitives.scalar]
    simp [primitives.Applied.Rep, primitives.Cause.Rep, primitives.Operand.Valid,
      primitives.Operand.Ok, primitives.Operand.toValue, primitives.Sc.Valid, primitives.Sc.IsNum,
      primitives.Sc.toIr, primitives.Kind.toSc, hs, h0, DimShape.nil, DimBound.nil, Ir.make]

/-- A multiple of a step. The dimension of a ratio is empty, and that of a number is bounded for
the cause to carry it. -/
theorem stepped_spec (k : primitives.Kind) (d : Slice (Usize × I64))
    (rounding : primitives.Rounding) {a step : math.rationals.Rational} (ha : Rational.Valid a)
    (hs : Rational.Valid step) (hd : DimShape d.val) (hbd : DimBound d.val)
    (hk : k = .Ratio → d.val = []) :
    primitives.stepped k d rounding a step ⦃ r =>
      r.Rep (some (Ir.stepped k.toSc (dimOf d.val) rounding.toFn (Rational.toQ a)
        (Rational.toQ step))) ⦄ := by
  obtain ⟨z, hz, hzb⟩ := rationals_is_zero_ok hs.wf
  obtain ⟨ng, hng, hngb⟩ := rationals_is_negative_ok hs.wf
  simp only [primitives.stepped, hz, hng, bind_ok]
  by_cases h0 : 0 < Rational.toQ step
  · have hz' : z = false := by
      cases z
      · rfl
      · exact absurd (hzb.mp rfl) h0.ne'
    have hng' : ng = false := by
      cases ng
      · rfl
      · exact absurd (hngb.mp rfl) h0.not_gt
    subst hz' hng'
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (copied_spec d)
    rw [stepped_eq _ _ _ h0]
    have key : ∀ e, Exact.Is (rounding.toFn (Rational.toQ a / Rational.toQ step) *
        Rational.toQ step) e → (do primitives.exact k (some v) e : Result _) ⦃ r =>
        r.Rep (some (Ir.exact k.toSc (dimOf d.val) (rounding.toFn
          (Rational.toQ a / Rational.toQ step) * Rational.toQ step))) ⦄ := by
      intro e he
      simpa using exact_spec k (some v) e he (dimOf d.val)
        (fun dv h => by cases h; rw [hvv]; exact ⟨hd, rfl⟩) (fun h => by cases h)
    cases rounding with
    | Nearest =>
      obtain ⟨e, he, hx⟩ := rationals_round_ok ha hs h0
      simp only [he, hv, Bool.false_eq_true, ite_false, bind_ok]
      exact key e hx
    | Down =>
      obtain ⟨e, he, hx⟩ := rationals_floor_ok ha hs h0
      simp only [he, hv, Bool.false_eq_true, ite_false, bind_ok]
      exact key e hx
    | Up =>
      obtain ⟨e, he, hx⟩ := rationals_ceiling_ok ha hs h0
      simp only [he, hv, Bool.false_eq_true, ite_false, bind_ok]
      exact key e hx
  · have hle : Rational.toQ step ≤ 0 := not_lt.mp h0
    have hf : Ir.stepped k.toSc (dimOf d.val) rounding.toFn (Rational.toQ a) (Rational.toQ step) =
        .error (.stepNotPositive (Ir.make (k.toSc (Rational.toQ step)) (dimOf d.val))) := by
      unfold Ir.stepped
      rw [ite_eq_right h0]
    rw [hf]
    by_cases hz0 : z = true
    · simp only [hz0, ite_true]
      exact step_fault_spec k d hs hd hbd hk
    · have hng0 : ng = true := by
        have : Rational.toQ step ≠ 0 := fun h => hz0 (hzb.mpr h)
        exact hngb.mpr (lt_of_le_of_ne hle this)
      subst hng0
      simp only [hz0, ite_true]
      exact step_fault_spec k d hs hd hbd hk

theorem approximated_spec (k : primitives.Kind) (x : math.approximate.Approximation)
    (hx : ∀ v, x = .Value v → Rational.Valid v) :
    primitives.approximated k x ⦃ r => r.Rep (some (Approximation.res k.toSc x)) ⦄ := by
  cases x with
  | Value v =>
    have hv := hx v rfl
    rw [Approximation.res_value _ hv]
    have := made_spec k (q := v) (alloc.vec.Vec.new (Usize × I64)) hv DimShape.nil
    simpa [primitives.approximated, dimOf] using this
  | TooLarge =>
    simp [primitives.approximated, Approximation.res, primitives.Applied.Rep,
      primitives.Cause.Rep]
  | OutsideDomain =>
    simp [primitives.approximated, Approximation.res, primitives.Applied.Rep,
      primitives.Cause.Rep]
  | DivisionByZero =>
    simp [primitives.approximated, primitives.by_zero, Approximation.res,
      primitives.Applied.Rep, primitives.Cause.Rep]
  | NotDecided =>
    simp [primitives.approximated, Approximation.res, primitives.Applied.Rep,
      primitives.Cause.Rep]

theorem holds_of {b : Bool} {P : Prop} [Decidable P] (h : b = decide P) :
    primitives.holds b ⦃ r => r.Rep (some (Ir.holds P)) ⦄ := by
  subst h
  exact holds_spec _

theorem compared_spec (op : ir.syntax.Op) {o : math.orders.Order} {α : Type} [LinearOrder α] {a b : α} (h : OrderOf a b o) :
    primitives.compared op o ⦃ r => r.Rep
      (match op with
        | .Lt => some (Ir.holds (a < b))
        | .Le => some (Ir.holds (a ≤ b))
        | .Gt => some (Ir.holds (b < a))
        | .Ge => some (Ir.holds (b ≤ a))
        | .Is => some (Ir.holds (a = b))
        | _ => none) ⦄ := by
  cases op <;> cases o <;>
    simp only [OrderOf] at h <;>
    simp [primitives.compared, math.orders.is_less, math.orders.is_greater, primitives.is_equal,
      primitives.Applied.Rep] <;>
    exact holds_of (by
      simp; order)

/-- A value of a dimension with an exponent beyond the bound is not bounded. -/
theorem bound_contra {l : List (Usize × I64)} (hd : DimShape l) (m : ℤ) (q : ℚ)
    {p : Usize × I64} (hp : p ∈ l) (hbig : 2 ^ 40 < (m * p.2.val).natAbs)
    (hb : ValueBounded (Ir.make (.num q) (m • dimOf l))) : False := by
  have h1 : (m • dimOf l) p.1.val = m * p.2.val := by simp [dimOf_mem hd hp]
  simp only [Ir.make] at hb
  by_cases h0 : m • dimOf l = 0
  · rw [h0] at h1
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h1
    rw [← h1] at hbig
    simp at hbig
  · rw [ite_eq_right h0] at hb
    have := hb p.1.val
    rw [h1] at this
    omega

/-- The tail of a power of an amount: a whole exponent, the multiple of the dimension and the
exact power. -/
theorem powered_tail {a n : math.rationals.Rational} (ha : Rational.Valid a)
    (hn : Rational.Valid n) {d : Slice (Usize × I64)} (hd : DimShape d.val)
    (hempty : d.val ≠ []) {m : ℤ} (hm : Rational.toQ n = m)
    (hz : Rational.toQ a ≠ 0 ∨ 0 ≤ m)
    (hb : ∀ v, Ir.exact .num (m • dimOf d.val) (Rational.toQ a ^ m) = .ok v → ValueBounded v) :
    (do
      let o ← primitives.small_integer n
      let scaled ←
        match o with
        | none => ok none
        | some m => primitives.dimension_scaled d m
      let e ← math.rationals.power a n
      primitives.exact primitives.Kind.Num scaled e) ⦃ r =>
      r.Rep (some (Ir.exact .num (m • dimOf d.val) (Rational.toQ a ^ m))) ⦄ := by
  obtain ⟨o, ho, hos⟩ := spec_imp_exists (small_integer_spec hn.wf hm)
  obtain ⟨e, he, hx⟩ := rationals_power_ok ha hn hm hz
  have contra : ∀ p ∈ d.val, 2 ^ 40 < (m * p.2.val).natAbs → ¬ Ir.Fits (Rational.toQ a ^ m) :=
    fun p hp hbig hf => bound_contra hd m _ hp hbig
      (hb _ (by unfold Ir.exact; rw [ite_eq_left hf]))
  rcases hos with ⟨x, rfl, hxv⟩ | ⟨rfl, hrange⟩
  · obtain ⟨sc, hsc, hscs⟩ := spec_imp_exists (dimension_scaled_spec hd x)
    simp only [ho, hsc, he, bind_ok]
    rcases hscs with ⟨out, rfl, hs, hdo⟩ | ⟨rfl, p, hp, hbig⟩
    · exact exact_spec .Num (some out) e hx _
        (fun dv h => by cases h; exact ⟨hs, by rw [hdo, hxv]⟩) (fun h => by cases h)
    · exact exact_spec .Num none e hx _ (fun dv h => by cases h)
        (fun _ => contra p hp (by rwa [hxv] at hbig))
  · simp only [ho, bind_ok, he]
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hempty
    have hp0 : p.2.val ≠ 0 := hd.2 p hp
    have hbig : 2 ^ 40 < (m * p.2.val).natAbs := by
      rw [Int.natAbs_mul]
      have h1 : 1 ≤ p.2.val.natAbs := Int.natAbs_pos.mpr hp0
      have h2 : 2 ^ 63 ≤ m.natAbs := by omega
      calc 2 ^ 40 < 2 ^ 63 := by norm_num
        _ ≤ m.natAbs := h2
        _ = m.natAbs * 1 := (mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    exact exact_spec .Num none e hx _ (fun dv h => by cases h) (fun _ => contra p hp hbig)

/-- A power of a number. The result is bounded where it is a value, which excludes the exponents
that leave `i64`. -/
theorem powered_spec {a n : math.rationals.Rational} (ha : Rational.Valid a)
    (hn : Rational.Valid n) (d : Slice (Usize × I64)) (hd : DimShape d.val)
    (hb : ∀ v, Ir.powered δRust (Rational.toQ a) (dimOf d.val) (Rational.toQ n) = some (.ok v) →
      ValueBounded v) :
    primitives.powered a d n ⦃ r =>
      r.Rep (Ir.powered δRust (Rational.toQ a) (dimOf d.val) (Rational.toQ n)) ⦄ := by
  by_cases hempty : d.val = []
  · have hD : dimOf d.val = 0 := by rw [hempty]; rfl
    obtain ⟨r, hr, hv, hres⟩ := approximate_power_ok ha hn
    have hlen : d.length = 0 := by simp [Slice.length, hempty]
    simp only [primitives.powered, core.slice.Slice.is_empty, hlen, decide_true, ite_true, bind_ok,
      hr]
    have := approximated_spec .Num r hv
    unfold Ir.powered
    rw [ite_eq_left hD]
    have e := hres .num
    simpa [primitives.Kind.toSc, e] using this
  · have hD : dimOf d.val ≠ 0 := fun h => hempty ((dimOf_eq_zero_iff hd).mp h)
    have hlen : ¬ d.length = 0 := by simpa [Slice.length] using hempty
    obtain ⟨zi, hzi, hzib⟩ := rationals_is_integer_ok hn.wf
    simp only [primitives.powered, core.slice.Slice.is_empty, decide_eq_true_eq, hlen, ite_false,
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
      simp only [hza, bind_ok, ↓reduceIte, eq_self]
      by_cases hz0 : Rational.toQ a = 0
      · have : za = true := hzab.mpr hz0
        subst this
        obtain ⟨ng, hng, hngb⟩ := rationals_is_negative_ok hn.wf
        simp only [hng, bind_ok, ↓reduceIte, eq_self]
        by_cases hneg : m < 0
        · have : ng = true := hngb.mpr (by rw [hm]; exact_mod_cast hneg)
          subst this
          simp [hz0, hneg, primitives.by_zero, primitives.Applied.Rep, primitives.Cause.Rep]
        · have : ng = false := by
            cases ng
            · rfl
            · have := hngb.mp rfl
              rw [hm] at this
              exact absurd (by exact_mod_cast this) hneg
          subst this
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_right (fun h => hneg h.2)]
          exact powered_tail ha hn hd hempty hm (Or.inr (not_lt.mp hneg))
            (hb' (fun h => hneg h.2))
      · have : za = false := by
          cases za
          · rfl
          · exact absurd (hzab.mp rfl) hz0
        subst this
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_right (fun h => hz0 h.1)]
        exact powered_tail ha hn hd hempty hm (Or.inl hz0) (hb' (fun h => hz0 h.1))
    · have hzi' : zi = false := by
        cases zi
        · rfl
        · exact absurd (hzib.mp rfl) hint
      subst hzi'
      have hpow : Ir.powered δRust (Rational.toQ a) (dimOf d.val) (Rational.toQ n) = none := by
        unfold Ir.powered
        rw [ite_eq_right hD, dite_eq_right (fun ⟨m, hm⟩ => hint ⟨m, hm.symm⟩)]
      rw [hpow]
      simp [primitives.Applied.Rep]

end Lemma.Proofs
