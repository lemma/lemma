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

open Lemma.Link Lemma.Ir.Execution

theorem quotient_checked (k : primitives.Kind) (d : Option (alloc.vec.Vec (Usize × I64)))
    {a b : math.rationals.Rational} (ha : Rational.Valid a) (hb : Rational.Valid b)
    (D : Ir.Dimension) (hd : ∀ dv, d = some dv → DimShape dv.val ∧ dimOf dv.val = D)
    (hn : d = none → ¬ Ir.Fits (Rational.toQ a / Rational.toQ b)) :
    ∃ r : primitives.Applied, ∃ events, r.Rep (some (Ir.divided k.toSc D (Rational.toQ a / Rational.toQ b) (Rational.toQ b))) ∧
      DivisorWrites (Rational.toQ b = 0) ProductWrites events ∧
      LimbResult (fun slot state => primitives.try_quotient slot state k d a b) r events := by
  obtain ⟨z,hz,hzb⟩ := rationals_is_zero_ok hb.wf
  by_cases h0 : Rational.toQ b = 0
  · have zero := hzb.mpr h0
    refine ⟨.Fault .DivisionByZero,[],?_,.zeroValue h0,?_⟩
    · simp [Ir.divided,h0,primitives.Applied.Rep,primitives.Cause.Rep]
    intro M trace slot state prior fresh live
    simp [primitives.try_quotient,hz,zero,primitives.by_zero]
    exact CopyTrace.done _ live
  have nz : ¬ z = true := fun h => h0 (hzb.mp h)
  obtain ⟨e,events,hx,writes,checked⟩ := product_checked ha hb true (fun _ => h0)
  obtain ⟨out,finish,result⟩ := spec_imp_exists
    (exact_spec k d e (exactly_is hx) D hd hn)
  refine ⟨out,events,?_,.compute h0 writes,?_⟩
  · rw [divided_eq _ _ h0]
    exact result
  apply LimbResult.map checked
  · intro M slot u v call
    simp only [primitives.try_quotient,hz,nz,Bool.false_eq_true,↓reduceIte,call,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,finish]
  · intro M slot u v reason denied
    simp [primitives.try_quotient,hz,nz,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem remainder_checked {a b : math.rationals.Rational} (ha : Rational.Valid a)
    (hb : Rational.Valid b) :
    ∃ r : primitives.Applied, ∃ events, r.Rep (some (Ir.divided .num 0 (Rational.toQ a - Rational.toQ b *
        ⌊Rational.toQ a / Rational.toQ b⌋) (Rational.toQ b))) ∧
      DivisorWrites (Rational.toQ b = 0) ModuloWrites events ∧
      LimbResult (fun slot state => primitives.try_remainder slot state a b) r events := by
  obtain ⟨z,hz,hzb⟩ := rationals_is_zero_ok hb.wf
  by_cases h0 : Rational.toQ b = 0
  · have zero := hzb.mpr h0
    refine ⟨.Fault .DivisionByZero,[],?_,.zeroValue h0,?_⟩
    · simp [Ir.divided,h0,primitives.Applied.Rep,primitives.Cause.Rep]
    intro M trace slot state prior fresh live
    simp [primitives.try_remainder,hz,zero,primitives.by_zero]
    exact CopyTrace.done _ live
  have nz : ¬ z = true := fun h => h0 (hzb.mp h)
  obtain ⟨e,events,hx,writes,checked⟩ := modulo_checked ha hb h0
  obtain ⟨out,finish,result⟩ := spec_imp_exists
    (exact_spec .Num (some (alloc.vec.Vec.new (Usize × I64))) e
        (exactly_is hx) 0 (fun dv h => by cases h; exact ⟨DimShape.nil,rfl⟩) (fun h => by cases h))
  refine ⟨out,events,?_,.compute h0 writes,?_⟩
  · rw [divided_eq _ _ h0]
    exact result
  apply LimbResult.map checked
  · intro M slot u v call
    simp only [primitives.try_remainder,hz,nz,Bool.false_eq_true,↓reduceIte,call,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,finish]
  · intro M slot u v reason denied
    simp [primitives.try_remainder,hz,nz,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

abbrev PrimitiveRun := ∀ {M : Type}, plan.premises.TableBuffer M U32 →
  plan.premises.TableBuffer M (Usize × I64) → M → CopyTrace.Call primitives.Applied M

/-- Arithmetic and dimension buffers belong to the same host and see
the effects of each other's earlier requests. -/
def PrimitiveResult (run : PrimitiveRun) (out : primitives.Applied)
    (events : Nat → List Event) : Prop :=
  ∀ {M : Type} {trace : CopyTrace M} {limbs : plan.premises.TableBuffer M U32}
    {dims : plan.premises.TableBuffer M (Usize × I64)} {state : M} {prior : List Event} {stride : Nat},
    trace.Fresh limbs 4 → trace.Fresh dims stride → trace.live state prior →
    trace.Returns (prior ++ events stride) (run limbs dims state) out

theorem PrimitiveResult.direct {run : PrimitiveRun} {out events} (h : PrimitiveResult run out events) :
    run (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer U32)
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer (Usize × I64)) () =
      ok (.Ok out, ()) :=
  CopyTrace.direct_ok (h (prior := []) (CopyTrace.direct_fresh _ 4) (CopyTrace.direct_fresh _ 1) trivial)

theorem stepped_checked (k : primitives.Kind) (d : Slice (Usize × I64))
    (rounding : math.rationals.Rounding) {a step : math.rationals.Rational} (ha : Rational.Valid a)
    (hs : Rational.Valid step) (hd : DimShape d.val) (hbd : DimBound d.val)
    (hk : k = .Ratio → d.val = []) :
    ∃ r : primitives.Applied, ∃ events : Nat → List Event,
      r.Rep (some (Ir.stepped k.toSc (dimOf d.val) rounding.toFn (Rational.toQ a) (Rational.toQ step))) ∧
      (∀ stride, SteppedWrites stride d.val.length (0 < Rational.toQ step)
        (rationalWrites step) (events stride)) ∧
      PrimitiveResult (fun limbs dims state => primitives.try_stepped limbs dims state k d rounding a step)
        r events := by
  obtain ⟨v,hvv,copy⟩ := dimension_copy_checked d
  obtain ⟨z,hz,hzb⟩ := rationals_is_zero_ok hs.wf
  obtain ⟨ng,hng,hngb⟩ := rationals_is_negative_ok hs.wf
  by_cases h0 : 0 < Rational.toQ step
  · have nz : ¬ z = true := fun h => h0.ne' (hzb.mp h)
    have nn : ¬ ng = true := fun h => h0.not_gt (hngb.mp h)
    obtain ⟨e,ev,hx,writes,rounded⟩ := round_to_checked rounding ha hs h0
    have result : Exact.Is (rounding.toFn (Rational.toQ a / Rational.toQ step) * Rational.toQ step) e := by
      cases rounding <;> exact exactly_is hx
    obtain ⟨out,finish,rep⟩ := spec_imp_exists (exact_spec k (some v) e result (dimOf d.val)
      (fun dv h => by cases h; rw [hvv]; exact ⟨hd,rfl⟩) (fun h => by cases h))
    refine ⟨out,fun stride => freshEvents d.val.length stride ++ ev,?_,fun _ => .result h0 writes,?_⟩
    · rw [stepped_eq _ _ _ h0]
      exact rep
    intro M trace limbs dims state prior stride numbers dimensions live
    rw [← List.append_assoc]
    apply (copy dimensions live).thenCall
    · intro t call here
      simp only [primitives.try_stepped,call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        hz,nz,Bool.false_eq_true,↓reduceIte,hng,nn]
      apply (rounded numbers here).map
      · intro u call
        simp only [call,uncurry,bind_ok,finish]
      · intro u reason stop
        simp [stop,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · intro t reason stop
      simp [primitives.try_stepped,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  have cause : ∃ sc, primitives.scalar k step = ok sc := by cases k <;> exact ⟨_,rfl⟩
  obtain ⟨sc,scalar⟩ := cause
  refine ⟨.Fault (.StepNotPositive ⟨sc,v⟩),fun stride => freshEvents d.val.length stride ++ rationalWrites step,
    ?_,fun _ => .invalid h0,?_⟩
  · unfold Ir.stepped
    rw [ite_eq_right h0]
    cases k <;> simp only [primitives.scalar,ok.injEq] at scalar <;> subst sc
    · simp [primitives.Applied.Rep,primitives.Cause.Rep,primitives.Operand.Valid,primitives.Operand.Ok,
        primitives.Operand.toValue,primitives.Sc.Valid,primitives.Sc.IsNum,primitives.Sc.toIr,
        primitives.Kind.toSc,hs,hvv,hd,hbd]
    · have empty := hk rfl
      simp [primitives.Applied.Rep,primitives.Cause.Rep,primitives.Operand.Valid,primitives.Operand.Ok,
        primitives.Operand.toValue,primitives.Sc.Valid,primitives.Sc.IsNum,primitives.Sc.toIr,
        primitives.Kind.toSc,hs,hvv,empty,DimShape.nil,DimBound.nil,Ir.make]
  intro M trace limbs dims state prior stride numbers dimensions live
  rw [← List.append_assoc]
  apply (copy dimensions live).thenCall
  case stop =>
    intro t reason stop
    simp [primitives.try_stepped,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  intro t call here
  simp only [primitives.try_stepped,call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,hz,hng]
  have invalid : z = true ∨ ng = true :=
    (le_iff_eq_or_lt.mp (not_lt.mp h0)).imp hzb.mpr hngb.mpr
  apply (rational_copy_checked step numbers here).map
  · intro u grant
    rcases invalid with bad | bad <;> simp [bad,grant,uncurry,scalar]
  · intro u reason stop
    rcases invalid with bad | bad <;>
      simp [bad,stop,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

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

theorem compared_spec (op : ir.syntax.Op) {o : math.orders.Order} {a b : ℚ} (h : OrderOf a b o) :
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
      simp; linarith)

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

end Lemma.Proofs
