module
public import Proofs.F1.ScaleProduct
public import Proofs.Steps.PureOutcomes

@[expose] public section

open Aeneas Aeneas.Std Result WP ControlFlow

namespace Lemma.Proofs

/-- Only the final amount gets a dimension. Every intermediate result
can be passed back into the same arithmetic operation. -/
structure ScaleInput (x : primitives.Operand) (s : Ir.Sc) : Prop where
  valid : x.Valid
  empty : x.dimension.val = []
  scalar : x.sc.toIr = s
  exactValue : ∃ a, Ir.ScaleRep s a

def ScaleAnswer : eval.units.Scale → Ir.ScaleResult → Prop
  | .Value x, .ok s => ScaleInput x s
  | .Failed op c, .error (o,e) => op.toIr = o ∧ c.Rep e ∧ ∀ v, e ≠ .stepNotPositive v
  | _, _ => False

theorem scalar_input {q : math.rationals.Rational} (hq : Rational.Valid q) :
    eval.units.scalar q ⦃ r => ScaleInput r (.num (Rational.toQ q)) ⦄ := by
  simp only [eval.units.scalar, spec_ok]
  exact ⟨⟨⟨hq, by simp [DimShape], fun _ => rfl⟩, by simp [DimBound]⟩, rfl, rfl,
    ⟨_, .num _⟩⟩

theorem scale_binary {x y : primitives.Operand} {s t : Ir.Sc}
    (hx : ScaleInput x s) (hy : ScaleInput y t) (op : ir.syntax.Op)
    (hop : op = .Mul ∨ op = .Div ∧ s = .num 1) :
    eval.units.scale_op op x y ⦃ r => ScaleAnswer r (Ir.scaleOp op.toIr s t) ⦄ := by
  obtain ⟨vx,ex,rfl,a,rx⟩ := hx
  obtain ⟨vy,ey,rfl,b,ry⟩ := hy
  have ox := primitives.Operand.view_toValue vx.1
  have oy := primitives.Operand.view_toValue vy.1
  unfold primitives.Operand.view at ox oy
  rw [ex] at ox
  rw [ey] at oy
  have hd : Ir.resultDim op.toIr (dimOf []) (dimOf []) = 0 := by
    rcases hop with rfl | ⟨rfl,_⟩ <;> simp [Ir.resultDim,ir.syntax.Op.toIr,dimOf]
  have he : Ir.Op.apply δRust op.toIr [x.toValue,y.toValue] =
      some (Ir.ScaleResult.result 0 (Ir.scaleOp op.toIr x.sc.toIr y.sc.toIr)) := by
    rw [← hd]
    rcases hop with rfl | ⟨rfl,h⟩
    · exact Ir.scaleOp_apply _ rx ry ox oy
    · rw [h] at ox ⊢
      exact Ir.scaleOp_reciprocal _ ry ox oy
  have hb : ∀ v, Ir.Op.apply δRust op.toIr [x.toValue,y.toValue] = some (.ok v) →
      ValueBounded v := by
    intro v h
    rw [he] at h
    cases e : Ir.scaleOp op.toIr x.sc.toIr y.sc.toIr <;> rw [e] at h
    · cases h
    · rename_i z
      cases h
      cases z <;> simp [Ir.make,ValueBounded]
  have hs := scale_op_spec op x y vx vy (by rw [ex,ey]; scalar_tac) rx ry hop hb
  rw [ex,ey,hd] at hs
  refine spec_mono hs ?_
  intro r hr
  cases e : Ir.scaleOp op.toIr x.sc.toIr y.sc.toIr with
  | error err =>
    obtain ⟨o,c⟩ := err
    rw [e] at hr
    cases r with
    | Value => exact False.elim hr
    | Failed k f =>
      obtain ⟨rfl,h⟩ := hr
      unfold Ir.scaleOp at e
      split at e
      · split at e
        · cases e; exact ⟨rfl,h,by simp⟩
        · dsimp only at e
          generalize (if k.toIr = Ir.Op.div then _ else _) = q at e
          split at e <;> cases e
          exact ⟨rfl,h,by simp⟩
      · split at e <;> try split at e
        all_goals cases e
        all_goals exact ⟨rfl,h,by simp⟩
  | ok z =>
    rw [e] at hr
    have hz := Ir.scaleOp_value (op := op.toIr)
      (by rcases hop with rfl | ⟨rfl,_⟩; exact .inl rfl; exact .inr rfl) rx ry e
    cases r with
    | Failed => exact False.elim hr.2
    | Value w =>
      obtain ⟨hw,eq⟩ := hr
      have hv := primitives.Operand.view_toValue hw.1
      rw [← eq] at hv
      have vz : Ir.view (Ir.make z 0) = some (z,0) := by cases z <;> simp [Ir.make,Ir.view]
      rw [vz,Option.some.injEq,primitives.Operand.view,Prod.mk.injEq] at hv
      exact ⟨hw,(dimOf_eq_zero_iff hw.1.2.1).mp hv.2.symm,hv.1.symm,⟨_,hz⟩⟩

theorem scale_loop {acc factor : primitives.Operand} {s t : Ir.Sc}
    (ha : ScaleInput acc s) (hf : ScaleInput factor t) (k : I64) :
    eval.units.scale_power_loop0 acc factor k ⦃ r =>
      ScaleAnswer r (Ir.scalePow s t k.val.natAbs) ⦄ := by
  let target := Ir.scalePow s t k.val.natAbs
  unfold eval.units.scale_power_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : primitives.Operand × primitives.Operand × I64) => q.2.2.val.natAbs)
    (inv := fun q => ∃ a f, ScaleInput q.1 a ∧ ScaleInput q.2.1 f ∧
      Ir.scalePow a f q.2.2.val.natAbs = target)
  · rintro ⟨x,y,n⟩ ⟨a,f,hx,hy,h⟩
    simp only at hx hy h ⊢
    unfold eval.units.scale_power_loop0.body
    rw [Ir.scalePow] at h
    by_cases hn : n = 0#i64
    · subst n
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,spec_ok]
      have ht : Except.ok a = target := by simpa using h
      change ScaleAnswer (.Value x) target
      rw [← ht]
      exact hx
    have nz : n.val.natAbs ≠ 0 := by scalar_tac
    obtain ⟨r,hr,er⟩ := spec_imp_exists (IScalar.rem_spec n (y := 2#i64) (by scalar_tac))
    obtain ⟨d,hd,ed⟩ := IScalar.div_spec (x := n) (y := 2#i64) (by scalar_tac) (by scalar_tac)
    have half : d.val.natAbs = n.val.natAbs / 2 := by rw [ed,Int.natAbs_tdiv]; rfl
    have odd : r = 0#i64 ↔ n.val.natAbs % 2 = 0 := by
      rw [← show r.val.natAbs = n.val.natAbs % 2 by rw [er,Int.natAbs_tmod]; rfl]
      scalar_tac
    simp only [bne_iff_ne,ne_eq,hn,not_false_eq_true,↓reduceIte,hr,bind_ok]
    simp only [nz,↓reduceIte] at h
    have decrease : d.val.natAbs < n.val.natAbs := by omega
    have advance (u : primitives.Operand) (b : Ir.Sc) (hu : ScaleInput u b)
        (next : (if n.val.natAbs / 2 = 0 then Except.ok b else
          Ir.scaleOp .mul f f >>= fun g => Ir.scalePow b g (n.val.natAbs / 2)) = target) :
        (do
          let i ← n / 2#i64
          if ¬ i = 0#i64 then
            let z ← eval.units.scale_op .Mul y y
            match z with
            | .Value w => ok (cont (u,w,i))
            | .Failed _ _ => ok (done z)
          else ok (cont (u,y,i))) ⦃ r => match r with
            | done w => ScaleAnswer w target
            | cont v => (∃ j g, ScaleInput v.1 j ∧ ScaleInput v.2.1 g ∧
                Ir.scalePow j g v.2.2.val.natAbs = target) ∧ v.2.2.val.natAbs < n.val.natAbs ⦄ := by
      simp only [hd,bind_ok]
      by_cases last : d = 0#i64
      · have zero : d.val.natAbs = 0 := by scalar_tac
        rw [ite_eq_left (half.symm.trans zero)] at next
        simp only [last,not_true_eq_false,↓reduceIte,spec_ok]
        refine ⟨⟨b,f,hu,hy,?_⟩,by simpa [last] using decrease⟩
        rw [Ir.scalePow]
        simpa using next
      simp only [last,not_false_eq_true,↓reduceIte]
      have ne : n.val.natAbs / 2 ≠ 0 := by rw [← half]; scalar_tac
      rw [ite_eq_right ne] at next
      step with scale_binary hy hy .Mul (.inl rfl) as ⟨z,hz⟩
      change ScaleAnswer z (Ir.scaleOp .mul f f) at hz
      cases eq : Ir.scaleOp .mul f f with
      | error err =>
        rw [eq] at hz next
        cases z with
        | Value => exact False.elim hz
        | Failed => simp only [spec_ok,← next]; exact hz
      | ok g =>
        rw [eq] at hz next
        cases z with
        | Failed => exact False.elim hz
        | Value w =>
          simp only [spec_ok]
          exact ⟨⟨b,g,hu,hz,by rw [half]; exact next⟩,decrease⟩
    by_cases even : r = 0#i64
    · rw [ite_eq_left (odd.mp even)] at h
      rw [ite_eq_right (not_not.mpr even)]
      refine spec_mono (advance x a hx h) ?_
      intro r hr; cases r <;> exact hr
    rw [ite_eq_right (mt odd.mpr even)] at h
    rw [ite_eq_left even]
    step with scale_binary hx hy .Mul (.inl rfl) as ⟨z,hz⟩
    change ScaleAnswer z (Ir.scaleOp .mul a f) at hz
    cases eq : Ir.scaleOp .mul a f with
    | error err =>
      rw [eq] at hz h
      cases z with
      | Value => exact False.elim hz
      | Failed =>
        simp only [spec_ok]
        change ScaleAnswer _ target
        rw [← h]
        exact hz
    | ok b =>
      rw [eq] at hz h
      cases z with
      | Failed => exact False.elim hz
      | Value w =>
        refine spec_mono (advance w b hz h) ?_
        intro r hr; cases r <;> exact hr
  · exact ⟨s,t,ha,hf,rfl⟩

theorem scale_power_spec {acc factor : primitives.Operand} {s t : Ir.Sc}
    (ha : ScaleInput acc s) (hf : ScaleInput factor t) (k : I64) :
    eval.units.scale_power acc factor k ⦃ r => ScaleAnswer r (Ir.scalePower s t k.val) ⦄ := by
  unfold eval.units.scale_power Ir.scalePower
  by_cases neg : k < 0#i64
  · have hn : k.val < 0 := by scalar_tac
    obtain ⟨q,one,hq,vq⟩ := rationals_one_ok
    simp only [neg,hn,↓reduceIte,one,bind_ok]
    step with scalar_input hq as ⟨u,hu⟩
    rw [vq] at hu
    step with scale_binary hu hf .Div (.inr ⟨rfl,rfl⟩) as ⟨z,hz⟩
    change ScaleAnswer z (Ir.scaleOp .div (.num 1) t) at hz
    cases e : Ir.scaleOp .div (.num 1) t with
    | error err =>
      rw [e] at hz
      cases z with
      | Value => exact False.elim hz
      | Failed => simp only [spec_ok]; exact hz
    | ok b =>
      rw [e] at hz
      cases z with
      | Value v => exact scale_loop ha hz k
      | Failed => exact False.elim hz
  · have hn : ¬ k.val < 0 := by scalar_tac
    simp only [neg,hn,↓reduceIte]
    exact scale_loop ha hf k

end Lemma.Proofs
