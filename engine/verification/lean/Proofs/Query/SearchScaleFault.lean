module
public import Proofs.Query.RustCanonBuild

/-! Scale products and list folds never ask for a rounding step. -/

@[expose] public section

open Lemma.Proofs Lemma.Link.HeapSpec Aeneas Aeneas.Std Result ControlFlow Lemma.eval.units

namespace Lemma.Link.QuerySearch

private theorem noRadicalStep (x q) :
    primitives.radical q ≠ ok (.Fault (.StepNotPositive x)) := by
  simp [primitives.radical, primitives.plain, primitives.made, bind_eq_ok]

private theorem noPairStep (x q) :
    primitives.pair_result q ≠ ok (.Fault (.StepNotPositive x)) := by
  cases q <;> simp [primitives.pair_result, bind_eq_ok]
  rintro a _ h
  cases a <;> simp [bind_eq_ok, noRadicalStep] at h

private theorem noQuadraticStep (x a b op) (which : op = .Mul ∨ op = .Div ∨ op = .Add) :
    primitives.quadratic_binary op a b ≠ ok (.Fault (.StepNotPositive x)) := by
  rcases which with rfl | rfl | rfl <;>
    simp [primitives.quadratic_binary, bind_eq_ok] <;>
    rintro q _ opt _ h <;> cases opt <;> simp [bind_eq_ok, noPairStep] at h
  all_goals
    obtain ⟨_,_,result,_,h⟩ := h
    cases result <;> simp [noRadicalStep] at h

private theorem noScalarStep (x a b op) (which : op = .Mul ∨ op = .Div ∨ op = .Add) :
    primitives.symbolic_scalars op a b ≠ ok (.Fault (.StepNotPositive x)) := by
  have quad := fun c d => noQuadraticStep x c d op which
  rcases which with rfl | rfl | rfl <;> cases a <;> cases b <;>
    simp [primitives.symbolic_scalars, bind_eq_ok, quad, noPairStep]

private theorem noSymbolicStep (x a b op) (which : op = .Mul ∨ op = .Div ∨ op = .Add) :
    primitives.symbolic_binary op a b ≠ ok (.Fault (.StepNotPositive x)) := by
  have scalar := noScalarStep x a.sc b.sc op which
  rcases which with rfl | rfl | rfl <;>
    simp only [primitives.symbolic_binary,bind_ok,Bool.false_eq_true,↓reduceIte] <;>
    rintro call <;> obtain ⟨r,get,rest⟩ := (bind_eq_ok ..).mp call <;> cases r
  all_goals
    first
    | solve | cases Result.ok_injective rest
    | cases Result.ok_injective rest; exact scalar get
    | obtain ⟨opt,_,last⟩ := (bind_eq_ok ..).mp rest; cases opt <;> cases Result.ok_injective last

theorem noArithmeticStep (x a b op) (which : op = .Mul ∨ op = .Div ∨ op = .Add) :
    primitives.binary op a b ≠ ok (.Fault (.StepNotPositive x)) := by
  have noExact (k d r) : primitives.exact k d r ≠ ok (.Fault (.StepNotPositive x)) := by
    cases k <;> cases d <;> cases r <;> simp [primitives.exact, primitives.made]
  have symb := noSymbolicStep x a b op which
  obtain ⟨s,d⟩ := a
  obtain ⟨t,e⟩ := b
  rcases which with rfl | rfl | rfl <;> cases s <;> cases t <;>
    simp [primitives.binary, primitives.numbers, primitives.number_and_ratio,
      primitives.ratio_and_number, primitives.ratios, bind_eq_ok, noExact,
      primitives.checked_symbolic, symb, primitives.texts, primitives.quotient, primitives.by_zero]
  split <;> simp [bind_eq_ok, noExact]

private def ScaleSafe : Scale → Prop
  | .Value _ => True
  | .Failed _ c => ∀ x, c ≠ .StepNotPositive x

private theorem scaleSafe {op a b r} (which : op = .Mul ∨ op = .Div)
    (call : scale_op op a b = ok r) : ScaleSafe r := by
  obtain ⟨result,raw,call⟩ := (bind_eq_ok ..).mp call
  cases result
  case Undefined => exact (fail_not_ok call).elim
  all_goals cases Result.ok_injective call
  · trivial
  rintro x eq
  rw [eq] at raw
  exact noArithmeticStep x a b op (which.imp_right Or.inl) raw

private theorem powerLoopSafe {a b k r} (call : scale_power_loop0 a b k = ok r) :
    ScaleSafe r := by
  refine QueryCanon.loop_ok_inv (fun _ => True) ScaleSafe ?_ trivial call
  rintro ⟨u,v,p⟩ _ result body
  cases result with
  | cont => trivial
  | done result =>
    dsimp only [scale_power_loop0.body] at body
    split at body
    case isFalse => cases Result.ok_injective body; trivial
    obtain ⟨i,_,body⟩ := (bind_eq_ok ..).mp body
    split at body
    case' isTrue =>
      obtain ⟨s,mul,body⟩ := (bind_eq_ok ..).mp body
      cases s
      case Failed => cases Result.ok_injective body; exact scaleSafe (.inl rfl) mul
    all_goals
      obtain ⟨q,_,body⟩ := (bind_eq_ok ..).mp body
      split at body
      case isFalse => cases Result.ok_injective body
      obtain ⟨s,mul,body⟩ := (bind_eq_ok ..).mp body
      cases s <;> cases Result.ok_injective body
      exact scaleSafe (.inl rfl) mul

private theorem powerSafe {a b k r} (call : scale_power a b k = ok r) : ScaleSafe r := by
  unfold scale_power at call
  split at call
  · obtain ⟨_,_,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨_,_,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨s,div,call⟩ := (bind_eq_ok ..).mp call
    cases s with
    | Value x => exact powerLoopSafe (a := a) (b := x) (k := k) call
    | Failed => cases Result.ok_injective call; exact scaleSafe (.inr rfl) div
  exact powerLoopSafe (a := a) (b := b) (k := k) call

theorem noScaleStep {h vs es n op x} (call :
    scale_product h vs es n = ok (.Failed op (.StepNotPositive x))) : False := by
  obtain ⟨_,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨acc,_,call⟩ := (bind_eq_ok ..).mp call
  suffices safe : ScaleSafe (.Failed op (.StepNotPositive x)) from safe x rfl
  refine QueryCanon.loop_ok_inv (fun _ => True) ScaleSafe ?_ trivial call
  rintro ⟨a,i⟩ _ result body
  cases result with
  | cont => trivial
  | done result =>
    dsimp only [scale_product_loop.body] at body
    split at body
    · iterate 4 obtain ⟨_,_,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨s,pow,body⟩ := (bind_eq_ok ..).mp body
      cases s with
      | Value =>
        obtain ⟨_,_,body⟩ := (bind_eq_ok ..).mp body
        cases Result.ok_injective body
      | Failed => cases Result.ok_injective body; exact powerSafe pow
    cases n
    · cases Result.ok_injective body; trivial
    iterate 2 obtain ⟨_,_,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨s,mul,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    exact scaleSafe (.inl rfl) mul

end Lemma.Link.QuerySearch
