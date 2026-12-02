module
public import Proofs.Primitives.Families

/-! The primitives of two ratios and of a ratio and a number (`primitives::ratios`,
`ratio_and_number`, `number_and_ratio`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-- What the specification reads of a ratio. -/
theorem view_ratio (q : ℚ) : Ir.view (.amt q .ratio) = some (.ratio q, 0) := rfl

/-- What the specification reads of a number of a dimension. -/
theorem view_make_num (q : ℚ) (D : Ir.Dimension) : Ir.view (Ir.make (.num q) D) = some (.num q, D) := by
  simp only [Ir.make]
  split_ifs with h
  · simp [Ir.view, h]
  · simp [Ir.view]

theorem new_vec_val {α : Type} : (alloc.vec.Vec.new α).val = [] := rfl

theorem new_dim_ok : DimShape ([] : List (Usize × I64)) ∧ dimOf ([] : List (Usize × I64)) = 0 :=
  ⟨DimShape.nil, rfl⟩

theorem empty_slice_val {T : Type} : (Array.to_slice (Std.Array.empty T)).val = [] := rfl

theorem ratios_spec (op : ir.syntax.Op) {a b : math.rationals.Rational} (ha : Rational.Valid a)
    (hb : Rational.Valid b) :
    primitives.ratios op a b ⦃ r => r.Rep (Ir.Op.apply δRust op.toIr
      [.amt (Rational.toQ a) .ratio, .amt (Rational.toQ b) .ratio]) ⦄ := by
  unfold primitives.ratios
  have hn : ∀ {x : math.rationals.Exact} {q : ℚ}, Exact.Is q x →
      primitives.exact .Ratio (some (alloc.vec.Vec.new (Usize × I64))) x ⦃ r =>
        r.Rep (some (Ir.exact Ir.Sc.ratio 0 q)) ⦄ := fun hx =>
    exact_spec .Ratio _ _ hx 0 (fun dv h => by cases h; exact new_dim_ok) (by simp)
  have hs : ∀ (rounding : primitives.Rounding), (do
      let s ← lift (Std.Array.empty (Usize × I64)).to_slice
      primitives.stepped .Ratio s rounding a b) ⦃ r => r.Rep (some (Ir.stepped Ir.Sc.ratio 0
        rounding.toFn (Rational.toQ a) (Rational.toQ b))) ⦄ := fun rounding => by
    simp only [lift, bind_ok]
    exact stepped_spec .Ratio (Array.to_slice (Std.Array.empty (Usize × I64))) rounding ha hb
      DimShape.nil DimBound.nil (fun _ => rfl)
  cases op
  case Add =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio]
    obtain ⟨e, he, hE⟩ := rationals_add_ok ha hb
    rw [he]
    simp only [bind_ok]
    exact hn hE
  case Sub =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio]
    obtain ⟨e, he, hE⟩ := rationals_subtract_ok ha hb
    rw [he]
    simp only [bind_ok]
    exact hn hE
  case Mul =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio]
    obtain ⟨e, he, hE⟩ := rationals_multiply_ok ha hb
    rw [he]
    simp only [bind_ok]
    exact hn hE
  case Div =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio]
    exact quotient_spec .Ratio _ ha hb 0 (fun dv h => by cases h; exact new_dim_ok) (by simp)
  case Round =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio]
    exact hs .Nearest
  case Floor =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio]
    exact hs .Down
  case Ceil =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio]
    exact hs .Up
  case Pow =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio]
    obtain ⟨r, hr, hv, hres⟩ := approximate_power_ok ha hb
    rw [hr, hres]
    simp only [bind_ok]
    exact approximated_spec .Ratio r hv
  case Lt =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio]
    obtain ⟨o, ho, hO⟩ := rationals_compare_ok ha hb
    rw [ho]
    simp only [bind_ok]
    exact compared_spec .Lt hO
  case Le =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio]
    obtain ⟨o, ho, hO⟩ := rationals_compare_ok ha hb
    rw [ho]
    simp only [bind_ok]
    exact compared_spec .Le hO
  case Gt =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio]
    obtain ⟨o, ho, hO⟩ := rationals_compare_ok ha hb
    rw [ho]
    simp only [bind_ok]
    exact compared_spec .Gt hO
  case Ge =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio]
    obtain ⟨o, ho, hO⟩ := rationals_compare_ok ha hb
    rw [ho]
    simp only [bind_ok]
    exact compared_spec .Ge hO
  case Is =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio]
    obtain ⟨o, ho, hO⟩ := rationals_compare_ok ha hb
    rw [ho]
    simp only [bind_ok]
    exact compared_spec .Is hO
  all_goals simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio, primitives.Applied.Rep]

/-- The slice of a shaped list is empty exactly when its dimension is. -/
theorem slice_empty_iff {d : Slice (Usize × I64)} (hd : DimShape d.val) :
    (d.length = 0) ↔ dimOf d.val = 0 := by
  rw [dimOf_eq_zero_iff hd]
  simp [Slice.length]

theorem number_and_ratio_spec (op : ir.syntax.Op) {a b : math.rationals.Rational}
    (d : Slice (Usize × I64)) (ha : Rational.Valid a) (hb : Rational.Valid b)
    (hd : DimShape d.val) :
    primitives.number_and_ratio op a d b ⦃ r => r.Rep (Ir.Op.apply δRust op.toIr
      [Ir.make (.num (Rational.toQ a)) (dimOf d.val), .amt (Rational.toQ b) .ratio]) ⦄ := by
  unfold primitives.number_and_ratio
  cases op
  case Mul =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio, view_make_num]
    step with copied_spec d as ⟨v, hv⟩
    obtain ⟨e, he, hE⟩ := rationals_multiply_ok ha hb
    rw [he]
    simp only [bind_ok]
    exact exact_spec .Num _ e hE _ (fun dv h => by cases h; rw [hv]; exact ⟨hd, rfl⟩) (by simp)
  case Div =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio, view_make_num]
    step with copied_spec d as ⟨v, hv⟩
    exact quotient_spec .Num _ ha hb _ (fun dv h => by cases h; rw [hv]; exact ⟨hd, rfl⟩) (by simp)
  case Pow =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio, view_make_num]
    obtain ⟨r, hr, hv, hres⟩ := approximate_power_ok ha hb
    rw [hr, hres]
    simp only [bind_ok]
    exact approximated_spec .Num r hv
  all_goals simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio, view_make_num, primitives.Applied.Rep]

theorem ratio_and_number_spec (op : ir.syntax.Op) {a b : math.rationals.Rational}
    (e : Slice (Usize × I64)) (ha : Rational.Valid a) (hb : Rational.Valid b)
    (he : DimShape e.val) :
    primitives.ratio_and_number op a b e ⦃ r => r.Rep (Ir.Op.apply δRust op.toIr
      [.amt (Rational.toQ a) .ratio, Ir.make (.num (Rational.toQ b)) (dimOf e.val)]) ⦄ := by
  unfold primitives.ratio_and_number
  cases op
  case Mul =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio, view_make_num]
    step with copied_spec e as ⟨v, hv⟩
    obtain ⟨x, hx, hX⟩ := rationals_multiply_ok ha hb
    rw [hx]
    simp only [bind_ok]
    exact exact_spec .Num _ x hX _ (fun dv h => by cases h; rw [hv]; exact ⟨he, rfl⟩) (by simp)
  case Div =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio, view_make_num]
    by_cases h : e.val = []
    · simp only [h, ite_true, dimOf]
      exact quotient_spec .Ratio _ ha hb 0 (fun dv h => by cases h; exact new_dim_ok) (by simp)
    · have h0 : dimOf e.val ≠ 0 := fun h0 => h ((dimOf_eq_zero_iff he).mp h0)
      simp [h, h0, primitives.Applied.Rep]
  case Pow =>
    simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio, view_make_num]
    obtain ⟨r, hr, hv, hres⟩ := approximate_power_ok ha hb
    rw [hr, hres]
    simp only [bind_ok]
    exact approximated_spec .Ratio r hv
  all_goals simp [ir.syntax.Op.toIr, Ir.Op.apply, view_ratio, view_make_num, primitives.Applied.Rep]

end Lemma.Proofs
