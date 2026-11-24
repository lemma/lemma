import Proofs.CalendarDates
import Proofs.Analyses
import Proofs.Numbers
import Specification.Typing

/-! The order of two values (`core/src/primitives.rs`, `core/src/dates.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs Specification

/-- The order that an order in Rust is. -/
def orderingOf : naturals.Order → Ordering
  | .Less => .lt
  | .Equal => .eq
  | .Greater => .gt

theorem orderingOf_rational {a b : ℚ} {o : naturals.Order} (h : OrderOf a b o) :
    orderingOf o = compare a b := by
  symm
  cases o with
  | Less => exact compare_lt_iff_lt.mpr h
  | Equal => exact compare_eq_iff_eq.mpr h
  | Greater => exact compare_gt_iff_gt.mpr h

theorem orderingOf_int {a b : Int} {o : naturals.Order} (h : OrderOf a b o) :
    orderingOf o = compare a b := by
  symm
  cases o with
  | Less => exact compare_lt_iff_lt.mpr h
  | Equal => exact compare_eq_iff_eq.mpr h
  | Greater => exact compare_gt_iff_gt.mpr h

theorem dates_order_spec {o : calendar.Order} {a b : Int} (h : Calendar.Orders o a b) :
    dates.order o ⦃ r => orderingOf r = compare a b ⦄ := by
  unfold dates.order
  cases o <;> exact (spec_ok _).mpr (orderingOf_int h)

/-- Dates are ordered as instants. -/
theorem dates_compare_dates_spec {a b : calendar.Date} (ha : Calendar.ValidDate a)
    (hb : Calendar.ValidDate b) : dates.compare_dates a b
      ⦃ o => orderingOf o = compare (Calendar.instant a) (Calendar.instant b) ⦄ := by
  unfold dates.compare_dates
  step with Calendar.compare_dates_spec a b ha hb as ⟨o, ho⟩
  exact dates_order_spec ho

/-- Times of one offset are ordered. -/
theorem dates_compare_times_spec (a b : calendar.Time) : dates.compare_times a b
    ⦃ o => o.map orderingOf = compareVals (.time a) (.time b) ⦄ := by
  unfold dates.compare_times compareVals
  step with Calendar.compare_times_spec a b as ⟨o, ho⟩
  cases o with
  | none =>
    simp only at ho ⊢
    rw [spec_ok, ite_eq_right fun h => ho (congrArg (·.val) h)]
    rfl
  | some o =>
    simp only at ho ⊢
    step with dates_order_spec ho.2 as ⟨r, hr⟩
    rw [ite_eq_left ((Calendar.val_inj _ _).mpr ho.1), ← hr]
    rfl

/-- `lt`, `le`, `gt`, `ge` and `is` of an order (8.2). -/
theorem holds_order_spec {op : Operator} {o : naturals.Order} {r : Bool}
    (h : Specification.holds op (orderingOf o) = some r) : primitives.holds op o ⦃ x => x = r ⦄ := by
  unfold primitives.holds primitives.is_less primitives.is_greater
  cases o <;> cases op <;> simp [Specification.holds, orderingOf] at h ⊢ <;> exact h

/-- The item that an end is. -/
theorem end_item_spec (e : End) : primitives.end_item e ⦃ i => i = endItem e ⦄ := by
  cases e <;> simp [primitives.end_item, rational_clone_eq, measure_clone, endItem]

/-- Two items of one ordered kind. Their numbers are within the limit, and their dates are valid. -/
inductive Comparable : Item → Item → Prop
  | number {a b} : Exact a → Exact b → Comparable (.Number a) (.Number b)
  | ratio {a b} : Exact a → Exact b → Comparable (.Ratio a) (.Ratio b)
  | measure {a b : Measure} : Exact a.magnitude → Exact b.magnitude →
      Comparable (.Measure a) (.Measure b)
  | date {a b} : Calendar.ValidDate a → Calendar.ValidDate b → Comparable (.Date a) (.Date b)
  | time {a b} : Comparable (.Time a) (.Time b)

/-- 8.1: the order of two values of one ordered kind. -/
theorem compare_items_spec {a b : Item} (h : Comparable a b) : primitives.compare_items a b
    ⦃ o => o.map orderingOf = compareVals (item a) (item b) ⦄ := by
  unfold primitives.compare_items
  cases h with
  | time => exact dates_compare_times_spec _ _
  | date ha hb =>
    simp only
    step with dates_compare_dates_spec ha hb as ⟨o, ho⟩
    rw [Option.map_some, ho]
    rfl
  | _ ha hb =>
    simp only
    step with compare_spec ((exact_iff _).mp ha) ((exact_iff _).mp hb) as ⟨o, ho⟩
    rw [Option.map_some, orderingOf_rational ho, ← rational_eq, ← rational_eq]
    rfl

end Lemma.Proofs
