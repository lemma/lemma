import Proofs.CalendarDates
import Proofs.Analyses
import Proofs.Numbers
import Specification.Typing

/-! The order of two values (`core/src/evaluation/primitives.rs`, `core/src/evaluation/dates.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request Specification

/-- The order that an order in Rust is. -/
def orderingOf : math.orders.Order → Ordering
  | .Less => .lt
  | .Equal => .eq
  | .Greater => .gt

theorem orderingOf_rational {a b : ℚ} {o : math.orders.Order} (h : OrderOf a b o) :
    orderingOf o = compare a b := by
  symm
  cases o with
  | Less => exact compare_lt_iff_lt.mpr h
  | Equal => exact compare_eq_iff_eq.mpr h
  | Greater => exact compare_gt_iff_gt.mpr h

theorem orderingOf_int {a b : Int} {o : math.orders.Order} (h : OrderOf a b o) :
    orderingOf o = compare a b := by
  symm
  cases o with
  | Less => exact compare_lt_iff_lt.mpr h
  | Equal => exact compare_eq_iff_eq.mpr h
  | Greater => exact compare_gt_iff_gt.mpr h

theorem orderingOf_orders {o : math.orders.Order} {a b : Int} (h : Calendar.Orders o a b) :
    orderingOf o = compare a b := by
  cases o <;> exact orderingOf_int h

/-- Dates are ordered as instants. -/
theorem dates_compare_dates_spec {a b : math.calendar.Date} (ha : Calendar.ValidDate a)
    (hb : Calendar.ValidDate b) : math.calendar.compare_dates a b
      ⦃ o => orderingOf o = compare (Calendar.instant a) (Calendar.instant b) ⦄ :=
  spec_mono (Calendar.compare_dates_spec a b ha hb) fun _ ho => orderingOf_orders ho

/-- Times of one offset are ordered. -/
theorem dates_compare_times_spec (a b : math.calendar.Time) : math.calendar.compare_times a b
    ⦃ o => o.map orderingOf = compareVals (.time a) (.time b) ⦄ := by
  refine spec_mono (Calendar.compare_times_spec a b) fun o ho => ?_
  simp only [compareVals]
  cases o with
  | none =>
    simp only at ho
    rw [ite_eq_right fun h => ho (congrArg (·.val) h)]
    rfl
  | some o =>
    simp only at ho
    rw [ite_eq_left ((Calendar.val_inj _ _).mpr ho.1), Option.map_some, orderingOf_orders ho.2]

/-- `lt`, `le`, `gt`, `ge` and `is` of an order (8.2). -/
theorem holds_order_spec {op : Operator} {o : math.orders.Order} {r : Bool}
    (h : Specification.holds op (orderingOf o) = some r) : evaluation.orders.holds op o ⦃ x => x = r ⦄ := by
  unfold evaluation.orders.holds math.orders.is_less math.orders.is_greater
  cases o <;> cases op <;> simp [Specification.holds, orderingOf] at h ⊢ <;> exact h

/-- The item that an end is. -/
theorem end_item_spec (e : End) : evaluation.orders.end_item e ⦃ i => i = endItem e ⦄ := by
  cases e <;> simp [evaluation.orders.end_item, rational_clone_eq, measure_clone, endItem]

/-- Two items of one ordered kind. Their numbers are within the limit, and their dates are valid. -/
inductive Comparable : Item → Item → Prop
  | number {a b} : Exact a → Exact b → Comparable (.Number a) (.Number b)
  | ratio {a b} : Exact a → Exact b → Comparable (.Ratio a) (.Ratio b)
  | measure {a b : Measure} : Exact a.magnitude → Exact b.magnitude →
      Comparable (.Measure a) (.Measure b)
  | date {a b} : Calendar.ValidDate a → Calendar.ValidDate b → Comparable (.Date a) (.Date b)
  | time {a b} : Comparable (.Time a) (.Time b)

/-- 8.1: the order of two values of one ordered kind. -/
theorem compare_items_spec {a b : Item} (h : Comparable a b) : evaluation.orders.compare_items a b
    ⦃ o => o.map orderingOf = compareVals (item a) (item b) ⦄ := by
  unfold evaluation.orders.compare_items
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
