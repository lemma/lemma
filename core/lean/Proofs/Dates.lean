import Proofs.CalendarMonths
import Proofs.ApproximateNaturals
import Proofs.Loops
import Proofs.Orders
import Proofs.Types

/-! The primitives on texts, dates and times (`core/src/evaluation/dates.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request Specification

/-! ## What primitives give -/

/-- An item of a kind. Its numbers are within the limit, and its dates and times are valid. -/
inductive KindIs : Item → Specification.Kind → Prop
  | boolean {b} : KindIs (.Boolean b) .Boolean
  | number {r} : Exact r → KindIs (.Number r) .Number
  | ratio {r} : Exact r → KindIs (.Ratio r) .Ratio
  | text {t} : IsText t.val → KindIs (.Text t) .Text
  | date {d} : Calendar.ValidDate d → KindIs (.Date d) .Date
  | time {t} : Calendar.ValidTime t → KindIs (.Time t) .Time

/-- What a primitive gives: a value that is an item of a kind, or a veto that is not `missing`, and
the outcome that the rules give. -/
structure GivesItem (P : Item → Prop) (o' : Out) (o : Outcome) : Prop where
  notMissing : ∀ U, WfOutcome U o
  typed : ∀ v, o = .Value v → ∃ i, v = .Item i ∧ P i
  out : out o = o'

/-- What a primitive gives: an outcome of the kind that the rules give. -/
abbrev Gives (T : Specification.Kind) : Out → Outcome → Prop := GivesItem (KindIs · T)

theorem gives_item {P : Item → Prop} {i : Item} (h : P i) :
    evaluation.outcomes.item_outcome i ⦃ o => GivesItem P (.value (item i)) o ⦄ := by
  unfold evaluation.outcomes.item_outcome
  rw [spec_ok]
  refine ⟨fun U ks h => by simp at h, fun v hv => ?_, rfl⟩
  cases hv
  exact ⟨i, rfl, h⟩

theorem gives_item_veto (P : Item → Prop) (m : Message) :
    evaluation.outcomes.veto m ⦃ o => GivesItem P (.veto (.computation m)) o ⦄ := by
  unfold evaluation.outcomes.veto
  rw [spec_ok]
  exact ⟨fun U ks h => by simp at h, fun v hv => by simp at hv, rfl⟩

theorem gives_bool (b : Bool) : evaluation.outcomes.boolean b ⦃ o => Gives .Boolean (.value (.boolean b)) o ⦄ :=
  gives_item .boolean

/-- A number of two limbs is within the limit. -/
theorem small_lt_limit {n : math.naturals.Natural} (hn : Natural.Wf n)
    (h : Natural.value n < base ^ 2) : Natural.value n < limit := by
  have h2 := (Natural.length_iff hn).mpr h
  rw [← Natural.lt_limit hn]
  omega

theorem gives_number {r : math.rationals.Rational} {q : ℚ} (hr : Operand r) (h : Rational.value r = q) :
    evaluation.outcomes.item_outcome (.Number r) ⦃ o => Gives .Number (.value (.number q)) o ⦄ := by
  have hg := gives_item (P := (KindIs · .Number)) (i := .Number r) (.number ((exact_iff r).mpr hr))
  rw [item, rational_eq, h] at hg
  exact hg

theorem GivesItem.mono {P Q : Item → Prop} {o' : Out} {o : Outcome} (h : GivesItem P o' o)
    (hPQ : ∀ i, P i → Q i) : GivesItem Q o' o :=
  ⟨h.notMissing, fun v hv => by obtain ⟨i, hi, hp⟩ := h.typed v hv; exact ⟨i, hi, hPQ i hp⟩, h.out⟩

/-! ## Written dates and times (3.4) -/

theorem in_offset_spec (d : math.calendar.Date) (o : I64) : evaluation.dates.in_offset d o ⦃ r =>
    r = match d with
      | .Day day _ => .Day day o
      | .Instant micros _ => .Instant micros o ⦄ := by
  unfold evaluation.dates.in_offset
  cases d <;> simp

/-- A valid date is one in every offset. -/
theorem placedDate_valid {w : WrittenDate} {o : I64} (hw : Calendar.ValidDate w.date)
    (ho : Calendar.ValidOffset o.val) : Calendar.ValidDate (placedDate w o) := by
  unfold placedDate
  split_ifs with h
  · exact hw
  · cases hd : w.date with
    | Day day p => rw [hd] at hw; exact ⟨hw.low, hw.high, ho⟩
    | Instant micros p => rw [hd] at hw; exact ⟨hw.low, hw.high, ho⟩

/-- A valid time is one in every offset. -/
theorem placedTime_valid {w : WrittenTime} {o : I64} (hw : Calendar.ValidTime w.time)
    (ho : Calendar.ValidOffset o.val) : Calendar.ValidTime (placedTime w o) := by
  unfold placedTime
  split_ifs with h
  · exact hw
  · exact ⟨hw.low, hw.high, ho⟩

/-- A written date, in an offset when it is written without one. -/
theorem placed_date_spec (w : WrittenDate) (offset : I64) (hw : Calendar.ValidDate w.date)
    (ho : Calendar.ValidOffset offset.val) : evaluation.dates.placed_date w offset
      ⦃ d => d = placedDate w offset ∧ Calendar.ValidDate d ⦄ := by
  have h : evaluation.dates.placed_date w offset ⦃ d => d = placedDate w offset ⦄ := by
    unfold evaluation.dates.placed_date placedDate
    split_ifs with h
    · simp
    · exact in_offset_spec w.date offset
  exact spec_mono h fun d hd => ⟨hd, hd ▸ placedDate_valid hw ho⟩

/-- A written time, in an offset when it is written without one. -/
theorem placed_time_spec (w : WrittenTime) (offset : I64) (hw : Calendar.ValidTime w.time)
    (ho : Calendar.ValidOffset offset.val) : evaluation.dates.placed_time w offset
      ⦃ t => t = placedTime w offset ∧ Calendar.ValidTime t ⦄ := by
  have h : evaluation.dates.placed_time w offset ⦃ t => t = placedTime w offset ⦄ := by
    unfold evaluation.dates.placed_time placedTime
    split_ifs with h <;> simp
  exact spec_mono h fun t ht => ⟨ht, ht ▸ placedTime_valid hw ho⟩

/-! ## Texts -/

theorem is_code_point_spec (c : U32) : ir.types.is_code_point c
    ⦃ b => b = true ↔ (c.val < 0xD800 ∨ (0xDFFF < c.val ∧ c.val < 0x110000)) ⦄ := by
  unfold ir.types.is_code_point
  split_ifs <;> simp only [spec_ok] <;> scalar_tac

/-- The elements of a text are code points (3.1). -/
theorem is_text_spec (text : Slice U32) :
    ir.types.is_text text ⦃ b => b = true ↔ IsText text.val ⦄ := by
  unfold ir.types.is_text IsText
  refine all_elements_spec text (ir.types.is_code_point_at text) (fun i hi => ?_)
  unfold ir.types.is_code_point_at
  step as ⟨c, hc⟩
  rw [← hc]
  exact is_code_point_spec c

/-- `text_length`. -/
theorem text_length_spec (text : Slice U32) : evaluation.dates.text_length text
    ⦃ o => Gives .Number (.value (.number text.val.length)) o ⦄ := by
  unfold evaluation.dates.text_length
  simp only [lift, Std.bind_ok]
  step as ⟨n, hn, hnv⟩
  have hnv' : Natural.value n = text.val.length := by
    rw [hnv]
    simp
  have hl : Natural.value n < limit := small_lt_limit hn (by
    rw [hnv, show base ^ 2 = 18446744073709551616 by decide]
    scalar_tac)
  step with whole_operand false hn hl as ⟨r, hr, hrv⟩
  exact gives_number hr (by rw [hrv, signed_false, hnv'])

theorem same_text_spec (a b : Slice U32) :
    evaluation.dates.same_text a b ⦃ r => r = decide (a.val = b.val) ⦄ := by
  unfold evaluation.dates.same_text
  simp only
  split_ifs with h
  · have hl : a.val.length = b.val.length := by scalar_tac
    unfold evaluation.dates.same_points
    refine spec_mono (all_loop_spec (Slice.len a) (fun i => evaluation.dates.same_point a b i)
      (P := fun i => a.val[i]? = b.val[i]?) (fun i hi => ?_)) fun r hr => ?_
    · have hi' : i.val < a.val.length := by simpa using hi
      unfold evaluation.dates.same_point
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem (hl ▸ hi'), hx, hy]
      simp
    · rw [Bool.eq_iff_iff, hr, decide_eq_true_iff]
      constructor
      · intro hp
        refine List.ext_getElem? fun i => ?_
        by_cases hi : i < a.val.length
        · exact hp i (by simpa using hi)
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      · intro hp i _
        rw [hp]
  · rw [spec_ok]
    symm
    rw [decide_eq_false_iff_not]
    intro hab
    exact h (by scalar_tac)

/-- Two texts are equal when their code points are. -/
theorem text_first_spec (a b : alloc.vec.Vec U32) :
    evaluation.dates.text_first .Is (alloc.vec.Vec.deref a) (.Text b)
      ⦃ o => Gives .Boolean (.value (.boolean (decide (a.val = b.val)))) o ⦄ := by
  unfold evaluation.dates.text_first
  simp only
  step with same_text_spec (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b) as ⟨r, hr⟩
  rw [deref_val, deref_val] at hr
  rw [hr]
  exact gives_bool _

/-! ## Orders -/

/-- The operators of an order, on two dates. -/
theorem two_dates_spec {op : Operator} {a b : math.calendar.Date} (ha : Calendar.ValidDate a)
    (hb : Calendar.ValidDate b) {o' : Out}
    (h : ordered op (compareVals (.date a) (.date b)) = some o') :
    evaluation.dates.date_first op a (.Date b) ⦃ o => Gives .Boolean o' o ⦄ := by
  unfold evaluation.dates.date_first
  simp only
  step with dates_compare_dates_spec ha hb as ⟨o, ho⟩
  simp only [compareVals, ← ho, ordered, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  step with holds_order_spec hr as ⟨x, hx⟩
  rw [hx]
  exact gives_bool r

theorem times_hold_spec {op : Operator} {o : Option math.orders.Order} {o' : Out}
    (h : ordered op (o.map orderingOf) = some o') :
    evaluation.dates.times_hold op o ⦃ r => Gives .Boolean o' r ⦄ := by
  unfold evaluation.dates.times_hold
  cases o with
  | none =>
    simp only [Option.map_none, ordered, Option.map_eq_some_iff] at h
    obtain ⟨-, -, rfl⟩ := h
    exact gives_item_veto _ _
  | some o =>
    simp only [Option.map_some, ordered, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    simp only
    step with holds_order_spec hr as ⟨x, hx⟩
    rw [hx]
    exact gives_bool r

/-- The operators of an order, on two times. -/
theorem two_times_spec {op : Operator} (hop : op ≠ .Is) {a b : math.calendar.Time} {o' : Out}
    (h : ordered op (compareVals (.time a) (.time b)) = some o') :
    evaluation.dates.time_first op a (.Time b) ⦃ o => Gives .Boolean o' o ⦄ := by
  have hs : (do
      let o ← math.calendar.compare_times a b
      evaluation.dates.times_hold op o) ⦃ o => Gives .Boolean o' o ⦄ := by
    step with dates_compare_times_spec a b as ⟨o, ho⟩
    exact times_hold_spec (by rw [ho, h])
  unfold evaluation.dates.time_first evaluation.dates.two_times
  cases op with
  | Is => exact absurd rfl hop
  | _ => exact hs

/-- Two times are equal when their offsets and times of day are. -/
theorem same_times_spec (a b : math.calendar.Time) : evaluation.dates.time_first .Is a (.Time b)
    ⦃ o => Gives .Boolean (.value (.boolean
      (decide (a.offset = b.offset ∧ a.micros = b.micros)))) o ⦄ := by
  unfold evaluation.dates.time_first evaluation.dates.two_times
  simp only
  step with Calendar.same_time_spec a b as ⟨r, hr⟩
  have he : decide (a.offset = b.offset ∧ a.micros = b.micros) = r := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hr]
    obtain ⟨m, o⟩ := a
    obtain ⟨m', o'⟩ := b
    simp only [math.calendar.Time.mk.injEq]
    tauto
  rw [he]
  exact gives_bool r

/-! ## Dates -/

open Classical in
theorem dateOut_some {P : math.calendar.Date → Prop} {d : math.calendar.Date} (h : P d)
    (hu : ∀ e, P e → e = d) : dateOut P = .value (.date d) := by
  have he : ∃ d, P d := ⟨d, h⟩
  rw [dateOut, dite_eq_left he, hu _ he.choose_spec]

open Classical in
theorem dateOut_none {P : math.calendar.Date → Prop} (h : ∀ d, ¬ P d) :
    dateOut P = .veto (.computation .DateOutOfRange) := by
  rw [dateOut, dite_eq_right fun ⟨d, hd⟩ => h d hd]

theorem date_some {P : math.calendar.Date → Prop} {d : math.calendar.Date} (h : P d)
    (hu : ∀ e, P e → e = d) (hv : Calendar.ValidDate d) :
    evaluation.dates.date (some d) ⦃ o => Gives .Date (dateOut P) o ⦄ := by
  rw [dateOut_some h hu]
  exact gives_item (i := .Date d) (.date hv)

theorem date_none {P : math.calendar.Date → Prop} (h : ∀ d, ¬ P d) :
    evaluation.dates.date none ⦃ o => Gives .Date (dateOut P) o ⦄ := by
  rw [dateOut_none h]
  exact gives_item_veto _ _

/-- A valid range of dates: the first is not after the second. -/
def IsDateRange (i : Item) : Prop :=
  ∃ a b, i = .Range ⟨.Date a, .Date b⟩ ∧ Calendar.ValidDate a ∧ Calendar.ValidDate b ∧
    Calendar.instant a ≤ Calendar.instant b

open Classical in
theorem date_range_some {P : math.calendar.DateRange → Prop} {x : math.calendar.DateRange} (h : P x)
    (hu : ∀ y, P y → y = x) (hl : Calendar.ValidDate x.low) (hh : Calendar.ValidDate x.high)
    (ho : Calendar.instant x.low ≤ Calendar.instant x.high) :
    evaluation.dates.date_range (some x) ⦃ o => GivesItem IsDateRange (dateRangeOut P) o ⦄ := by
  have he : ∃ x, P x := ⟨x, h⟩
  rw [dateRangeOut, dite_eq_left he, hu _ he.choose_spec]
  exact gives_item (i := .Range ⟨.Date x.low, .Date x.high⟩) ⟨_, _, rfl, hl, hh, ho⟩

open Classical in
theorem date_range_none {P : math.calendar.DateRange → Prop} (h : ∀ x, ¬ P x) :
    evaluation.dates.date_range none ⦃ o => GivesItem IsDateRange (dateRangeOut P) o ⦄ := by
  rw [dateRangeOut, dite_eq_right fun ⟨x, hx⟩ => h x hx]
  exact gives_item_veto _ _

theorem time_ext {a b : math.calendar.Time} (hm : a.micros.val = b.micros.val)
    (ho : a.offset.val = b.offset.val) : a = b := by
  obtain ⟨m, o⟩ := a
  obtain ⟨m', o'⟩ := b
  rw [math.calendar.Time.mk.injEq]
  exact ⟨(Calendar.val_inj _ _).mpr hm, (Calendar.val_inj _ _).mpr ho⟩

/-- `to_time`. -/
theorem to_time_outcome {d : math.calendar.Date} (hd : Calendar.ValidDate d) :
    evaluation.dates.one_date .ToTime d ⦃ o => Gives .Time (toTime d) o ⦄ := by
  classical
  unfold evaluation.dates.one_date
  simp only
  step with Calendar.to_time_spec d hd as ⟨t, hv, hm, ho, _hz⟩
  have he : ∃ t, IsTimeOf d t := ⟨t, hm, ho⟩
  have hc : he.choose = t := by
    obtain ⟨h1, h2⟩ := he.choose_spec
    exact time_ext (h1.trans hm.symm) (h2.trans ho.symm)
  rw [toTime, dite_eq_left he, hc]
  exact gives_item (i := .Time t) (.time hv)

/-- Calendar days of one offset and day are the same. -/
theorem day_ext {d e : math.calendar.Date} (hd : Calendar.IsDay d) (he : Calendar.IsDay e)
    (ho : Calendar.offset d = Calendar.offset e) (h : Calendar.dayOf d = Calendar.dayOf e) :
    d = e := by
  have h1 := hd.time
  have h2 := he.time
  unfold Calendar.dayOf at h
  unfold Calendar.timeOf at h1 h2
  exact Calendar.date_ext ⟨fun _ => he, fun _ => hd⟩ (by omega) ho

theorem rangeOf_unique {x y : math.calendar.DateRange} {d : math.calendar.Date}
    {low high : Calendar.CivilDate} (h : Calendar.RangeOf x d low high)
    (h' : Calendar.RangeOf y d low high) : y = x := by
  obtain ⟨xl, xh⟩ := x
  obtain ⟨yl, yh⟩ := y
  rw [math.calendar.DateRange.mk.injEq]
  exact ⟨day_ext h'.low.form h.low.form (h'.low.offset.trans h.low.offset.symm)
      (h'.low.civil.2.symm.trans h.low.civil.2),
    day_ext h'.high.form h.high.form (h'.high.offset.trans h.high.offset.symm)
      (h'.high.civil.2.symm.trans h.high.civil.2)⟩

/-- A calendar range, when there is one. -/
theorem civil_range_spec {d : math.calendar.Date} (hd : Calendar.ValidDate d)
    (low high : Calendar.CivilDate → Calendar.CivilDate) {r : Option math.calendar.DateRange}
    (h : ∀ c, Calendar.IsCivil (Calendar.dayOf d) c → match r with
      | some r => Calendar.RangeOf r d (low c) (high c)
      | none => ¬ (high c).Valid) :
    evaluation.dates.date_range r ⦃ o => GivesItem IsDateRange (dateRangeOut fun x => ∀ c,
      Calendar.IsCivil (Calendar.dayOf d) c → Calendar.RangeOf x d (low c) (high c)) o ⦄ := by
  obtain ⟨c, hc, hu⟩ := hd.civil
  have hr := h c hc
  cases r with
  | some x =>
    simp only at hr
    refine date_range_some (fun c' hc' => ?_) (fun y hy => rangeOf_unique hr (hy c hc))
      hr.lowValid hr.highValid (hr.after.trans hr.before.le)
    rw [hu c' hc']
    exact hr
  | none => exact date_range_none fun x hx => hr (hx c hc).high.civil.1

theorem nextMonth_eq {c : Calendar.CivilDate} (hc : c.Valid) :
    Calendar.CivilDate.plusMonths ⟨c.year, c.month, 1⟩ 1 = c.nextMonth := by
  have hm := hc.month
  have hy := hc.year
  have h28 : ∀ y m, 1 ≤ Calendar.monthLength y m := by
    intro y m
    unfold Calendar.monthLength
    split <;> try split_ifs
    all_goals omega
  unfold Calendar.CivilDate.plusMonths Calendar.CivilDate.nextMonth
  simp only [Nat.min_eq_left (h28 _ _)]
  split_ifs <;> simp only [Calendar.CivilDate.mk.injEq] <;> refine ⟨?_, ?_, trivial⟩ <;> omega

/-- The Monday of a week is one. -/
theorem monday_unique {d a b : math.calendar.Date} (ha : Calendar.OnMonday a (Calendar.offset d))
    (hb : Calendar.OnMonday b (Calendar.offset d))
    (ha' : Calendar.instant a ≤ Calendar.instant d)
    (ha'' : Calendar.dayOf d < Calendar.dayOf a + 7)
    (hb' : Calendar.instant b ≤ Calendar.instant d)
    (hb'' : Calendar.dayOf d < Calendar.dayOf b + 7) : a = b := by
  have h1 := (Calendar.weekday_monday _).mp ha.weekday
  have h2 := (Calendar.weekday_monday _).mp hb.weekday
  have h3 := ha.valid.day
  have h4 := hb.valid.day
  have h5 := ha.offset
  have h6 := hb.offset
  refine day_ext ha.form hb.form (h5.trans h6.symm) ?_
  unfold Calendar.instant Calendar.dayOf at *
  omega

/-- The calendar year, month or week of a date. -/
theorem calendar_outcome {op : Operator} {d : math.calendar.Date} (hd : Calendar.ValidDate d)
    (hop : op = .CalendarYear ∨ op = .CalendarMonth ∨ op = .CalendarWeek) :
    evaluation.dates.one_date op d ⦃ o => ∃ o', calendarOut op d = some o' ∧ GivesItem IsDateRange o' o ⦄ := by
  obtain ⟨c, hc, hu⟩ := hd.civil
  rcases hop with rfl | rfl | rfl
  · unfold evaluation.dates.one_date
    simp only
    step with Calendar.calendar_year_spec d hd as ⟨r, hr⟩
    refine spec_mono (civil_range_spec hd (fun c => ⟨c.year, 1, 1⟩) (fun c => ⟨c.year + 1, 1, 1⟩)
      fun c hc => ?_) fun o ho => ⟨_, rfl, ho⟩
    have h := hr c hc
    cases r with
    | some x => exact h
    | none =>
      simp only at h ⊢
      intro hv
      have hy := hv.year
      simp only at hy
      omega
  · unfold evaluation.dates.one_date
    simp only
    step with Calendar.calendar_month_spec d hd as ⟨r, hr⟩
    refine spec_mono (civil_range_spec hd (fun c => ⟨c.year, c.month, 1⟩)
      (fun c => Calendar.CivilDate.plusMonths ⟨c.year, c.month, 1⟩ 1)
      fun c hc => ?_) fun o ho => ⟨_, rfl, ho⟩
    have h := hr c hc
    rw [nextMonth_eq hc.1]
    cases r with
    | some x => exact h
    | none =>
      simp only at h ⊢
      intro hv
      have hy := hv.year
      rw [Calendar.CivilDate.nextMonth, ite_eq_left h.2] at hy
      simp only at hy
      omega
  · unfold evaluation.dates.one_date
    simp only
    step with Calendar.calendar_week_spec d hd as ⟨r, hr⟩
    have key : ∀ x : math.calendar.DateRange, Calendar.OnMonday x.low (Calendar.offset d) →
        Calendar.OnMonday x.high (Calendar.offset d) →
        Calendar.dayOf x.high = Calendar.dayOf x.low + 7 →
        Calendar.instant d < Calendar.instant x.high →
        Calendar.dayOf d < Calendar.dayOf x.low + 7 := by
      intro x _ h2 h3 h4
      have h5 := h2.form.time
      have h6 := h2.offset
      unfold Calendar.instant Calendar.dayOf Calendar.timeOf at *
      omega
    cases r with
    | some x =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := hr
      refine spec_mono (date_range_some (x := x) ⟨h1, h2, h3, h4, h5⟩ ?_ h1.valid h2.valid
        (h4.trans h5.le)) fun o ho => ⟨_, rfl, ho⟩
      rintro y ⟨g1, g2, g3, g4, g5⟩
      have hl := monday_unique g1 h1 g4 (key y g1 g2 g3 g5) h4 (key x h1 h2 h3 h5)
      obtain ⟨xl, xh⟩ := x
      obtain ⟨yl, yh⟩ := y
      simp only at *
      rw [math.calendar.DateRange.mk.injEq]
      exact ⟨hl, day_ext g2.form h2.form (g2.offset.trans h2.offset.symm) (by rw [g3, h3, hl])⟩
    | none =>
      refine spec_mono (date_range_none ?_) fun o ho => ⟨_, rfl, ho⟩
      rintro x ⟨-, g2, -, -, g5⟩
      exact absurd (hr x.high g2) (not_le.mpr g5)

/-! ## Shifts -/

theorem low_u64_spec {a : math.naturals.Natural} (h : Natural.value a < 2 ^ 64) :
    math.naturals.low_u64 a ⦃ r => r.val = Natural.value a ⦄ := by
  unfold math.naturals.low_u64
  simp only [lift, Std.bind_ok]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [deref_val] at hi hj
  have hi' := limb_lt i
  have hj' := limb_lt j
  rw [base_eq] at hi' hj'
  have hib : (UScalar.cast .U64 i).val = i.val := by scalar_tac
  have hjb : (UScalar.cast .U64 j).val = j.val := by scalar_tac
  step as ⟨k, hk⟩
  step as ⟨r, hr⟩
  rw [hr, hk, hib, hjb, hi, hj]
  unfold Natural.value at h ⊢
  cases hl : a.limbs.val with
  | nil => simp [limbAt]
  | cons x t =>
    cases t with
    | nil => simp [limbAt]
    | cons y t =>
      rw [hl, nat_cons, nat_cons, base_eq] at h
      have ht : nat t = 0 := by omega
      simp [limbAt, ht, base_eq, Nat.mul_comm]

theorem abs_value (q : math.rationals.Rational) : |Rational.value q| =
    (Natural.value q.numerator : ℚ) / Natural.value q.denominator := by
  have h0 : (0 : ℚ) ≤ (Natural.value q.numerator : ℚ) / Natural.value q.denominator := by
    positivity
  unfold Rational.value
  cases q.negative
  · rw [signed_false, abs_of_nonneg h0]
  · rw [signed_true, abs_neg, abs_of_nonneg h0]

theorem rational_whole_iff {q : math.rationals.Rational} (hq : Rational.Wf q) {c : ℕ} :
    (∃ n : Int, Rational.value q * c = n) ↔ Natural.value q.denominator ∣ c := by
  have hd : (Natural.value q.denominator : ℚ) ≠ 0 := by exact_mod_cast hq.pos.ne'
  constructor
  · rintro ⟨n, hn⟩
    refine hq.coprime.symm.dvd_of_dvd_mul_left ?_
    have h1 : |Rational.value q| * c = (n.natAbs : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← hn, abs_mul, Nat.abs_cast]
    rw [abs_value, div_mul_eq_mul_div, div_eq_iff hd] at h1
    exact ⟨n.natAbs, by rw [mul_comm (Natural.value q.denominator)]; exact_mod_cast h1⟩
  · rintro ⟨m, rfl⟩
    refine ⟨(if q.negative then -1 else 1) * (Natural.value q.numerator * m), ?_⟩
    unfold Rational.value
    cases q.negative
    · rw [signed_false]
      push_cast
      field_simp
    · rw [signed_true]
      push_cast
      field_simp
      simp

/-- The number of parts of a number. -/
def PartsOf (q : ℚ) (p : evaluation.dates.Parts) : Prop :=
  match p with
  | .NotWhole => ¬ ∃ n : Int, q = n
  | .TooLarge => ∃ n : Int, q = n ∧ 2 ^ 60 < n.natAbs
  | .Whole i => q = i.val

theorem whole_parts_spec (s : Bool) {m : math.naturals.Natural} (hm : Natural.Wf m) :
    evaluation.dates.whole_parts s m ⦃ p => PartsOf (signed s (Natural.value m : ℚ)) p ⦄ := by
  unfold evaluation.dates.whole_parts
  step as ⟨n, hn, hnv⟩
  have hnv' : Natural.value n = 2 ^ 60 := by rw [hnv]; simp [evaluation.dates.PARTS]
  step with Approximate.at_most_spec hm hn as ⟨b, hb⟩
  rw [hnv'] at hb
  split_ifs with h
  · have hle := hb.mp h
    step with low_u64_spec (a := m) (by omega) as ⟨i, hi⟩
    simp only [lift, Std.bind_ok]
    have hi1 : (UScalar.hcast .I64 i).val = (Natural.value m : Int) := by
      rw [← hi]
      have : i.val ≤ 2 ^ 60 := by omega
      rw [UScalar.hcast_val_eq, Int.bmod_eq_of_le] <;> simp; omega
    unfold evaluation.dates.with_sign
    cases s with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Std.bind_ok, spec_ok, PartsOf]
      rw [hi1, signed_false, Int.cast_natCast]
    | true =>
      simp only [ite_true]
      step as ⟨j, hj⟩
      simp only [PartsOf]
      rw [hj, hi1, signed_true, Int.cast_neg, Int.cast_natCast]
  · rw [spec_ok]
    refine ⟨if s then -(Natural.value m : Int) else Natural.value m, ?_, ?_⟩
    · cases s <;> simp
    · have hlt : ¬ Natural.value m ≤ 2 ^ 60 := fun hx => h (hb.mpr hx)
      cases s <;> simp <;> omega

/-- The number of parts of a number, when it is whole. -/
theorem parts_spec {q : math.rationals.Rational} (hq : Operand q) (count : U64) :
    evaluation.dates.parts q count ⦃ p => PartsOf (Rational.value q * count.val) p ⦄ := by
  unfold evaluation.dates.parts
  have hlarge := usize_large
  step as ⟨n, hn, hnv⟩
  have h64 : Natural.value n < base ^ 2 := by
    rw [hnv, show base ^ 2 = 18446744073709551616 by decide]
    scalar_tac
  have hlen := (Natural.length_iff hn).mpr h64
  have hnw : LimbsWithin 2 n := LimbsWithin.of_lt hn h64
  have hdiv := divide_natural_spec hn hq.wf.denominator hq.wf.pos (by omega)
  step with hdiv as ⟨dv, hqw, hrw, hqv, hrv⟩
  step with is_zero_spec hrw as ⟨b, hb⟩
  rw [hrv, hnv, ← Nat.dvd_iff_mod_eq_zero] at hb
  split_ifs with h
  · have hdvd := hb.mp h
    have hq2 : Natural.value dv.quotient < base ^ 2 := by
      rw [hqv]
      exact (Nat.div_le_self _ _).trans_lt h64
    step with multiply_sized hq.numerator (LimbsWithin.of_lt hqw hq2) (by omega) as ⟨m, hm, hmv⟩
    refine spec_mono (whole_parts_spec q.negative hm.wf) fun p hp => ?_
    have he : signed q.negative (Natural.value m : ℚ) = Rational.value q * count.val := by
      rw [hmv, hqv, hnv]
      unfold Rational.value
      have hd : (Natural.value q.denominator : ℚ) ≠ 0 := by exact_mod_cast hq.wf.pos.ne'
      rw [Nat.cast_mul, Nat.cast_div hdvd hd]
      cases q.negative
      · rw [signed_false, signed_false]; field_simp
      · rw [signed_true, signed_true]; field_simp
    rw [← he]
    exact hp
  · rw [spec_ok]
    exact fun hx => h (hb.mpr ((rational_whole_iff hq.wf).mp hx))

theorem shiftedBy_unique {d s t : math.calendar.Date} {n : Int} (hs : ShiftedBy d n s)
    (ht : ShiftedBy d n t) : s = t := by
  have ho := hs.offset.trans ht.offset.symm
  have hi := hs.instant.trans ht.instant.symm
  unfold Calendar.instant at hi
  rw [ho] at hi
  exact Calendar.date_ext ⟨fun h => absurd h hs.form, fun h => absurd h ht.form⟩ (by omega) ho

theorem shiftedBy_far {d s : math.calendar.Date} {n : Int} (hd : Calendar.ValidDate d)
    (hs : ShiftedBy d n s) : n.natAbs < 2 ^ 60 := by
  have h1 := hd.low
  have h2 := hd.high
  have h3 := hs.valid.low
  have h4 := hs.valid.high
  have h5 := hs.instant
  have h6 := hs.offset
  unfold Calendar.days at h2 h4
  unfold Calendar.instant at h5
  omega

/-- `shift_duration`. -/
theorem shift_duration_spec {d : math.calendar.Date} (hd : Calendar.ValidDate d)
    {q : math.rationals.Rational} (hq : Operand q) :
    evaluation.dates.shift_duration d q ⦃ o => Gives .Date (shiftDuration d (Rational.value q)) o ⦄ := by
  classical
  unfold evaluation.dates.shift_duration
  step with parts_spec hq 1000000#u64 as ⟨p, hp⟩
  rw [show ((1000000 : ℕ) : ℚ) = 1000000 by norm_num] at hp
  cases p with
  | NotWhole =>
    rw [shiftDuration, ite_eq_right hp]
    exact gives_item_veto _ _
  | TooLarge =>
    obtain ⟨n, hn, hfar⟩ := hp
    rw [shiftDuration, ite_eq_left ⟨n, hn⟩, hn, Rat.num_intCast,
      dateOut_none fun s hs => by have := shiftedBy_far hd hs; omega]
    exact gives_item_veto _ _
  | Whole i =>
    have hp : Rational.value q * 1000000 = (i.val : ℚ) := hp
    rw [shiftDuration, ite_eq_left ⟨i.val, hp⟩, hp, Rat.num_intCast]
    simp only
    step with Calendar.shift_micros_spec d i hd as ⟨r, hr⟩
    cases r with
    | some s =>
      obtain ⟨h1, h2, h3, h4⟩ := hr
      have hs : ShiftedBy d i.val s := ⟨h1, h2, h3, h4⟩
      exact date_some hs (fun e he => shiftedBy_unique he hs) h1
    | none => exact date_none fun s hs => hr s hs.valid hs.offset hs.instant

theorem movedBy_unique {d s t : math.calendar.Date} {n : Int} (hd : Calendar.ValidDate d)
    (hs : MovedBy d n s) (ht : MovedBy d n t) : s = t := by
  obtain ⟨c, hc, -⟩ := hd.civil
  have h1 := (hs.civil c hc).2
  have h2 := (ht.civil c hc).2
  have h3 := hs.time.trans ht.time.symm
  unfold Calendar.dayOf at h1 h2
  unfold Calendar.timeOf at h3
  exact Calendar.date_ext (hs.form.trans ht.form.symm) (by omega) (hs.offset.trans ht.offset.symm)

theorem movedBy_far {d s : math.calendar.Date} {n : Int} (hd : Calendar.ValidDate d)
    (hs : MovedBy d n s) : n.natAbs < 2 ^ 60 := by
  obtain ⟨c, hc, -⟩ := hd.civil
  have hy := (hs.civil c hc).1.year
  have hm := hc.1.month
  have hy' := hc.1.year
  unfold Calendar.CivilDate.plusMonths at hy
  simp only at hy
  omega

/-- What `shift_months` gives is the date moved by the months. -/
theorem shift_months_iff {d s : math.calendar.Date} (hd : Calendar.ValidDate d) (n : I64) :
    math.calendar.shift_months d n = ok (some s) ↔ MovedBy d n.val s := by
  obtain ⟨r, hr, hrv⟩ := spec_imp_exists (Calendar.shift_months_spec d n hd)
  obtain ⟨c, hc, hu⟩ := hd.civil
  rw [hr, ok.injEq]
  have hrc := hrv c hc
  cases r with
  | some t =>
    simp only at hrc
    obtain ⟨h1, h2, h3, h4, h5⟩ := hrc
    have ht : MovedBy d n.val t := ⟨h1, fun c' hc' => by rw [hu c' hc']; exact h2, h3, h4, h5⟩
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ht
    · exact fun hs => movedBy_unique hd ht hs
  | none =>
    simp only at hrc
    simp only [reduceCtorEq, false_iff]
    exact fun hs => hrc (hs.civil c hc).1

/-- `shift_calendar`. -/
theorem shift_calendar_spec {d : math.calendar.Date} (hd : Calendar.ValidDate d)
    {q : math.rationals.Rational} (hq : Operand q) :
    evaluation.dates.shift_calendar d q ⦃ o => Gives .Date (shiftCalendar d (Rational.value q)) o ⦄ := by
  classical
  unfold evaluation.dates.shift_calendar
  step with parts_spec hq 1#u64 as ⟨p, hp⟩
  rw [Nat.cast_one, mul_one] at hp
  cases p with
  | NotWhole =>
    rw [shiftCalendar, ite_eq_right hp]
    exact gives_item_veto _ _
  | TooLarge =>
    obtain ⟨n, hn, hfar⟩ := hp
    rw [shiftCalendar, ite_eq_left ⟨n, hn⟩, hn, Rat.num_intCast,
      dateOut_none fun s hs => by have := movedBy_far hd hs; omega]
    exact gives_item_veto _ _
  | Whole i =>
    have hp : Rational.value q = (i.val : ℚ) := hp
    rw [shiftCalendar, ite_eq_left ⟨i.val, hp⟩, hp, Rat.num_intCast]
    simp only
    obtain ⟨r, hr, -⟩ := spec_imp_exists (Calendar.shift_months_spec d i hd)
    rw [hr, Std.bind_ok]
    cases r with
    | some s =>
      have hs := (shift_months_iff hd i).mp hr
      exact date_some hs (fun e he => movedBy_unique hd he hs) hs.valid
    | none =>
      refine date_none fun s hs => ?_
      have := (shift_months_iff hd i).mpr hs
      rw [hr] at this
      simp at this

/-! ## Spans -/

theorem seconds_spec (n : I64) :
    evaluation.dates.seconds n ⦃ r => Operand r ∧ Rational.value r = (n.val : ℚ) / 1000000 ⦄ := by
  unfold evaluation.dates.seconds
  step as ⟨m, hm⟩
  step as ⟨a, ha, hav⟩
  step as ⟨b, hb, hbv⟩
  have h64 : ∀ x : U64, x.val < base ^ 2 := by
    intro x
    rw [show base ^ 2 = 18446744073709551616 by decide]
    scalar_tac
  have hbv' : Natural.value b = 1000000 := hbv
  have hr := ratio_spec (decide (n < 0#i64)) (LimbsWithin.of_lt ha (by rw [hav]; exact h64 m))
    (LimbsWithin.of_lt hb (by rw [hbv]; exact h64 1000000#u64)) (by omega) (by omega)
  step with hr as ⟨r, hr, hrv⟩
  have hv : Rational.value r = (n.val : ℚ) / 1000000 := by
    rw [hrv, hav, hbv', hm]
    by_cases h : n < 0#i64
    · have hx : n.val < 0 := by scalar_tac
      rw [decide_eq_true h, signed_true, Nat.cast_natAbs, abs_of_neg hx]
      push_cast
      ring
    · have hx : 0 ≤ n.val := by scalar_tac
      rw [decide_eq_false h, signed_false, Nat.cast_natAbs, abs_of_nonneg hx]
      push_cast
      ring
  refine ⟨⟨hr, hr.fits_iff.mpr ?_⟩, hv⟩
  have hdvd : Natural.value r.denominator ∣ 1000000 :=
    (rational_whole_iff hr).mp ⟨n.val, by rw [hv]; push_cast; field_simp⟩
  have hden := Nat.le_of_dvd (by norm_num) hdvd
  have hnum : Natural.value r.numerator * 1000000 = n.val.natAbs * Natural.value r.denominator := by
    have h1 := abs_value r
    have hd : (Natural.value r.denominator : ℚ) ≠ 0 := by exact_mod_cast hr.pos.ne'
    rw [hv, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 1000000),
      div_eq_div_iff (by norm_num) hd] at h1
    have h2 : ((n.val.natAbs : ℕ) : ℚ) = |(n.val : ℚ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [← h2] at h1
    exact_mod_cast h1.symm
  have hla := small_lt_limit ha (by rw [hav]; exact h64 m)
  have hlb := small_lt_limit hb (by rw [hbv]; exact h64 1000000#u64)
  have : n.val.natAbs * Natural.value r.denominator ≤ n.val.natAbs * 1000000 :=
    Nat.mul_le_mul_left _ hden
  omega

/-- The months from a date to another that is not before it. -/
theorem span_unique {a b : math.calendar.Date} {m n : Int} (hm : IsSpan a b m) (hn : IsSpan a b n) :
    m = n := by
  obtain ⟨s, hs, hsb⟩ := hm.1
  obtain ⟨t, ht, htb⟩ := hn.1
  exact le_antisymm (hn.2 m s hs hsb) (hm.2 n t ht htb)

theorem span_months_outcome {a b : math.calendar.Date} (ha : Calendar.ValidDate a)
    (hb : Calendar.ValidDate b) (h : Calendar.instant a ≤ Calendar.instant b) :
    math.calendar.span_months a b ⦃ n => (n.val : ℚ) = spanCalendar a b ⦄ := by
  classical
  refine spec_mono (Calendar.span_months_spec a b ha hb ((Calendar.atOrBefore_iff ha hb).mpr h))
    fun n hn => ?_
  obtain ⟨-, ⟨s, hs, hsb⟩, hmax⟩ := hn
  have hsm := (shift_months_iff ha n).mp hs
  have hspan : IsSpan a b n.val := by
    refine ⟨⟨s, hsm, (Calendar.atOrBefore_iff hsm.valid hb).mp hsb⟩, fun m t ht htb => ?_⟩
    have hfar := movedBy_far ha ht
    obtain ⟨i, hi⟩ : ∃ i : I64, i.val = m :=
      ⟨IScalar.ofIntCore m (by scalar_tac), by simp⟩
    subst hi
    exact hmax i t ((shift_months_iff ha i).mpr ht)
      ((Calendar.atOrBefore_iff ht.valid hb).mpr htb)
  have he : ∃ n, IsSpan a b n := ⟨_, hspan⟩
  rw [spanCalendar, dite_eq_left he, span_unique he.choose_spec hspan]

/-- `span_duration`. -/
theorem span_duration_spec {a b : math.calendar.Date} (ha : Calendar.ValidDate a)
    (hb : Calendar.ValidDate b) : evaluation.dates.one_range .SpanDuration ⟨.Date a, .Date b⟩
      ⦃ o => Gives .Number (.value (.number (spanDuration a b))) o ⦄ := by
  unfold evaluation.dates.one_range evaluation.dates.span
  simp only
  step with Calendar.span_micros_spec a b ha hb as ⟨n, hn⟩
  step with seconds_spec n as ⟨r, hr, hrv⟩
  exact gives_number hr (by rw [hrv, hn, spanDuration])

/-- `span_calendar`. -/
theorem span_calendar_spec {a b : math.calendar.Date} (ha : Calendar.ValidDate a)
    (hb : Calendar.ValidDate b) (h : Calendar.instant a ≤ Calendar.instant b) :
    evaluation.dates.one_range .SpanCalendar ⟨.Date a, .Date b⟩
      ⦃ o => Gives .Number (.value (.number (spanCalendar a b))) o ⦄ := by
  unfold evaluation.dates.one_range evaluation.dates.span
  simp only
  step with span_months_outcome ha hb h as ⟨n, hn⟩
  step with from_i64_spec n as ⟨r, hr, hrv⟩
  exact gives_number hr (hrv.trans hn)

end Lemma.Proofs
