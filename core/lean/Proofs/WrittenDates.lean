import Proofs.CalendarMonths
import Proofs.Dates
import Specification.Written

/-! What the dates of the generated types are written for (`CORE.md` 3.4, 8.4). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning Specification

variable {p : Program} {request : Request} {frames : List Frame}

theorem offset_means (d : math.calendar.Date) : (dateOf d).offset = (offsetOf d).val := by
  cases d <;> rfl

theorem offset_means' (d : math.calendar.Date) : (dateOf d).offset = Calendar.offset d := by
  cases d <;> rfl

theorem wall_means (d : math.calendar.Date) : (dateOf d).wall = Calendar.wall d := by
  cases d <;> rfl

theorem day_means (d : math.calendar.Date) : (dateOf d).dayOf = Calendar.dayOf d := by
  rw [Meaning.Date.dayOf, wall_means]
  rfl

theorem time_means (d : math.calendar.Date) : (dateOf d).timeOf = Calendar.timeOf d := by
  rw [Meaning.Date.timeOf, wall_means]
  rfl

theorem point_means (d : math.calendar.Date) : (dateOf d).point = Calendar.instant d := by
  rw [Meaning.Date.point, wall_means, offset_means']
  rfl

theorem valid_means (d : math.calendar.Date) : (dateOf d).Valid ↔ Calendar.ValidDate d := by
  rw [Meaning.Date.Valid, wall_means, offset_means']
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.low, h.high, h.offset⟩⟩

/-- 3.4: placed in an offset. -/
theorem placed_date_means (w : WrittenDate) (o : I64) :
    dateOf (placedDate w o) = (dateOf w.date).placed w.placed o.val := by
  unfold placedDate Meaning.Date.placed
  split_ifs
  · rfl
  · cases w.date <;> rfl

theorem placed_time_means (w : WrittenTime) (o : I64) :
    timeOf (placedTime w o) = (timeOf w.time).placed w.placed o.val := by
  unfold placedTime Meaning.Time.placed
  split_ifs <;> rfl

theorem points_means {a b : List U32} : pointsOf a = pointsOf b ↔ a = b := by
  unfold pointsOf
  exact (List.map_injective_iff.mpr fun x y h => UScalar.eq_of_val_eq h).eq_iff

/-- A representable date of the meaning is that of a generated date. -/
theorem exists_date {D : Meaning.Date} (h : D.Valid) :
    ∃ d, dateOf d = D ∧ Calendar.ValidDate d := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  cases D with
  | day n o =>
    simp only [Meaning.Date.wall, Meaning.Date.offset, Meaning.dayMicros, Meaning.days] at h0 h1 h2 h3
    obtain ⟨i, hi⟩ : ∃ i : I64, i.val = n := ⟨IScalar.ofIntCore n (by scalar_tac), by simp⟩
    obtain ⟨j, hj⟩ : ∃ j : I64, j.val = o := ⟨IScalar.ofIntCore o (by scalar_tac), by simp⟩
    have e : dateOf (.Day i j) = .day n o := by simp only [dateOf, hi, hj]
    refine ⟨_, e, (valid_means _).mp ?_⟩
    rw [e]
    simp only [Meaning.Date.Valid, Meaning.Date.wall, Meaning.Date.offset, Meaning.dayMicros,
      Meaning.days]
    omega
  | instant n o =>
    simp only [Meaning.Date.wall, Meaning.Date.offset, Meaning.dayMicros, Meaning.days] at h0 h1 h2 h3
    obtain ⟨i, hi⟩ : ∃ i : I64, i.val = n := ⟨IScalar.ofIntCore n (by scalar_tac), by simp⟩
    obtain ⟨j, hj⟩ : ∃ j : I64, j.val = o := ⟨IScalar.ofIntCore o (by scalar_tac), by simp⟩
    have e : dateOf (.Instant i j) = .instant n o := by simp only [dateOf, hi, hj]
    refine ⟨_, e, (valid_means _).mp ?_⟩
    rw [e]
    simp only [Meaning.Date.Valid, Meaning.Date.wall, Meaning.Date.offset, Meaning.dayMicros,
      Meaning.days]
    omega

theorem dateOf_injective {a b : math.calendar.Date} (h : dateOf a = dateOf b) : a = b := by
  refine Calendar.date_ext ?_ ?_ ?_
  · cases a <;> cases b <;> simp [dateOf, Calendar.IsDay] at *
  · rw [← wall_means, ← wall_means, h]
  · rw [← offset_means', ← offset_means', h]

theorem shift_duration_means {d : math.calendar.Date} {q : ℚ} :
    WrittenOut p request frames (Specification.shiftDuration d q)
      (Meaning.shiftDuration (dateOf d) q) := by
  classical
  unfold Specification.shiftDuration Meaning.shiftDuration
  split_ifs with hq
  · unfold Meaning.dated
    split_ifs with hv
    · obtain ⟨s, hs, hsv⟩ := exists_date hv
      rw [← hs]
      have hw : Calendar.wall s = Calendar.wall d + (q * 1000000).num := by
        rw [← wall_means, ← wall_means, hs]
        rfl
      have ho : Calendar.offset s = Calendar.offset d := by
        rw [← offset_means', ← offset_means', hs]
        rfl
      have hform : ¬ Calendar.IsDay s := by
        cases s with
        | Day e o => simp [dateOf, Meaning.Date.later] at hs
        | Instant m o => exact fun h => h
      have hm : ShiftedBy d (q * 1000000).num s := by
        refine ⟨hsv, hform, ho, ?_⟩
        unfold Calendar.instant
        omega
      rw [dateOut_some hm fun e he => shiftedBy_unique he hm]
      exact .value (.date hsv)
    · rw [dateOut_none]
      · exact .computation .dateOutOfRange
      · intro s hs
        apply hv
        have hi := hs.instant
        have ho := hs.offset
        unfold Calendar.instant at hi
        have e : (dateOf d).later (q * 1000000).num = dateOf s := by
          have hf := hs.form
          rw [Meaning.Date.later, wall_means, offset_means']
          cases s with
          | Day e o => exact absurd trivial hf
          | Instant m o =>
            simp only [dateOf, Meaning.Date.instant.injEq]
            simp only [Calendar.wall_instant, Calendar.offset_instant] at hi ho
            omega
        rw [e]
        exact (valid_means s).mpr hs.valid
  · exact .computation .notMicroseconds

/-! ## Days of the calendar -/

/-- A day of the calendar in the meaning. -/
def civilOf (c : Calendar.CivilDate) : Meaning.Civil := ⟨c.year, c.month, c.day⟩

theorem yearLength_means (y : Nat) : Meaning.yearLength y = Calendar.yearLength y :=
  if_congr Iff.rfl rfl rfl

theorem monthLength_means (y m : Nat) : Meaning.monthLength y m = Calendar.monthLength y m := by
  unfold Meaning.monthLength Calendar.monthLength
  split <;> first | rfl | (split <;> simp_all)

theorem number_means (c : Calendar.CivilDate) : (civilOf c).number = c.number := by
  simp only [Meaning.Civil.number, Calendar.CivilDate.number, civilOf, yearLength_means,
    monthLength_means]

theorem civil_valid_means (c : Calendar.CivilDate) : (civilOf c).Valid ↔ c.Valid := by
  simp only [Meaning.Civil.Valid, civilOf, monthLength_means]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.year, h.month, h.day⟩⟩

theorem plusMonths_means (c : Calendar.CivilDate) (n : Int) :
    (civilOf c).plusMonths n = civilOf (c.plusMonths n) := by
  simp only [Meaning.Civil.plusMonths, Calendar.CivilDate.plusMonths, civilOf, monthLength_means]

/-- The day that a date is in. -/
theorem civil_means {d : math.calendar.Date} {c : Calendar.CivilDate}
    (hc : Calendar.IsCivil (Calendar.dayOf d) c) : (dateOf d).civil = civilOf c := by
  have he : ∃ c' : Meaning.Civil, c'.Valid ∧ (c'.number : Int) = (dateOf d).dayOf :=
    ⟨civilOf c, (civil_valid_means c).mpr hc.1, by rw [number_means, day_means]; exact hc.2⟩
  obtain ⟨h1, h2⟩ := he.choose_spec
  rw [Meaning.Date.civil, dite_eq_left he]
  generalize he.choose = x at h1 h2
  have hx : x = civilOf ⟨x.year, x.month, x.day⟩ := rfl
  rw [hx] at h1 h2 ⊢
  rw [number_means, day_means] at h2
  rw [Calendar.CivilDate.number_injective ((civil_valid_means _).mp h1) hc.1
    (by have := hc.2; omega)]

/-- The date that is moved by months. -/
theorem moved_means {d : math.calendar.Date} (hd : Calendar.ValidDate d) {n : Int}
    {D : Meaning.Date} :
    Meaning.Moved (dateOf d) n D ↔ ∃ s, D = dateOf s ∧ MovedBy d n s := by
  obtain ⟨c, hc, hu⟩ := hd.civil
  have hof := hd.offset
  unfold Calendar.ValidOffset at hof
  unfold Meaning.Moved
  rw [civil_means hc, plusMonths_means]
  constructor
  · rintro ⟨hv, rfl⟩
    have hv' := (civil_valid_means _).mp hv
    have hlt := Calendar.CivilDate.number_lt hv'
    unfold Calendar.days at hlt
    have hD : ((dateOf d).on (civilOf (c.plusMonths n))).Valid := by
      cases d <;> simp only [dateOf, Meaning.Date.on, Meaning.Date.Valid, Meaning.Date.wall,
        Meaning.Date.offset, Meaning.dayMicros, Meaning.days, number_means,
        Calendar.offset_day, Calendar.offset_instant] at * <;> omega
    obtain ⟨s, hs, hsv⟩ := exists_date hD
    have hw := wall_means s
    have ho := offset_means' s
    have ho' := offset_means' d
    rw [hs] at hw ho
    have hform : Calendar.IsDay s ↔ Calendar.IsDay d := by
      cases d <;> cases s <;> simp [dateOf, Meaning.Date.on, Calendar.IsDay] at *
    have hwall : Calendar.wall s = (c.plusMonths n).number * 86400000000 + Calendar.timeOf d := by
      rw [← hw, ← time_means]
      cases d with
      | Day e o =>
        simp only [dateOf, Meaning.Date.on, Meaning.Date.wall, Meaning.Date.timeOf, number_means,
          Meaning.dayMicros]
        omega
      | Instant m o =>
        simp only [dateOf, Meaning.Date.on, Meaning.Date.wall, Meaning.Date.timeOf, number_means,
          Meaning.dayMicros]
    have ht : 0 ≤ Calendar.timeOf d ∧ Calendar.timeOf d < 86400000000 := by
      unfold Calendar.timeOf
      omega
    refine ⟨s, hs.symm, hsv, fun c' hc' => ?_, hform, ?_, ?_⟩
    · rw [hu c' hc']
      refine ⟨hv', ?_⟩
      unfold Calendar.dayOf
      omega
    · rw [← ho, ← ho']
      cases d <;> rfl
    · rw [Calendar.timeOf, hwall]
      omega
  · rintro ⟨s, rfl, hm⟩
    have h1 := hm.civil c hc
    refine ⟨(civil_valid_means _).mpr h1.1, ?_⟩
    have h2 := h1.2
    have h3 := hm.time
    have h4 := hm.form
    have h5 := hm.offset
    cases d <;> cases s <;> simp only [Calendar.IsDay, iff_true, iff_false, not_true] at h4 <;>
      simp only [dateOf, Meaning.Date.on, Meaning.Date.day.injEq, Meaning.Date.instant.injEq,
        number_means, Meaning.dayMicros, Calendar.offset_day, Calendar.offset_instant,
        Calendar.dayOf, Calendar.timeOf, Calendar.wall_day, Calendar.wall_instant] at * <;>
      omega

theorem shift_calendar_means {d : math.calendar.Date} (hd : Calendar.ValidDate d) {q : ℚ} :
    WrittenOut p request frames (Specification.shiftCalendar d q)
      (Meaning.shiftCalendar (dateOf d) q) := by
  classical
  obtain ⟨c, hc, -⟩ := hd.civil
  unfold Specification.shiftCalendar Meaning.shiftCalendar
  split_ifs with hq hv
  · obtain ⟨s, hs, hm⟩ := (moved_means hd).mp ⟨hv, rfl⟩
    rw [hs, dateOut_some hm fun e he => movedBy_unique hd he hm]
    exact .value (.date hm.valid)
  · rw [dateOut_none]
    · exact .computation .dateOutOfRange
    · exact fun s hs => hv ((moved_means hd).mpr ⟨s, rfl, hs⟩).1
  · exact .computation .notMonths

theorem span_duration_means (a b : math.calendar.Date) :
    Specification.spanDuration a b = Meaning.spanDuration (dateOf a) (dateOf b) := by
  rw [Specification.spanDuration, Meaning.spanDuration, point_means, point_means]

theorem span_means {a b : math.calendar.Date} (ha : Calendar.ValidDate a) {n : Int} :
    Meaning.IsSpan (dateOf a) (dateOf b) n ↔ Specification.IsSpan a b n := by
  unfold Meaning.IsSpan Specification.IsSpan
  simp only [moved_means ha]
  constructor
  · rintro ⟨⟨D, ⟨s, rfl, hs⟩, hb⟩, hmax⟩
    rw [point_means, point_means] at hb
    refine ⟨⟨s, hs, hb⟩, fun m t ht htb => hmax m _ ⟨t, rfl, ht⟩ ?_⟩
    rw [point_means, point_means]
    exact htb
  · rintro ⟨⟨s, hs, hb⟩, hmax⟩
    refine ⟨⟨_, ⟨s, rfl, hs⟩, ?_⟩, ?_⟩
    · rw [point_means, point_means]
      exact hb
    · rintro m _ ⟨t, rfl, ht⟩ htb
      rw [point_means, point_means] at htb
      exact hmax m t ht htb

/-- There are months from a date to one that is not before it. -/
theorem span_exists {a b : math.calendar.Date} (ha : Calendar.ValidDate a)
    (hb : Calendar.ValidDate b) (h : Calendar.instant a ≤ Calendar.instant b) :
    ∃ n, Specification.IsSpan a b n := by
  obtain ⟨n, -, -, ⟨s, hs, hsb⟩, hmax⟩ := spec_imp_exists
    (Calendar.span_months_spec a b ha hb ((Calendar.atOrBefore_iff ha hb).mpr h))
  have hsm := (shift_months_iff ha n).mp hs
  refine ⟨n.val, ⟨s, hsm, (Calendar.atOrBefore_iff hsm.valid hb).mp hsb⟩, fun m t ht htb => ?_⟩
  have hfar := movedBy_far ha ht
  obtain ⟨i, rfl⟩ : ∃ i : I64, i.val = m := ⟨IScalar.ofIntCore m (by scalar_tac), by simp⟩
  exact hmax i t ((shift_months_iff ha i).mpr ht) ((Calendar.atOrBefore_iff ht.valid hb).mpr htb)

/-- The months from a date to one that is not before it. -/
theorem span_calendar_means {a b : math.calendar.Date} (ha : Calendar.ValidDate a)
    (hb : Calendar.ValidDate b) (h : Calendar.instant a ≤ Calendar.instant b) :
    Meaning.spanCalendar (dateOf a) (dateOf b) = some (Specification.spanCalendar a b) := by
  classical
  have h3 := span_exists ha hb h
  have h2 : ∃ n, Meaning.IsSpan (dateOf a) (dateOf b) n :=
    h3.imp fun n hn => (span_means ha).mpr hn
  rw [Meaning.spanCalendar, Specification.spanCalendar, dite_eq_left h2, dite_eq_left h3,
    span_unique ((span_means ha).mp h2.choose_spec) h3.choose_spec]

theorem to_time_means {d : math.calendar.Date} (hd : Calendar.ValidDate d) :
    WrittenOut p request frames (Specification.toTime d) (.value (.time (dateOf d).time)) := by
  classical
  obtain ⟨t, -, -, hm, ho, -⟩ := spec_imp_exists (Calendar.to_time_spec d hd)
  have he : ∃ t, IsTimeOf d t := ⟨t, hm, ho⟩
  have hc : he.choose = t := by
    obtain ⟨h1, h2⟩ := he.choose_spec
    exact time_ext (h1.trans hm.symm) (h2.trans ho.symm)
  rw [toTime, dite_eq_left he, hc, Meaning.Date.time, time_means, offset_means', ← hm, ← ho]
  exact .value .time

/-! ## Ranges of the calendar -/

/-- A day as a date of the calendar. -/
theorem onDay_means {d : math.calendar.Date} {c : Calendar.CivilDate} {o : Int}
    (h : Calendar.OnDay d c o) : dateOf d = Meaning.Civil.date (civilOf c) o := by
  have h1 := h.civil.2
  have h2 := h.offset
  have h3 := h.form
  cases d with
  | Day e o' =>
    rw [Calendar.dayOf_day] at h1
    rw [Calendar.offset_day] at h2
    rw [Meaning.Civil.date, number_means, h1, ← h2]
    rfl
  | Instant m o' => exact h3.elim

/-- The first day after the calendar. -/
theorem after_calendar : (Calendar.CivilDate.mk (9999 + 1) 1 1).number = Calendar.days := by
  have h := Calendar.yearsSum 9999
  unfold Calendar.daysOfYears at h
  simp only [Calendar.CivilDate.number, Finset.Ico_self, Finset.sum_empty]
  unfold Calendar.days
  omega

open Classical in
theorem dateRangeOut_some {P : math.calendar.DateRange → Prop} {x : math.calendar.DateRange}
    (h : P x) (hu : ∀ y, P y → y = x) :
    dateRangeOut P = .value (.range (.date x.low) (.date x.high)) := by
  have he : ∃ x, P x := ⟨x, h⟩
  rw [dateRangeOut, dite_eq_left he, hu _ he.choose_spec]

open Classical in
theorem dateRangeOut_none {P : math.calendar.DateRange → Prop} (h : ∀ x, ¬ P x) :
    dateRangeOut P = .veto (.computation .DateOutOfRange) := by
  rw [dateRangeOut, dite_eq_right fun ⟨x, hx⟩ => h x hx]

/-- A range of representable dates. -/
theorem dated_range_means {a b : math.calendar.Date} (ha : Calendar.ValidDate a)
    (hb : Calendar.ValidDate b) (h : Calendar.instant a ≤ Calendar.instant b) :
    WrittenOut p request frames (.value (.range (.date a) (.date b)))
      (Meaning.datedRange (dateOf a) (dateOf b)) := by
  classical
  rw [Meaning.datedRange, ite_eq_left ⟨(valid_means a).mpr ha, (valid_means b).mpr hb⟩]
  refine .value (.range (.date ha) (.date hb) rfl ?_)
  rw [ne_eq, compare_gt_iff_gt]
  omega

/-- A range of whole years or months, or the veto that its end is after the calendar. -/
theorem range_means {d : math.calendar.Date} (hd : Calendar.ValidDate d) {c : Calendar.CivilDate}
    (hc : Calendar.IsCivil (Calendar.dayOf d) c)
    {low high : Calendar.CivilDate → Calendar.CivilDate} {r : Option math.calendar.DateRange}
    (h : match r with
      | some r => Calendar.RangeOf r d (low c) (high c)
      | none => Calendar.days ≤ (high c).number) :
    WrittenOut p request frames
      (dateRangeOut fun x => ∀ c, Calendar.IsCivil (Calendar.dayOf d) c →
        Calendar.RangeOf x d (low c) (high c))
      (Meaning.datedRange (Meaning.Civil.date (civilOf (low c)) (Calendar.offset d))
        (Meaning.Civil.date (civilOf (high c)) (Calendar.offset d))) := by
  classical
  obtain ⟨c', -, hu⟩ := hd.civil
  cases r with
  | some x =>
    simp only at h
    rw [dateRangeOut_some (x := x) (fun e he => by rw [hu e he, ← hu c hc]; exact h)
      fun y hy => rangeOf_unique h (hy c hc), ← onDay_means h.low, ← onDay_means h.high]
    exact dated_range_means h.lowValid h.highValid (h.after.trans h.before.le)
  | none =>
    simp only at h
    rw [dateRangeOut_none, Meaning.datedRange, ite_eq_right]
    · exact .computation .dateOutOfRange
    · rintro ⟨-, -, hh, -⟩
      simp only [Meaning.Civil.date, Meaning.Date.wall, number_means, Meaning.dayMicros,
        Meaning.days] at hh
      unfold Calendar.days at h
      omega
    · intro x hx
      have := Calendar.CivilDate.number_lt (hx c hc).high.civil.1
      omega

theorem calendar_year_means {d : math.calendar.Date} (hd : Calendar.ValidDate d) :
    ∃ o, calendarOut .CalendarYear d = some o ∧
      WrittenOut p request frames o (Meaning.calendarYear (dateOf d)) := by
  obtain ⟨c, hc, hu⟩ := hd.civil
  obtain ⟨r, -, hr⟩ := spec_imp_exists (Calendar.calendar_year_spec d hd)
  have hr := hr c hc
  refine ⟨_, rfl, ?_⟩
  rw [Meaning.calendarYear, civil_means hc, offset_means']
  refine range_means hd hc (low := fun c => ⟨c.year, 1, 1⟩) (high := fun c => ⟨c.year + 1, 1, 1⟩)
    (r := r) ?_
  cases r with
  | some r => exact hr
  | none =>
    simp only at hr ⊢
    rw [hr]
    exact after_calendar.ge

theorem calendar_month_means {d : math.calendar.Date} (hd : Calendar.ValidDate d) :
    ∃ o, calendarOut .CalendarMonth d = some o ∧
      WrittenOut p request frames o (Meaning.calendarMonth (dateOf d)) := by
  obtain ⟨c, hc, hu⟩ := hd.civil
  obtain ⟨r, -, hr⟩ := spec_imp_exists (Calendar.calendar_month_spec d hd)
  have hr := hr c hc
  refine ⟨_, rfl, ?_⟩
  rw [Meaning.calendarMonth, civil_means hc, offset_means']
  change WrittenOut p request frames _ (Meaning.datedRange
    (Meaning.Civil.date (civilOf ⟨c.year, c.month, 1⟩) _)
    (Meaning.Civil.date (Meaning.Civil.plusMonths (civilOf ⟨c.year, c.month, 1⟩) 1) _))
  rw [plusMonths_means]
  refine range_means hd hc (low := fun c => ⟨c.year, c.month, 1⟩)
    (high := fun c => Calendar.CivilDate.plusMonths ⟨c.year, c.month, 1⟩ 1) (r := r) ?_
  simp only [nextMonth_eq hc.1]
  cases r with
  | some r => exact hr
  | none =>
    simp only at hr ⊢
    rw [Calendar.CivilDate.nextMonth, ite_eq_left hr.2, hr.1]
    exact after_calendar.ge

theorem monday_means {d : math.calendar.Date} {o : Int} (h : Calendar.OnMonday d o) :
    dateOf d = .day (Calendar.dayOf d) o := by
  have h2 := h.offset
  have h3 := h.form
  cases d with
  | Day e o' =>
    rw [Calendar.offset_day] at h2
    rw [Calendar.dayOf_day, ← h2]
    rfl
  | Instant m o' => exact h3.elim

theorem calendar_week_means {d : math.calendar.Date} (hd : Calendar.ValidDate d) :
    ∃ o, calendarOut .CalendarWeek d = some o ∧
      WrittenOut p request frames o (Meaning.calendarWeek (dateOf d)) := by
  classical
  obtain ⟨r, -, hr⟩ := spec_imp_exists (Calendar.calendar_week_spec d hd)
  have hday := hd.day
  have hdo := hd.offset
  refine ⟨_, rfl, ?_⟩
  rw [Meaning.calendarWeek, day_means, offset_means']
  cases r with
  | some x =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hr
    have key : ∀ y : math.calendar.DateRange, Calendar.OnMonday y.low (Calendar.offset d) →
        Calendar.OnMonday y.high (Calendar.offset d) →
        Calendar.dayOf y.high = Calendar.dayOf y.low + 7 →
        Calendar.instant y.low ≤ Calendar.instant d →
        Calendar.instant d < Calendar.instant y.high →
        Calendar.dayOf y.low = Calendar.dayOf d - Calendar.dayOf d % 7 := by
      intro y g1 g2 g3 g4 g5
      have k1 := g2.form.time
      have k2 := g2.offset
      have k3 := g1.offset
      have k4 := (Calendar.weekday_monday _).mp g1.weekday
      have k5 := g1.valid.day
      have k6 := g1.form.time
      unfold Calendar.instant Calendar.dayOf Calendar.timeOf at *
      omega
    have hl := key x h1 h2 h3 h4 h5
    rw [dateRangeOut_some (x := x) ⟨h1, h2, h3, h4, h5⟩ ?_, ← hl, ← h3, ← monday_means h1,
      ← monday_means h2]
    · exact dated_range_means h1.valid h2.valid (h4.trans h5.le)
    · rintro y ⟨g1, g2, g3, g4, g5⟩
      have hy := key y g1 g2 g3 g4 g5
      obtain ⟨xl, xh⟩ := x
      obtain ⟨yl, yh⟩ := y
      simp only at *
      rw [math.calendar.DateRange.mk.injEq]
      exact ⟨day_ext g1.form h1.form (g1.offset.trans h1.offset.symm) (by omega),
        day_ext g2.form h2.form (g2.offset.trans h2.offset.symm) (by omega)⟩
  | none =>
    simp only at hr
    rw [dateRangeOut_none, Meaning.datedRange, ite_eq_right]
    · exact .computation .dateOutOfRange
    · rintro ⟨-, hv⟩
      obtain ⟨e, he, hev⟩ := exists_date hv
      have hm : Calendar.OnMonday e (Calendar.offset d) := by
        have e1 := day_means e
        have e2 := offset_means' e
        rw [he] at e1 e2
        simp only [Meaning.Date.dayOf, Meaning.Date.wall, Meaning.Date.offset,
          Meaning.dayMicros] at e1 e2
        refine ⟨hev, ?_, e2.symm, (Calendar.weekday_monday _).mpr (by omega)⟩
        cases e with
        | Day n o => trivial
        | Instant m o => simp [dateOf] at he
      have e1 := day_means e
      rw [he] at e1
      simp only [Meaning.Date.dayOf, Meaning.Date.wall, Meaning.dayMicros] at e1
      have h1 := hr e hm
      have h2 := hm.offset
      have h3 : Calendar.dayOf d < Calendar.dayOf e := by omega
      exact absurd (Calendar.instant_lt h2.symm h3) (not_lt.mpr h1)
    · rintro x ⟨-, g2, -, -, g5⟩
      exact absurd (hr x.high g2) (not_le.mpr g5)

end Lemma.Proofs
