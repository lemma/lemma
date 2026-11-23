import LemmaVerified.Calendar

/-! Dates and times (`core/src/calendar.rs`): their order, shifts, spans and calendar ranges. -/

open Aeneas Aeneas.Std Result WP

namespace Lemma.Proofs.Calendar

/-! ## What dates are -/

/-- The offset of a date, in minutes. -/
def offset : calendar.Date → Int
  | .Day _ o => o.val
  | .Instant _ o => o.val

/-- The microseconds from 0001-01-01T00:00 to a date, in its offset: to the start of a day. -/
def wall : calendar.Date → Int
  | .Day d _ => d.val * 86400000000
  | .Instant m _ => m.val

theorem wall_day (d o : I64) : wall (.Day d o) = d.val * 86400000000 := rfl
theorem wall_instant (m o : I64) : wall (.Instant m o) = m.val := rfl
theorem offset_day (d o : I64) : offset (.Day d o) = o.val := rfl
theorem offset_instant (m o : I64) : offset (.Instant m o) = o.val := rfl

/-- The instant of a date: its microseconds in UTC. -/
def instant (d : calendar.Date) : Int := wall d - offset d * 60000000

/-- The number of the day a date is in, in its offset. -/
def dayOf (d : calendar.Date) : Int := wall d / 86400000000

/-- The time of day of a date, in microseconds. -/
def timeOf (d : calendar.Date) : Int := wall d % 86400000000

/-- A date is a calendar day. -/
def IsDay : calendar.Date → Prop
  | .Day _ _ => True
  | .Instant _ _ => False

/-- An offset is less than 24 hours either way. -/
def ValidOffset (o : Int) : Prop := -1440 < o ∧ o < 1440

/-- A date is representable: of the years 0001 to 9999 in its offset. -/
structure ValidDate (d : calendar.Date) : Prop where
  low : 0 ≤ wall d
  high : wall d < days * 86400000000
  offset : ValidOffset (offset d)

/-- A time is representable. -/
structure ValidTime (t : calendar.Time) : Prop where
  low : 0 ≤ t.micros.val
  high : t.micros.val < 86400000000
  offset : ValidOffset t.offset.val

/-- A day number is of a day of the calendar. -/
def IsCivil (day : Int) (c : CivilDate) : Prop := c.Valid ∧ (c.number : Int) = day

theorem IsDay.time {d : calendar.Date} (h : IsDay d) : timeOf d = 0 := by
  cases d with
  | Day d o => unfold timeOf; rw [wall_day]; omega
  | Instant m o => exact h.elim

theorem ValidDate.day {d : calendar.Date} (h : ValidDate d) : 0 ≤ dayOf d ∧ dayOf d < days := by
  have := h.low
  have := h.high
  unfold dayOf
  omega

/-- Every representable date is in exactly one day of the calendar. -/
theorem ValidDate.civil {d : calendar.Date} (h : ValidDate d) : ∃! c, IsCivil (dayOf d) c := by
  obtain ⟨h0, h1⟩ := h.day
  obtain ⟨c, hv, hc⟩ := number_bijective.surjOn (a := (dayOf d).toNat)
    (by simp only [Set.mem_Iic]; unfold days at h1; omega)
  have hv : c.Valid := hv
  refine ⟨c, ⟨hv, by omega⟩, fun c' hc' => CivilDate.number_injective hc'.1 hv ?_⟩
  have := hc'.2
  omega

/-- Two dates of one form, offset and wall clock are the same. -/
theorem date_ext {d e : calendar.Date} (hf : IsDay d ↔ IsDay e) (hw : wall d = wall e)
    (ho : offset d = offset e) : d = e := by
  cases d <;> cases e <;> simp only [IsDay, wall_day, wall_instant, offset_day, offset_instant, iff_true, iff_false, not_true] at * <;>
    simp only [calendar.Date.Day.injEq, calendar.Date.Instant.injEq, val_inj] <;> omega

@[step]
theorem is_valid_date_spec (d : calendar.Date) :
    calendar.is_valid_date d ⦃ r => r = true ↔ ValidDate d ⦄ := by
  have key : ValidDate d ↔ (0 ≤ wall d ∧ wall d < days * 86400000000) ∧ ValidOffset (offset d) :=
    ⟨fun h => ⟨⟨h.low, h.high⟩, h.offset⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [key]
  unfold calendar.is_valid_date
  cases d <;> simp only [wall_day, wall_instant, offset_day, offset_instant, days, ValidOffset] <;> step as ⟨b, hb⟩ <;>
    simp at hb <;> split_ifs with h
  · rw [hb] at h
    step as ⟨b', hb'⟩
    rw [hb']
    omega
  · rw [hb] at h
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    omega
  · rw [hb] at h
    step as ⟨b', hb'⟩
    rw [hb']
    omega
  · rw [hb] at h
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    omega

@[step]
theorem is_valid_time_spec (t : calendar.Time) :
    calendar.is_valid_time t ⦃ r => r = true ↔ ValidTime t ⦄ := by
  have key : ValidTime t ↔ (0 ≤ t.micros.val ∧ t.micros.val < 86400000000) ∧
      ValidOffset t.offset.val :=
    ⟨fun h => ⟨⟨h.low, h.high⟩, h.offset⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [key]
  unfold calendar.is_valid_time ValidOffset
  step as ⟨b, hb⟩
  simp at hb
  split_ifs with h
  · rw [hb] at h
    step as ⟨b', hb'⟩
    rw [hb']
    omega
  · rw [hb] at h
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    omega

@[step]
theorem offset_of_spec (d : calendar.Date) :
    calendar.offset_of d ⦃ r => r.val = offset d ⦄ := by
  unfold calendar.offset_of offset
  cases d <;> simp

@[step]
theorem local_of_spec (d : calendar.Date) (h : ValidDate d) :
    calendar.local_of d ⦃ r => r.val = wall d ⦄ := by
  have := h.low
  have := h.high
  unfold calendar.local_of
  cases d with
  | Day day o =>
    simp only [wall_day, days] at *
    have hd : 0 ≤ day.val ∧ day.val < 3652059 := by omega
    step as ⟨r, hr⟩
    rw [hr, DAY_val]
  | Instant m o => simp only [spec_ok, wall_instant]

@[step]
theorem day_of_spec (d : calendar.Date) (h : ValidDate d) :
    calendar.day_of d ⦃ r => r.val = dayOf d ⦄ := by
  have := h.low
  unfold calendar.day_of dayOf
  cases d with
  | Day day o =>
    simp only [wall_day, spec_ok] at *
    omega
  | Instant m o =>
    simp only [wall_instant] at *
    step with div_spec as ⟨r, hr⟩
    rw [hr, DAY_val]

@[step]
theorem instant_of_spec (d : calendar.Date) (h : ValidDate d) :
    calendar.instant_of d ⦃ r => r.val = instant d ⦄ := by
  obtain ⟨h1, h2, h3⟩ := id h
  unfold days at h2
  unfold ValidOffset at h3
  unfold calendar.instant_of instant
  step as ⟨w, hw⟩
  step as ⟨o, ho⟩
  step as ⟨m, hm⟩
  step as ⟨r, hr⟩
  rw [hr, hw, hm, ho, MINUTE_val]

/-! ## Order -/

/-- What an order says about two integers. -/
def Orders (o : calendar.Order) (a b : Int) : Prop :=
  match o with
  | .Less => a < b
  | .Equal => a = b
  | .Greater => b < a

/-- An order is determined by the integers. -/
theorem Orders.unique {o o' : calendar.Order} {a b : Int} (h : Orders o a b)
    (h' : Orders o' a b) : o = o' := by
  cases o <;> cases o' <;> simp only [Orders] at * <;> omega

/-- The reverse of an order. -/
def reverse : calendar.Order → calendar.Order
  | .Less => .Greater
  | .Equal => .Equal
  | .Greater => .Less

theorem Orders.reverse {o : calendar.Order} {a b : Int} (h : Orders o a b) :
    Orders (reverse o) b a := by
  cases o <;> simp only [Orders, Calendar.reverse] at * <;> omega

@[step]
theorem compare_spec (a b : I64) : calendar.compare a b ⦃ o => Orders o a.val b.val ⦄ := by
  unfold calendar.compare
  split_ifs <;> simp [Orders] <;> scalar_tac

/-- Dates are ordered as instants. -/
@[step]
theorem compare_dates_spec (a b : calendar.Date) (ha : ValidDate a) (hb : ValidDate b) :
    calendar.compare_dates a b ⦃ o => Orders o (instant a) (instant b) ⦄ := by
  unfold calendar.compare_dates
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [← hi, ← hj]
  step as ⟨o, ho⟩
  exact ho

/-- The order of dates in Rust is the order of their instants. -/
theorem compare_dates_iff {a b : calendar.Date} (ha : ValidDate a) (hb : ValidDate b)
    (o : calendar.Order) : calendar.compare_dates a b = ok o ↔ Orders o (instant a) (instant b) := by
  obtain ⟨o', h, ho⟩ := spec_imp_exists (compare_dates_spec a b ha hb)
  rw [h]
  constructor
  · intro h'
    rw [ok.injEq] at h'
    rw [← h']
    exact ho
  · intro h'
    rw [h'.unique ho]

/-- A date is at or before another. -/
def AtOrBefore (a b : calendar.Date) : Prop :=
  calendar.compare_dates a b = ok .Less ∨ calendar.compare_dates a b = ok .Equal

theorem atOrBefore_iff {a b : calendar.Date} (ha : ValidDate a) (hb : ValidDate b) :
    AtOrBefore a b ↔ instant a ≤ instant b := by
  unfold AtOrBefore
  rw [compare_dates_iff ha hb, compare_dates_iff ha hb]
  unfold Orders
  omega

theorem compare_dates_refl {a : calendar.Date} (h : ValidDate a) :
    calendar.compare_dates a a = ok .Equal :=
  (compare_dates_iff h h _).mpr rfl

theorem compare_dates_reverse {a b : calendar.Date} (ha : ValidDate a) (hb : ValidDate b)
    {o : calendar.Order} (h : calendar.compare_dates a b = ok o) :
    calendar.compare_dates b a = ok (reverse o) :=
  (compare_dates_iff hb ha _).mpr ((compare_dates_iff ha hb _).mp h).reverse

theorem atOrBefore_trans {a b c : calendar.Date} (ha : ValidDate a) (hb : ValidDate b)
    (hc : ValidDate c) (h : AtOrBefore a b) (h' : AtOrBefore b c) : AtOrBefore a c := by
  rw [atOrBefore_iff] at * <;> first | assumption | omega

theorem atOrBefore_total {a b : calendar.Date} (ha : ValidDate a) (hb : ValidDate b) :
    AtOrBefore a b ∨ AtOrBefore b a := by
  rw [atOrBefore_iff ha hb, atOrBefore_iff hb ha]
  omega

/-- Dates are equal when they are the same instant. -/
@[step]
theorem same_instant_spec (a b : calendar.Date) (ha : ValidDate a) (hb : ValidDate b) :
    calendar.same_instant a b ⦃ r => r = true ↔ instant a = instant b ⦄ := by
  unfold calendar.same_instant
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [← hi, ← hj]
  simp [val_inj]

/-- Dates are equal exactly when each is at or before the other. -/
theorem same_instant_law {a b : calendar.Date} (ha : ValidDate a) (hb : ValidDate b) :
    calendar.same_instant a b = ok true ↔ AtOrBefore a b ∧ AtOrBefore b a := by
  obtain ⟨r, h, hr⟩ := spec_imp_exists (same_instant_spec a b ha hb)
  rw [h, atOrBefore_iff ha hb, atOrBefore_iff hb ha, ok.injEq, hr]
  omega

/-- A calendar day is the instant its day starts. -/
theorem day_is_start (d o m : I64) (h : m.val = d.val * 86400000000) :
    instant (.Day d o) = instant (.Instant m o) := by
  simp only [instant, wall_day, wall_instant, offset_day, offset_instant, h]

/-- Times are ordered when their offsets are equal. -/
@[step]
theorem compare_times_spec (a b : calendar.Time) :
    calendar.compare_times a b ⦃ r =>
      match r with
      | some o => a.offset.val = b.offset.val ∧ Orders o a.micros.val b.micros.val
      | none => a.offset.val ≠ b.offset.val ⦄ := by
  unfold calendar.compare_times
  split_ifs with h <;> rw [val_inj] at h
  · step as ⟨o, ho⟩
    exact ⟨h, ho⟩
  · simpa only [spec_ok] using h

/-- The order of times in Rust. -/
theorem compare_times_iff (a b : calendar.Time) (o : calendar.Order) :
    calendar.compare_times a b = ok (some o) ↔
      a.offset.val = b.offset.val ∧ Orders o a.micros.val b.micros.val := by
  obtain ⟨r, h, hr⟩ := spec_imp_exists (compare_times_spec a b)
  rw [h]
  cases r with
  | none => simp only [ok.injEq, reduceCtorEq, false_iff]; exact fun h' => hr h'.1
  | some o' =>
    simp only [ok.injEq, Option.some.injEq]
    constructor
    · rintro rfl
      exact hr
    · exact fun h' => hr.2.unique h'.2

theorem compare_times_refl (a : calendar.Time) :
    calendar.compare_times a a = ok (some .Equal) :=
  (compare_times_iff a a _).mpr ⟨rfl, rfl⟩

theorem compare_times_reverse {a b : calendar.Time} {o : calendar.Order}
    (h : calendar.compare_times a b = ok (some o)) :
    calendar.compare_times b a = ok (some (reverse o)) := by
  obtain ⟨h1, h2⟩ := (compare_times_iff a b o).mp h
  exact (compare_times_iff b a _).mpr ⟨h1.symm, h2.reverse⟩

/-- A time is at or before another: their order is defined. -/
def TimeAtOrBefore (a b : calendar.Time) : Prop :=
  calendar.compare_times a b = ok (some .Less) ∨ calendar.compare_times a b = ok (some .Equal)

theorem timeAtOrBefore_iff (a b : calendar.Time) :
    TimeAtOrBefore a b ↔ a.offset.val = b.offset.val ∧ a.micros.val ≤ b.micros.val := by
  unfold TimeAtOrBefore
  rw [compare_times_iff, compare_times_iff]
  unfold Orders
  omega

theorem timeAtOrBefore_trans {a b c : calendar.Time} (h : TimeAtOrBefore a b)
    (h' : TimeAtOrBefore b c) : TimeAtOrBefore a c := by
  rw [timeAtOrBefore_iff] at *
  omega

/-- Times of one offset are ordered. -/
theorem timeAtOrBefore_total {a b : calendar.Time} (h : a.offset.val = b.offset.val) :
    TimeAtOrBefore a b ∨ TimeAtOrBefore b a := by
  rw [timeAtOrBefore_iff, timeAtOrBefore_iff]
  omega

/-- Times are equal when their offsets and times of day are. -/
@[step]
theorem same_time_spec (a b : calendar.Time) :
    calendar.same_time a b ⦃ r => r = true ↔ a = b ⦄ := by
  obtain ⟨m, o⟩ := a
  obtain ⟨m', o'⟩ := b
  unfold calendar.same_time
  simp only [calendar.Time.mk.injEq]
  split_ifs with h
  · simp [h]
  · simp [h]

/-! ## Durations -/

@[step]
theorem stays_below_spec (number change limit : I64) (h : 0 ≤ number.val)
    (h' : number.val < limit.val) :
    calendar.stays_below number change limit ⦃ r =>
      r = true ↔ 0 ≤ number.val + change.val ∧ number.val + change.val < limit.val ⦄ := by
  unfold calendar.stays_below
  step as ⟨i, hi⟩
  split_ifs with hc
  · step as ⟨j, hj⟩
    simp; scalar_tac
  · simp; scalar_tac

/-- A date moved by microseconds is the instant that long after it, in its offset, and is
refused exactly when that is not representable. -/
@[step]
theorem shift_micros_spec (d : calendar.Date) (n : I64) (h : ValidDate d) :
    calendar.shift_micros d n ⦃ r =>
      match r with
      | some s => ValidDate s ∧ ¬ IsDay s ∧ offset s = offset d ∧ instant s = instant d + n.val
      | none => ∀ s, ValidDate s → offset s = offset d → instant s ≠ instant d + n.val ⦄ := by
  have hl := h.low
  have hh := h.high
  unfold days at hh
  unfold calendar.shift_micros
  step as ⟨w, hw⟩
  step as ⟨b, hb⟩
  simp only [MICROS_val] at hb
  split_ifs with hc
  · rw [hb] at hc
    step as ⟨m, hm⟩
    step as ⟨o, ho⟩
    simp only [IsDay, not_false_eq_true, true_and]
    have hi : instant (.Instant m o) = instant d + n.val := by
      simp only [instant, wall_instant, offset_instant] at *
      omega
    refine ⟨⟨?_, ?_, ?_⟩, ho, hi⟩
    · rw [wall_instant]; omega
    · simp only [wall_instant, days]; omega
    · rw [offset_instant, ho]; exact h.offset
  · rw [hb] at hc
    simp only [spec_ok]
    intro s hs ho he
    have := hs.low
    have := hs.high
    unfold days at this
    simp only [instant] at he
    rw [ho] at he
    omega

/-- `shift_micros` accepts exactly the microseconds that stay in the years 0001 to 9999, in the
offset of the date. -/
theorem shift_micros_accepts (d : calendar.Date) (n : I64) (h : ValidDate d) :
    (∃ s, calendar.shift_micros d n = ok (some s)) ↔
      -wall d ≤ n.val ∧ n.val < 315537897600000000 - wall d := by
  obtain ⟨r, hr, hrv⟩ := spec_imp_exists (shift_micros_spec d n h)
  rw [hr]
  cases r with
  | some s =>
    obtain ⟨hs, -, ho, hi⟩ := hrv
    have h1 := hs.low
    have h2 := hs.high
    unfold days at h2
    simp only [instant] at hi
    rw [ho] at hi
    exact ⟨fun _ => by omega, fun _ => ⟨s, rfl⟩⟩
  | none =>
    simp only [ok.injEq, reduceCtorEq, exists_false, false_iff]
    intro hc
    obtain ⟨m, hm⟩ : ∃ m : I64, m.val = wall d + n.val :=
      ⟨IScalar.ofIntCore (wall d + n.val) (by scalar_tac), by simp⟩
    obtain ⟨o, hov⟩ : ∃ o : I64, o.val = offset d := by
      cases d <;> exact ⟨_, rfl⟩
    refine hrv (.Instant m o) ⟨?_, ?_, ?_⟩ ?_ ?_ <;>
      simp only [wall_instant, offset_instant, instant, days] <;>
      first | omega | (rw [hov]; exact h.offset)

/-- A date moved by one microsecond is the least date after it, and is refused only when no
date in its offset is after it. -/
theorem shift_micros_one (d : calendar.Date) (h : ValidDate d) :
    calendar.shift_micros d 1#i64 ⦃ r =>
      match r with
      | some s => ValidDate s ∧ offset s = offset d ∧ instant d < instant s ∧
          ∀ e, instant d < instant e → instant s ≤ instant e
      | none => ∀ e, ValidDate e → offset e = offset d → instant e ≤ instant d ⦄ := by
  step as ⟨r, hr⟩
  cases r with
  | some s =>
    obtain ⟨hv, -, ho, hi⟩ := hr
    refine ⟨hv, ho, by omega, fun e he => by omega⟩
  | none =>
    simp only at hr ⊢
    intro e he ho
    by_contra hc
    have h1 := h.low
    have h2 := he.high
    have h3 := h.offset
    simp only [instant] at hc
    rw [ho] at hc
    obtain ⟨m, hm⟩ : ∃ m : I64, m.val = wall d + 1 :=
      ⟨IScalar.ofIntCore (wall d + 1) (by unfold days at h2; scalar_tac), by simp⟩
    obtain ⟨o, hov⟩ : ∃ o : I64, o.val = offset d := by
      cases d <;> exact ⟨_, rfl⟩
    refine hr (.Instant m o) ⟨?_, ?_, ?_⟩ ?_ ?_ <;>
      simp only [wall_instant, offset_instant, instant] <;>
      first | omega | (rw [hov]; exact h3)

/-- The microseconds from one date to another. -/
@[step]
theorem span_micros_spec (a b : calendar.Date) (ha : ValidDate a) (hb : ValidDate b) :
    calendar.span_micros a b ⦃ n => n.val = instant b - instant a ⦄ := by
  have bound : ∀ d, ValidDate d → -86400000000 < instant d ∧
      instant d < 3652059 * 86400000000 + 86400000000 := by
    rintro d ⟨h1, h2, h3⟩
    unfold ValidOffset at h3
    unfold days at h2
    unfold instant
    omega
  have := bound a ha
  have := bound b hb
  unfold calendar.span_micros
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨n, hn⟩
  rw [hn, hi, hj]

/-- For dates `s`, `b` and `t` in that order, where `t` has the offset of `s`, `s` moved by
the microseconds from `s` to `b` is a date equal to `b`. -/
theorem shift_span {s b t : calendar.Date} (hs : ValidDate s) (hb : ValidDate b)
    (ht : ValidDate t) (ho : offset t = offset s) (hsb : AtOrBefore s b) (hbt : AtOrBefore b t) :
    ∃ n r, calendar.span_micros s b = ok n ∧ calendar.shift_micros s n = ok (some r) ∧
      ValidDate r ∧ offset r = offset s ∧ calendar.same_instant r b = ok true := by
  rw [atOrBefore_iff hs hb] at hsb
  rw [atOrBefore_iff hb ht] at hbt
  obtain ⟨n, hn, hnv⟩ := spec_imp_exists (span_micros_spec s b hs hb)
  obtain ⟨r, hr, hrv⟩ := spec_imp_exists (shift_micros_spec s n hs)
  cases r with
  | some r =>
    obtain ⟨hv, -, hro, hi⟩ := hrv
    refine ⟨n, r, hn, hr, hv, hro, ?_⟩
    rw [same_instant_law hv hb, atOrBefore_iff hv hb, atOrBefore_iff hb hv]
    omega
  | none =>
    exfalso
    have h1 := hs.low
    have h2 := ht.high
    simp only [instant] at hsb hbt hnv
    rw [ho] at hbt
    obtain ⟨m, hm⟩ : ∃ m : I64, m.val = wall s + n.val :=
      ⟨IScalar.ofIntCore (wall s + n.val) (by unfold days at h2; scalar_tac), by simp⟩
    obtain ⟨o, hov⟩ : ∃ o : I64, o.val = offset s := by
      cases s <;> exact ⟨_, rfl⟩
    refine hrv (.Instant m o) ⟨?_, ?_, ?_⟩ ?_ ?_ <;>
      simp only [wall_instant, offset_instant, instant] <;>
      first | omega | (rw [hov]; exact hs.offset)

/-- The time of day of a date, with its offset. -/
@[step]
theorem to_time_spec (d : calendar.Date) (h : ValidDate d) :
    calendar.to_time d ⦃ t => ValidTime t ∧ t.micros.val = timeOf d ∧
      t.offset.val = offset d ∧ (IsDay d → t.micros.val = 0) ⦄ := by
  have hl := h.low
  unfold calendar.to_time
  step as ⟨w, hw⟩
  step with rem_spec as ⟨m, hm⟩
  step as ⟨o, ho⟩
  rw [hw, DAY_val] at hm
  have ht : m.val = timeOf d := hm
  refine ⟨⟨?_, ?_, ?_⟩, ht, ho, fun hd => by rw [ht, hd.time]⟩
  · simp only; omega
  · simp only; omega
  · simp only; rw [ho]; exact h.offset

end Lemma.Proofs.Calendar
