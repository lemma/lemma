import LemmaVerified.CalendarDates

/-! Months and calendar ranges (`core/src/calendar.rs`). -/

open Aeneas Aeneas.Std Result WP

namespace Lemma.Proofs.Calendar

/-! ## Moving by months -/

/-- A day of the calendar moved by months: the same day of the month, or its last. -/
def CivilDate.plusMonths (c : CivilDate) (n : Int) : CivilDate :=
  let months := 12 * ((c.year : Int) - 1) + (c.month - 1) + n
  let year := (months / 12 + 1).toNat
  let month := (months % 12 + 1).toNat
  ⟨year, month, min c.day (monthLength year month)⟩

/-- The day `rest` days into a month, or its last. -/
def clamped (target rest : Int) : Int := monthStart target + min rest (lengthOf target - 1)

theorem clamped_inMonth {m r : Int} (hm : 0 ≤ m) (hr : 0 ≤ r) : InMonth m (clamped m r) := by
  have := monthStart_succ m hm
  have := lengthOf_bounds m
  unfold InMonth clamped
  omega

theorem clamped_self {m d : Int} (hm : 0 ≤ m) (h : InMonth m d) :
    clamped m (d - monthStart m) = d := by
  have := monthStart_succ m hm
  unfold InMonth at h
  unfold clamped
  omega

theorem IsCivil.inMonth {d : Int} {c : CivilDate} (h : IsCivil d c) :
    InMonth c.months d ∧ 0 ≤ c.months ∧ c.months < 119988 :=
  ⟨h.2 ▸ h.1.inMonth, h.1.months⟩

/-- The first day of a month. -/
theorem first_civil {m : Int} (h : 0 ≤ m) (h' : m < 119988) :
    IsCivil (monthStart m) (civilAt m 0) := by
  have := lengthOf_bounds m
  refine ⟨civilAt_valid ⟨h, h'⟩ (by omega), ?_⟩
  rw [civilAt_number ⟨h, h'⟩ (by omega), add_zero]

/-- The clamped day is the day of the calendar moved by months. -/
theorem clamped_civil {d n : Int} {c : CivilDate} (h : IsCivil d c) (h0 : 0 ≤ c.months + n)
    (h1 : c.months + n < 119988) :
    IsCivil (clamped (c.months + n) (d - monthStart c.months)) (c.plusMonths n) := by
  have hl := lengthOf_bounds (c.months + n)
  have hn := CivilDate.number_eq h.1
  have hd := h.1.day
  have hm := h.2
  have he : c.plusMonths n = civilAt (c.months + n)
      (min (d - monthStart c.months) (lengthOf (c.months + n) - 1)) := by
    simp only [CivilDate.plusMonths, civilAt, CivilDate.mk.injEq]
    refine ⟨rfl, rfl, ?_⟩
    have hl' : (monthLength ((c.months + n) / 12 + 1).toNat ((c.months + n) % 12 + 1).toNat : Int)
        = lengthOf (c.months + n) := rfl
    change min c.day (monthLength ((c.months + n) / 12 + 1).toNat
      ((c.months + n) % 12 + 1).toNat) = _
    omega
  rw [he]
  refine ⟨civilAt_valid ⟨h0, h1⟩ (by omega), ?_⟩
  rw [civilAt_number ⟨h0, h1⟩ (by omega)]
  rfl

/-- A day moved by months out of the calendar is not a day of it. -/
theorem plusMonths_out {c : CivilDate} {n : Int}
    (h : ¬ (0 ≤ c.months + n ∧ c.months + n < 119988)) : ¬ (c.plusMonths n).Valid := by
  intro hv
  have hy := hv.year
  apply h
  have he : (c.plusMonths n).year = ((c.months + n) / 12 + 1).toNat := rfl
  omega

@[step]
theorem clamped_day_spec (target rest : I64) (h : 0 ≤ target.val) (h' : target.val < 200000)
    (hr : 0 ≤ rest.val) :
    calendar.clamped_day target rest ⦃ r => r.val = clamped target.val rest.val ⦄ := by
  have := monthStart_bounds h
  have := lengthOf_bounds target.val
  unfold calendar.clamped_day clamped
  step as ⟨s, hs⟩
  step as ⟨l, hl⟩
  step as ⟨l', hl'⟩
  step as ⟨k, hk⟩
  have : 0 ≤ k.val ∧ k.val ≤ 31 := by omega
  step as ⟨r, hr⟩
  omega

@[step]
theorem moved_day_spec (m : Int) (day n : I64) (hm : 0 ≤ m) (hd : InMonth m day.val)
    (hv : day.val < days) (h0 : 0 ≤ m + n.val) (h1 : m + n.val < 119988) :
    calendar.moved_day day n ⦃ r => r.val = clamped (m + n.val) (day.val - monthStart m) ⦄ := by
  have hb := (hd.bounds hm).1
  unfold days at hv
  unfold calendar.moved_day
  step as ⟨k, hk0, hk1, hk⟩
  have hkm := hk.unique hk0 hm hd
  have := monthStart_nonneg hm
  have := hd.1
  step as ⟨t, ht⟩
  step as ⟨s, hs⟩
  rw [hkm] at hs
  step as ⟨r, hr⟩
  step as ⟨x, hx⟩
  rw [hx, hr, ht, hs, hkm]

/-- A date moved by months keeps its form, offset and time of day. -/
structure Moved (d s : calendar.Date) (m n : Int) : Prop where
  valid : ValidDate s
  form : IsDay s ↔ IsDay d
  offset : offset s = offset d
  time : timeOf s = timeOf d
  day : dayOf s = clamped (m + n) (dayOf d - monthStart m)

theorem Moved.inMonth {d s : calendar.Date} {m n : Int} (h : Moved d s m n)
    (hd : InMonth m (dayOf d)) (h0 : 0 ≤ m + n) : InMonth (m + n) (dayOf s) := by
  rw [h.day]
  exact clamped_inMonth h0 (by have := hd.1; omega)

@[step]
theorem moved_spec (m : Int) (d : calendar.Date) (n : I64) (hm : 0 ≤ m) (hd : ValidDate d)
    (hi : InMonth m (dayOf d)) (h0 : 0 ≤ m + n.val) (h1 : m + n.val < 119988) :
    calendar.moved d n ⦃ s => Moved d s m n.val ⦄ := by
  have hday := hd.day
  have hr := hi.1
  have hc := ((clamped_inMonth (r := dayOf d - monthStart m) h0 (by omega)).bounds h0)
  have hc' := hc.2.mpr h1
  have hl := hd.low
  unfold calendar.moved
  cases d with
  | Day day o =>
    have he : dayOf (.Day day o) = day.val := by unfold dayOf; rw [wall_day]; omega
    rw [he] at hi hday hc hc'
    step with moved_day_spec m day n hm hi hday.2 h0 h1 as ⟨r, hrv⟩
    rw [← hrv] at hc hc'
    have he' : dayOf (.Day r o) = r.val := by unfold dayOf; rw [wall_day]; omega
    refine ⟨⟨?_, ?_, ?_⟩, Iff.rfl, rfl, ?_, ?_⟩
    · rw [wall_day]; omega
    · rw [wall_day]; omega
    · exact hd.offset
    · unfold timeOf; rw [wall_day, wall_day]; omega
    · rw [he', hrv, he]
  | Instant micros o =>
    have he : dayOf (.Instant micros o) = micros.val / 86400000000 := rfl
    rw [he] at hi hday hc hc'
    rw [wall_instant] at hl
    step with div_spec as ⟨q, hq⟩
    rw [DAY_val] at hq
    rw [← hq] at hi hday hc hc'
    step with moved_day_spec m q n hm hi hday.2 h0 h1 as ⟨r, hrv⟩
    rw [← hrv] at hc hc'
    unfold days at hc'
    step as ⟨p, hp⟩
    step with rem_spec as ⟨t, ht⟩
    rw [DAY_val] at hp ht
    have : 0 ≤ t.val ∧ t.val < 86400000000 := by omega
    step as ⟨x, hx⟩
    have he' : dayOf (.Instant x o) = r.val := by unfold dayOf; rw [wall_instant]; omega
    refine ⟨⟨?_, ?_, ?_⟩, Iff.rfl, rfl, ?_, ?_⟩
    · rw [wall_instant]; omega
    · rw [wall_instant]; unfold days; omega
    · exact hd.offset
    · unfold timeOf; rw [wall_instant, wall_instant]; omega
    · rw [he', hrv, he, ← hq]

/-- `shift_months`, for the month `m` that the date is in. -/
theorem shift_months_in (m : Int) (d : calendar.Date) (n : I64) (hm : 0 ≤ m) (hd : ValidDate d)
    (hi : InMonth m (dayOf d)) :
    calendar.shift_months d n ⦃ r =>
      match r with
      | some s => 0 ≤ m + n.val ∧ m + n.val < 119988 ∧ Moved d s m n.val
      | none => ¬ (0 ≤ m + n.val ∧ m + n.val < 119988) ⦄ := by
  have hday := hd.day
  have hb := (hi.bounds hm).2.mp hday.2
  unfold days at hday
  unfold calendar.shift_months
  step as ⟨x, hx⟩
  step as ⟨k, hk0, hk1, hk⟩
  rw [hx] at hk
  have hkm := hk.unique hk0 hm hi
  step as ⟨b, hb⟩
  rw [MONTHS_val, hkm] at hb
  split_ifs with hc
  · rw [hb] at hc
    step with moved_spec m as ⟨s, hs⟩
    exact ⟨hc.1, hc.2, hs⟩
  · rw [hb] at hc
    simpa only [spec_ok] using hc

/-- A date moved by months is in the day of the calendar moved by months, the last day of the
month at most, with its form, offset and time of day. It is refused exactly when that day is
not representable. -/
@[step]
theorem shift_months_spec (d : calendar.Date) (n : I64) (hd : ValidDate d) :
    calendar.shift_months d n ⦃ r => ∀ c, IsCivil (dayOf d) c →
      match r with
      | some s => ValidDate s ∧ IsCivil (dayOf s) (c.plusMonths n.val) ∧
          (IsDay s ↔ IsDay d) ∧ offset s = offset d ∧ timeOf s = timeOf d
      | none => ¬ (c.plusMonths n.val).Valid ⦄ := by
  obtain ⟨c, hc, hu⟩ := hd.civil
  obtain ⟨hi, hm, -⟩ := hc.inMonth
  step with shift_months_in c.months as ⟨r, hr⟩
  rename_i c' hc'
  rw [hu c' hc']
  cases r with
  | some s =>
    obtain ⟨h0, h1, h⟩ := hr
    refine ⟨h.valid, ?_, h.form, h.offset, h.time⟩
    rw [h.day]
    exact clamped_civil hc h0 h1
  | none => exact plusMonths_out hr

/-- `shift_months` accepts exactly the months that stay in the years 0001 to 9999. -/
theorem shift_months_accepts (d : calendar.Date) (n : I64) (hd : ValidDate d) {c : CivilDate}
    (hc : IsCivil (dayOf d) c) :
    (∃ s, calendar.shift_months d n = ok (some s)) ↔
      -(12 * ((c.year : Int) - 1) + (c.month - 1)) ≤ n.val ∧
        n.val < 119988 - (12 * ((c.year : Int) - 1) + (c.month - 1)) := by
  obtain ⟨hi, hm, -⟩ := hc.inMonth
  obtain ⟨r, hr, hrv⟩ := spec_imp_exists (shift_months_in c.months d n hm hd hi)
  rw [hr]
  unfold CivilDate.months at hrv
  cases r with
  | some s =>
    obtain ⟨h0, h1, -⟩ := hrv
    exact ⟨fun _ => by omega, fun _ => ⟨s, rfl⟩⟩
  | none =>
    simp only [ok.injEq, reduceCtorEq, exists_false, false_iff]
    intro h
    exact hrv (by omega)

/-- What `shift_months` returns, for the month that the date is in. -/
theorem shift_months_some {d s : calendar.Date} {n : I64} {m : Int} (hm : 0 ≤ m)
    (hd : ValidDate d) (hi : InMonth m (dayOf d))
    (h : calendar.shift_months d n = ok (some s)) :
    0 ≤ m + n.val ∧ m + n.val < 119988 ∧ Moved d s m n.val := by
  obtain ⟨r, hr, hp⟩ := spec_imp_exists (shift_months_in m d n hm hd hi)
  rw [h, ok.injEq] at hr
  rw [← hr] at hp
  exact hp

/-- Days order dates of one offset. -/
theorem instant_lt {s t : calendar.Date} (ho : offset s = offset t) (h : dayOf s < dayOf t) :
    instant s < instant t := by
  unfold instant dayOf at *
  omega

/-- More months are a later instant. -/
theorem shift_months_lt {d s t : calendar.Date} {m n : I64} (hd : ValidDate d)
    (hs : calendar.shift_months d m = ok (some s)) (ht : calendar.shift_months d n = ok (some t))
    (h : m.val < n.val) : instant s < instant t := by
  obtain ⟨c, hc, -⟩ := hd.civil
  obtain ⟨hi, hm, -⟩ := hc.inMonth
  obtain ⟨hs0, -, hs⟩ := shift_months_some hm hd hi hs
  obtain ⟨ht0, -, ht⟩ := shift_months_some hm hd hi ht
  exact instant_lt (by rw [hs.offset, ht.offset])
    ((hs.inMonth hi hs0).lt (ht.inMonth hi ht0) hs0 (by omega))

/-- Moving by months is monotone. -/
theorem shift_months_mono {d s t : calendar.Date} {m n : I64} (hd : ValidDate d)
    (hs : calendar.shift_months d m = ok (some s)) (ht : calendar.shift_months d n = ok (some t))
    (h : m.val ≤ n.val) : instant s ≤ instant t := by
  rcases eq_or_lt_of_le h with he | hl
  · rw [(val_inj m n).mpr he, ht, ok.injEq, Option.some.injEq] at hs
    rw [hs]
  · exact (shift_months_lt hd hs ht hl).le

/-- A date moved by no months is the same date. -/
theorem shift_months_zero (d : calendar.Date) (hd : ValidDate d) :
    calendar.shift_months d 0#i64 = ok (some d) := by
  obtain ⟨c, hc, -⟩ := hd.civil
  obtain ⟨hi, hm, hm'⟩ := hc.inMonth
  obtain ⟨r, hr, hp⟩ := spec_imp_exists (shift_months_in c.months d 0#i64 hm hd hi)
  rw [hr]
  cases r with
  | none => exact (hp ⟨by simpa using hm, by simpa using hm'⟩).elim
  | some s =>
    obtain ⟨-, -, h⟩ := hp
    have hday := h.day
    have hz : ((0#i64 : I64).val : Int) = 0 := rfl
    rw [hz, add_zero, clamped_self hm hi] at hday
    have htime := h.time
    unfold dayOf at hday
    unfold timeOf at htime
    rw [date_ext h.form (by omega) h.offset]

/-! ## Whole months between dates -/

@[step]
theorem local_in_spec (d : calendar.Date) (o : I64) (hd : ValidDate d) (ho : ValidOffset o.val) :
    calendar.local_in d o ⦃ r =>
      r.val = min (instant d + o.val * 60000000) (315537897600000000 - 1) ⦄ := by
  have h1 := hd.low
  have h2 := hd.high
  have h3 := hd.offset
  unfold days at h2
  unfold ValidOffset at *
  have : -86400000000 < instant d ∧ instant d < 400000000000000000 := by
    unfold instant; omega
  unfold calendar.local_in
  step as ⟨i, hi⟩
  step as ⟨x, hx⟩
  rw [MINUTE_val] at hx
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  step as ⟨r, hr⟩
  rw [MICROS_val] at hz
  rw [hr, hy, hz, hi, hx]

/-- The whole months from a date to a later microsecond in its offset. -/
theorem span_until_spec (m k : Int) (d : calendar.Date) (limit : I64) (hm : 0 ≤ m) (hk : 0 ≤ k)
    (hd : ValidDate d) (hi : InMonth m (dayOf d)) (hl : wall d ≤ limit.val)
    (hl' : limit.val < 315537897600000000) (hki : InMonth k (limit.val / 86400000000)) :
    calendar.span_until d limit ⦃ n => 0 ≤ n.val ∧ n.val ≤ k - m ∧
      (n.val = k - m ∨ n.val = k - m - 1) ∧
      (∃ s, calendar.shift_months d n = ok (some s) ∧ wall s ≤ limit.val) ∧
      (n.val = k - m ∨ ∃ g s, calendar.shift_months d g = ok (some s) ∧ g.val = k - m ∧
        limit.val < wall s) ⦄ := by
  have h0 := hd.low
  have hday := hd.day
  unfold days at hday
  have hb := (hi.bounds hm).2.mp hd.day.2
  have hkb := (hki.bounds hk).2.mp (by unfold days; omega)
  have hmk : m ≤ k := hi.le hki hk (by unfold dayOf; omega)
  unfold calendar.span_until calendar.span_by_guess
  step with div_spec as ⟨q, hq⟩
  rw [DAY_val] at hq
  step as ⟨kr, hkr0, hkr1, hkr⟩
  rw [hq] at hkr
  have hke := hkr.unique hkr0 hk hki
  step as ⟨x, hx⟩
  step as ⟨mr, hmr0, hmr1, hmr⟩
  rw [hx] at hmr
  have hme := hmr.unique hmr0 hm hi
  step as ⟨g, hg⟩
  rw [hke, hme] at hg
  obtain ⟨s, hs, hsv⟩ := spec_imp_exists
    (shift_months_in m d g hm hd hi)
  cases s with
  | none => exact (hsv (by omega)).elim
  | some s =>
    obtain ⟨-, -, hmv⟩ := hsv
    have hmoved : calendar.moved d g = ok s := by
      obtain ⟨s', hs', hsm⟩ := spec_imp_exists
        (moved_spec m d g hm hd hi (by omega) (by omega))
      rw [hs', date_ext (hsm.form.trans hmv.form.symm) ?_ (hsm.offset.trans hmv.offset.symm)]
      have h1 := hsm.day.trans hmv.day.symm
      have h2 := hsm.time.trans hmv.time.symm
      unfold dayOf at h1
      unfold timeOf at h2
      omega
    rw [hmoved]
    have hvs := hmv.valid
    step as ⟨w, hw⟩
    split_ifs with hc
    · simp only [spec_ok]
      exact ⟨by omega, by omega, Or.inl hg, ⟨s, hs, by scalar_tac⟩, Or.inl hg⟩
    · have hw' : limit.val < wall s := by scalar_tac
      have hne : g.val ≠ 0 := by
        intro hz
        have hz' : g = 0#i64 := (val_inj _ _).mpr hz
        rw [hz', shift_months_zero d hd, ok.injEq, Option.some.injEq] at hs
        rw [← hs] at hw'
        omega
      step as ⟨n, hn⟩
      obtain ⟨t, ht, htv⟩ := spec_imp_exists (shift_months_in m d n hm hd hi)
      cases t with
      | none => exact (htv (by omega)).elim
      | some t =>
        obtain ⟨ht0, -, htm⟩ := htv
        have := (htm.inMonth hi ht0).lt hki ht0 (by omega)
        unfold dayOf at this
        exact ⟨by omega, by omega, by omega, ⟨t, ht, by omega⟩, Or.inr ⟨g, s, hs, hg, hw'⟩⟩

/-- The whole months from one date to another that is not before it: the greatest number of
months by which the first is still at or before the other, among the representable dates. -/
@[step]
theorem span_months_spec (a b : calendar.Date) (ha : ValidDate a) (hb : ValidDate b)
    (h : AtOrBefore a b) :
    calendar.span_months a b ⦃ n => 0 ≤ n.val ∧
      (∃ s, calendar.shift_months a n = ok (some s) ∧ AtOrBefore s b) ∧
      ∀ m s, calendar.shift_months a m = ok (some s) → AtOrBefore s b → m.val ≤ n.val ⦄ := by
  rw [atOrBefore_iff ha hb] at h
  obtain ⟨c, hc, -⟩ := ha.civil
  obtain ⟨hi, hm, -⟩ := hc.inMonth
  have hah := ha.high
  have hal := ha.low
  unfold days at hah
  unfold calendar.span_months
  step as ⟨o, ho⟩
  step with local_in_spec b o hb (by rw [ho]; exact ha.offset) as ⟨limit, hlimit⟩
  rw [ho] at hlimit
  have hl : wall a ≤ limit.val := by
    unfold instant at h hlimit
    omega
  obtain ⟨q, hq⟩ : ∃ q : I64, q.val = limit.val / 86400000000 :=
    ⟨IScalar.ofIntCore (limit.val / 86400000000) (by scalar_tac), by simp⟩
  obtain ⟨k, hkq⟩ := spec_imp_exists (month_of_spec q (by omega) (by omega))
  obtain ⟨-, hk, -, hki⟩ := hkq
  rw [hq] at hki
  step with span_until_spec c.months k.val as ⟨n, hn0, hn1, hn2, s, hs, hsl, hn'⟩
  have iff : ∀ s, ValidDate s → offset s = offset a →
      (AtOrBefore s b ↔ wall s ≤ limit.val) := by
    intro s hs hso
    have := hs.high
    unfold days at this
    rw [atOrBefore_iff hs hb, hlimit]
    unfold instant
    rw [hso]
    omega
  refine ⟨hn0, ?_, fun x s hs hsb => ?_⟩
  · obtain ⟨-, -, hsm⟩ := shift_months_some hm ha hi hs
    exact ⟨s, hs, (iff s hsm.valid hsm.offset).mpr hsl⟩
  · obtain ⟨hs0, -, hsm⟩ := shift_months_some hm ha hi hs
    have hsl := (iff s hsm.valid hsm.offset).mp hsb
    have hle := (hsm.inMonth hi hs0).le hki hk (by unfold dayOf; omega)
    rcases hn' with he | ⟨g, t, ht, hg, htl⟩
    · omega
    · by_contra hcon
      have hxg : x.val = g.val := by omega
      rw [(val_inj x g).mpr hxg, ht, ok.injEq, Option.some.injEq] at hs
      rw [hs] at htl
      omega

/-! ## Calendar ranges -/

/-- A date is a calendar day. -/
structure OnDay (d : calendar.Date) (c : CivilDate) (o : Int) : Prop where
  form : IsDay d
  offset : offset d = o
  civil : IsCivil (dayOf d) c

/-- A range of calendar days in the offset of a date, that the date is in. -/
structure RangeOf (r : calendar.DateRange) (d : calendar.Date) (low high : CivilDate) : Prop where
  lowValid : ValidDate r.low
  highValid : ValidDate r.high
  low : OnDay r.low low (offset d)
  high : OnDay r.high high (offset d)
  after : instant r.low ≤ instant d
  before : instant d < instant r.high

theorem dayOf_day (n o : I64) : dayOf (.Day n o) = n.val := by
  unfold dayOf
  rw [wall_day]
  omega

@[step]
theorem days_between_spec (low high o : I64) :
    calendar.days_between low high o ⦃ r =>
      match r with
      | some r => r = ⟨.Day low o, .Day high o⟩ ∧ high.val < days
      | none => ¬ high.val < days ⦄ := by
  unfold calendar.days_between
  split_ifs with h
  · simp only [spec_ok]
    refine ⟨trivial, ?_⟩
    unfold days
    scalar_tac
  · simp only [spec_ok]
    unfold days
    scalar_tac

/-- A range of the days between two day numbers holds the dates of those days. -/
theorem day_range {d : calendar.Date} {low high o : I64} (hd : ValidDate d)
    (ho : o.val = offset d) (h0 : 0 ≤ low.val) (hl : low.val ≤ dayOf d)
    (hh : dayOf d < high.val) (hv : high.val < days) :
    ValidDate (.Day low o) ∧ ValidDate (.Day high o) ∧ instant (.Day low o) ≤ instant d ∧
      instant d < instant (.Day high o) := by
  have hof := hd.offset
  rw [← ho] at hof
  refine ⟨⟨?_, ?_, hof⟩, ⟨?_, ?_, hof⟩, ?_, ?_⟩ <;>
    simp only [instant, wall_day, offset_day, ho] <;> unfold dayOf at hl hh <;> omega

/-- The range of whole months that a date is in. -/
theorem months_between_spec (d : calendar.Date) (low high o : I64) (hd : ValidDate d)
    (ho : o.val = offset d) (h0 : 0 ≤ low.val) (hh : high.val ≤ 200000)
    (hl : monthStart low.val ≤ dayOf d) (hd' : dayOf d < monthStart high.val)
    (hlh : low.val < high.val) :
    calendar.months_between low high o ⦃ r =>
      match r with
      | some r => RangeOf r d (civilAt low.val 0) (civilAt high.val 0)
      | none => ¬ high.val < 119988 ⦄ := by
  have hday := hd.day
  have hlast := monthStart_last
  unfold calendar.months_between
  step as ⟨s, hs⟩
  step as ⟨t, ht⟩
  step as ⟨r, hr⟩
  rw [ht] at hr
  have key : monthStart high.val < days ↔ high.val < 119988 := by
    constructor
    · intro h
      by_contra hc
      have := monthStart_le (by omega : (0 : Int) ≤ 119988) (by omega : 119988 ≤ high.val)
      omega
    · intro h
      have := monthStart_lt (by omega : 0 ≤ high.val) h
      omega
  cases r with
  | none => exact fun h => hr (key.mpr h)
  | some r =>
    obtain ⟨rfl, hv⟩ := hr
    have hhv := key.mp hv
    have := monthStart_nonneg h0
    obtain ⟨h1, h2, h3, h4⟩ := day_range (low := s) (high := t) hd ho (by omega) (by omega)
      (by omega) (by omega)
    refine ⟨h1, h2, ⟨trivial, ho, ?_⟩, ⟨trivial, ho, ?_⟩, h3, h4⟩
    · rw [dayOf_day, hs]
      exact first_civil h0 (by omega)
    · rw [dayOf_day, ht]
      exact first_civil (by omega) hhv

/-- The calendar year of a date: from its first day to the first day of the next, in the
date's offset. It is refused exactly when the next year is not representable. -/
@[step]
theorem calendar_year_spec (d : calendar.Date) (hd : ValidDate d) :
    calendar.calendar_year d ⦃ r => ∀ c, IsCivil (dayOf d) c →
      match r with
      | some r => RangeOf r d ⟨c.year, 1, 1⟩ ⟨c.year + 1, 1, 1⟩
      | none => c.year = 9999 ⦄ := by
  have hday := hd.day
  unfold days at hday
  obtain ⟨c, hc, hu⟩ := hd.civil
  obtain ⟨hi, hm, hm'⟩ := hc.inMonth
  have hmon := hc.1.month
  have hy := hc.1.year
  unfold calendar.calendar_year
  step as ⟨x, hx⟩
  step as ⟨k, hk0, hk1, hk⟩
  rw [hx] at hk
  have hkm := hk.unique hk0 hm hi
  step with div_spec as ⟨y, hyv⟩
  step as ⟨low, hlow⟩
  step as ⟨high, hhigh⟩
  step as ⟨o, ho⟩
  unfold CivilDate.months at hkm
  have hle := monthStart_le (by omega : 0 ≤ low.val) (by omega : low.val ≤ k.val)
  have hle' := monthStart_le (by omega : 0 ≤ k.val + 1) (by omega : k.val + 1 ≤ high.val)
  have hk' := hk
  unfold InMonth at hk'
  step with months_between_spec d as ⟨r, hr⟩
  rename_i c' hc'
  rw [hu c' hc']
  cases r with
  | none =>
    simp only at hr ⊢
    omega
  | some r =>
    simp only at hr ⊢
    have e1 : civilAt low.val 0 = ⟨c.year, 1, 1⟩ := by
      simp only [civilAt, CivilDate.mk.injEq]; omega
    have e2 : civilAt high.val 0 = ⟨c.year + 1, 1, 1⟩ := by
      simp only [civilAt, CivilDate.mk.injEq]; omega
    rw [e1, e2] at hr
    exact hr

/-- The first day of the month after the month of a day. -/
def CivilDate.nextMonth (c : CivilDate) : CivilDate :=
  if c.month = 12 then ⟨c.year + 1, 1, 1⟩ else ⟨c.year, c.month + 1, 1⟩

/-- The calendar month of a date: from its first day to the first day of the next, in the
date's offset. It is refused exactly when the next month is not representable. -/
@[step]
theorem calendar_month_spec (d : calendar.Date) (hd : ValidDate d) :
    calendar.calendar_month d ⦃ r => ∀ c, IsCivil (dayOf d) c →
      match r with
      | some r => RangeOf r d ⟨c.year, c.month, 1⟩ c.nextMonth
      | none => c.year = 9999 ∧ c.month = 12 ⦄ := by
  have hday := hd.day
  unfold days at hday
  obtain ⟨c, hc, hu⟩ := hd.civil
  obtain ⟨hi, hm, hm'⟩ := hc.inMonth
  have hmon := hc.1.month
  have hy := hc.1.year
  unfold calendar.calendar_month
  step as ⟨x, hx⟩
  step as ⟨k, hk0, hk1, hk⟩
  rw [hx] at hk
  have hkm := hk.unique hk0 hm hi
  step as ⟨high, hhigh⟩
  step as ⟨o, ho⟩
  unfold CivilDate.months at hkm
  have hk' := hk
  unfold InMonth at hk'
  step with months_between_spec d as ⟨r, hr⟩
  rename_i c' hc'
  rw [hu c' hc']
  cases r with
  | none =>
    simp only at hr ⊢
    omega
  | some r =>
    simp only at hr ⊢
    have e1 : civilAt k.val 0 = ⟨c.year, c.month, 1⟩ := by
      simp only [civilAt, CivilDate.mk.injEq]; omega
    have e2 : civilAt high.val 0 = c.nextMonth := by
      unfold CivilDate.nextMonth
      split_ifs <;> simp only [civilAt, CivilDate.mk.injEq] <;> omega
    rw [e1, e2] at hr
    exact hr

/-- A date is a calendar day that is a Monday. -/
structure OnMonday (d : calendar.Date) (o : Int) : Prop where
  valid : ValidDate d
  form : IsDay d
  offset : offset d = o
  weekday : weekday (dayOf d).toNat = .monday

/-- The ISO 8601 week of a date: from the Monday at or before it to the Monday after, in the
date's offset. It is refused exactly when no representable Monday is after the date. -/
@[step]
theorem calendar_week_spec (d : calendar.Date) (hd : ValidDate d) :
    calendar.calendar_week d ⦃ r =>
      match r with
      | some r => OnMonday r.low (offset d) ∧ OnMonday r.high (offset d) ∧
          dayOf r.high = dayOf r.low + 7 ∧ instant r.low ≤ instant d ∧ instant d < instant r.high
      | none => ∀ e, OnMonday e (offset d) → instant e ≤ instant d ⦄ := by
  have hday := hd.day
  unfold days at hday
  unfold calendar.calendar_week
  step as ⟨x, hx⟩
  step with rem_spec as ⟨t, ht⟩
  step as ⟨low, hlow⟩
  step as ⟨high, hhigh⟩
  step as ⟨o, ho⟩
  step as ⟨r, hr⟩
  cases r with
  | none =>
    simp only at hr ⊢
    intro e he
    have h1 := he.valid.day
    have h2 := (weekday_monday _).mp he.weekday
    unfold days at hr h1
    have h3 : dayOf e ≤ dayOf d := by omega
    have h4 := he.form.time
    have h5 := he.offset
    unfold dayOf timeOf instant at *
    omega
  | some r =>
    obtain ⟨rfl, hv⟩ := hr
    obtain ⟨h1, h2, h3, h4⟩ := day_range (low := low) (high := high) hd ho (by omega) (by omega)
      (by omega) hv
    refine ⟨⟨h1, trivial, ho, ?_⟩, ⟨h2, trivial, ho, ?_⟩, ?_, h3, h4⟩
    · rw [weekday_monday, dayOf_day]; omega
    · rw [weekday_monday, dayOf_day]; omega
    · rw [dayOf_day, dayOf_day, hhigh]

end Lemma.Proofs.Calendar
