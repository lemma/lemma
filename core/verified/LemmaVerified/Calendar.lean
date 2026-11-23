import LemmaVerified.Basic
import Generated.LemmaCore

/-! The calendar (`core/src/calendar.rs`): dates, times and their functions. -/

open Aeneas Aeneas.Std Result WP

namespace Lemma.Proofs.Calendar

/-! ## The Gregorian calendar -/

/-- Whether a year has a leap day. -/
def IsLeap (year : Nat) : Prop := 4 ∣ year ∧ (¬ 100 ∣ year ∨ 400 ∣ year)

instance (year : Nat) : Decidable (IsLeap year) := by unfold IsLeap; infer_instance

/-- The number of days of a year. -/
def yearLength (year : Nat) : Nat := if IsLeap year then 366 else 365

/-- The number of days of a month. -/
def monthLength (year month : Nat) : Nat :=
  match month with
  | 2 => if IsLeap year then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- A day of the calendar. -/
@[ext] structure CivilDate where
  year : Nat
  month : Nat
  day : Nat

/-- A day that exists, in the years 0001 to 9999. -/
structure CivilDate.Valid (c : CivilDate) : Prop where
  year : 1 ≤ c.year ∧ c.year ≤ 9999
  month : 1 ≤ c.month ∧ c.month ≤ 12
  day : 1 ≤ c.day ∧ c.day ≤ monthLength c.year c.month

/-- The days from 0001-01-01 to a day: those of the years before its year, of the months of
its year before its month, and of its month before it. -/
def CivilDate.number (c : CivilDate) : Nat :=
  ∑ y ∈ Finset.Ico 1 c.year, yearLength y
    + ∑ m ∈ Finset.Ico 1 c.month, monthLength c.year m
    + (c.day - 1)

/-- The days of the week. -/
inductive Weekday where
  | monday | tuesday | wednesday | thursday | friday | saturday | sunday
deriving DecidableEq

/-- The day of the week after one. -/
def Weekday.next : Weekday → Weekday
  | monday => tuesday
  | tuesday => wednesday
  | wednesday => thursday
  | thursday => friday
  | friday => saturday
  | saturday => sunday
  | sunday => monday

/-- The weekday of a day number: 0001-01-01 was a Monday. -/
def weekday : Nat → Weekday
  | 0 => .monday
  | n + 1 => (weekday n).next

/-- The days that make up the calendar. -/
def days : Nat := 3652059

/-! ## Formulas -/

theorem below_twelve {r : Int} (h : 0 ≤ r) (h' : r < 12) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨
      r = 11 := by omega

/-- `IsLeap` on integers. -/
def Leap (year : Int) : Prop := year % 4 = 0 ∧ (year % 100 ≠ 0 ∨ year % 400 = 0)

instance (year : Int) : Decidable (Leap year) := by unfold Leap; infer_instance

/-- The days of the first years. -/
def daysOfYears (years : Int) : Int := 365 * years + years / 4 - years / 100 + years / 400

/-- The days of the first months of a year without a leap day. -/
def daysOfMonths (months : Int) : Int :=
  if months = 0 then 0 else if months = 1 then 31 else if months = 2 then 59
  else if months = 3 then 90 else if months = 4 then 120 else if months = 5 then 151
  else if months = 6 then 181 else if months = 7 then 212 else if months = 8 then 243
  else if months = 9 then 273 else if months = 10 then 304 else 334

/-- The leap days of the first months of a year. -/
def leapDays (year months : Int) : Int := if 2 ≤ months ∧ Leap year then 1 else 0

/-- The first day of the month that comes `months` months after January 0001. -/
def monthStart (months : Int) : Int :=
  daysOfYears (months / 12) + daysOfMonths (months % 12)
    + leapDays (months / 12 + 1) (months % 12)

/-- The length of the month that comes `months` months after January 0001. -/
def lengthOf (months : Int) : Int :=
  monthLength (months / 12 + 1).toNat (months % 12 + 1).toNat

/-- A day is in a month. -/
def InMonth (months day : Int) : Prop := monthStart months ≤ day ∧ day < monthStart (months + 1)

theorem daysOfYears_succ (y : Int) :
    daysOfYears (y + 1) = daysOfYears y + 365 + if Leap (y + 1) then 1 else 0 := by
  unfold daysOfYears Leap
  split_ifs <;> omega

theorem isLeap_iff (y : Int) (h : 0 ≤ y) : IsLeap y.toNat ↔ Leap y := by
  unfold IsLeap Leap
  omega

theorem monthStart_split (y r : Int) (h : 0 ≤ r ∧ r < 12) :
    monthStart (12 * y + r) = daysOfYears y + daysOfMonths r + leapDays (y + 1) r := by
  unfold monthStart
  rw [show (12 * y + r) / 12 = y by omega, show (12 * y + r) % 12 = r by omega]

theorem monthStart_years (y : Int) : monthStart (12 * y) = daysOfYears y := by
  have h := monthStart_split y 0 (by omega)
  simpa [daysOfMonths, leapDays] using h

theorem monthStart_succ (m : Int) (h : 0 ≤ m) : monthStart (m + 1) = monthStart m + lengthOf m := by
  obtain ⟨y, r, hr, rfl, hy⟩ : ∃ y r, (0 ≤ r ∧ r < 12) ∧ m = 12 * y + r ∧ 0 ≤ y :=
    ⟨m / 12, m % 12, by omega, by omega, by omega⟩
  have hl : lengthOf (12 * y + r) = monthLength (y + 1).toNat (r + 1).toNat := by
    unfold lengthOf
    rw [show (12 * y + r) / 12 = y by omega, show (12 * y + r) % 12 = r by omega]
  have hL := isLeap_iff (y + 1) (by omega)
  rw [hl, monthStart_split y r hr]
  obtain ⟨h0, h1⟩ := hr
  by_cases h11 : r = 11
  · subst h11
    rw [show 12 * y + 11 + 1 = 12 * (y + 1) + 0 by ring, monthStart_split _ 0 (by omega),
      daysOfYears_succ]
    simp [daysOfMonths, leapDays, monthLength]
    split_ifs <;> omega
  · rw [show 12 * y + r + 1 = 12 * y + (r + 1) by ring, monthStart_split _ _ (by omega)]
    rcases below_twelve h0 h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> simp [daysOfMonths, leapDays, monthLength, hL] at * <;>
      split_ifs <;> omega

theorem lengthOf_bounds (m : Int) : 28 ≤ lengthOf m ∧ lengthOf m ≤ 31 := by
  unfold lengthOf monthLength
  split <;> (try split_ifs) <;> omega

theorem monthStart_zero : monthStart 0 = 0 := by decide

theorem monthStart_last : monthStart 119988 = days := by decide

/-- Later months start later, by at least 28 days each. -/
theorem monthStart_add (m : Int) (h : 0 ≤ m) (k : Nat) :
    monthStart m + 28 * k ≤ monthStart (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := monthStart_succ (m + k) (by omega)
    have := lengthOf_bounds (m + k)
    push_cast
    rw [← add_assoc]
    omega

theorem monthStart_lt {m n : Int} (h : 0 ≤ m) (hn : m < n) : monthStart m < monthStart n := by
  have := monthStart_add m h (n - m).toNat
  rw [show m + ((n - m).toNat : Int) = n by omega] at this
  omega

theorem monthStart_le {m n : Int} (h : 0 ≤ m) (hn : m ≤ n) : monthStart m ≤ monthStart n := by
  rcases eq_or_lt_of_le hn with rfl | hn
  · exact le_refl _
  · exact (monthStart_lt h hn).le

theorem monthStart_nonneg {m : Int} (h : 0 ≤ m) : 0 ≤ monthStart m := by
  rw [← monthStart_zero]
  exact monthStart_le (le_refl _) h

/-- Days in different months are ordered as their months. -/
theorem InMonth.lt {m n d e : Int} (hd : InMonth m d) (he : InMonth n e) (hm : 0 ≤ m)
    (h : m < n) : d < e := by
  have := monthStart_le (by omega : 0 ≤ m + 1) (by omega : m + 1 ≤ n)
  unfold InMonth at *
  omega

theorem InMonth.le {m n d e : Int} (hd : InMonth m d) (he : InMonth n e) (hn : 0 ≤ n)
    (h : d ≤ e) : m ≤ n := by
  by_contra hc
  have := he.lt hd hn (by omega)
  omega

theorem InMonth.unique {m n d : Int} (hm : 0 ≤ m) (hn : 0 ≤ n) (h : InMonth m d)
    (h' : InMonth n d) : m = n :=
  le_antisymm (h.le h' hn (le_refl _)) (h'.le h hm (le_refl _))

/-- A day is in the calendar exactly when its month is. -/
theorem InMonth.bounds {m d : Int} (hm : 0 ≤ m) (h : InMonth m d) :
    0 ≤ d ∧ (d < days ↔ m < 119988) := by
  have h0 := monthStart_nonneg hm
  have hl := monthStart_last
  unfold InMonth at h
  refine ⟨by omega, fun hd => ?_, fun hm' => ?_⟩
  · by_contra hc
    have := monthStart_le (by omega : (0 : Int) ≤ 119988) (by omega : (119988 : Int) ≤ m)
    omega
  · have := monthStart_le (by omega : 0 ≤ m + 1) (by omega : m + 1 ≤ 119988)
    omega

/-- The first guess of a year is right or one year early. -/
theorem guess_year (d : Int) :
    daysOfYears (400 * d / 146097) ≤ d ∧ d < daysOfYears (400 * d / 146097 + 2) := by
  unfold daysOfYears
  omega

/-- The first guess of a month is right or one month early. -/
theorem guess_month (y d : Int) (hd : daysOfYears y ≤ d ∧ d < daysOfYears (y + 1)) :
    monthStart (12 * y + (d - monthStart (12 * y)) / 32) ≤ d ∧
      d < monthStart (12 * y + (d - monthStart (12 * y)) / 32 + 2) := by
  rw [monthStart_years]
  have hs := daysOfYears_succ y
  have hn := daysOfYears_succ (y + 1)
  obtain ⟨k, hk⟩ : ∃ k, (d - daysOfYears y) / 32 = k := ⟨_, rfl⟩
  have hk0 : 0 ≤ k ∧ k < 12 := by split_ifs at hs <;> omega
  rw [hk]
  obtain ⟨h1, h2⟩ := hk0
  rw [monthStart_split y k ⟨h1, h2⟩]
  by_cases h10 : 10 ≤ k
  · rw [show 12 * y + k + 2 = 12 * (y + 1) + (k - 10) by ring, monthStart_split _ _ (by omega)]
    rcases below_twelve h1 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> simp [daysOfMonths, leapDays] <;> split_ifs at * <;> omega
  · rw [show 12 * y + k + 2 = 12 * y + (k + 2) by ring, monthStart_split _ _ (by omega)]
    rcases below_twelve h1 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> simp [daysOfMonths, leapDays] <;> split_ifs at * <;> omega

/-! ## Day numbers -/

theorem yearsSum (y : Nat) : ((∑ i ∈ Finset.Ico 1 (y + 1), yearLength i : Nat) : Int)
    = daysOfYears y := by
  induction y with
  | zero => simp [daysOfYears]
  | succ y ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    push_cast at ih ⊢
    rw [ih, daysOfYears_succ]
    have := isLeap_iff (y + 1) (by omega)
    rw [show ((y : Int) + 1).toNat = y + 1 by omega] at this
    unfold yearLength
    simp only [this]
    split_ifs <;> push_cast <;> ring

theorem monthsSum (y m : Nat) (hm : m < 12) :
    daysOfYears y + ((∑ i ∈ Finset.Ico 1 (m + 1), monthLength (y + 1) i : Nat) : Int)
      = monthStart (12 * y + m) := by
  induction m with
  | zero => simp [monthStart_years]
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    push_cast at ih ⊢
    rw [← add_assoc, ih (by omega), ← add_assoc, monthStart_succ _ (by omega)]
    unfold lengthOf
    rw [show ((12 * (y : Int) + m) / 12 + 1).toNat = y + 1 by omega,
      show ((12 * (y : Int) + m) % 12 + 1).toNat = m + 1 by omega]

/-- The months before the month of a day. -/
def CivilDate.months (c : CivilDate) : Int := 12 * (c.year - 1) + (c.month - 1)

theorem CivilDate.lengthOf_months {c : CivilDate} (hm : 1 ≤ c.year ∧ 1 ≤ c.month ∧ c.month ≤ 12) :
    lengthOf c.months = monthLength c.year c.month := by
  unfold lengthOf CivilDate.months
  rw [show ((12 * ((c.year : Int) - 1) + (c.month - 1)) / 12 + 1).toNat = c.year by omega,
    show ((12 * ((c.year : Int) - 1) + (c.month - 1)) % 12 + 1).toNat = c.month by omega]

theorem CivilDate.number_eq {c : CivilDate} (h : c.Valid) :
    (c.number : Int) = monthStart c.months + (c.day - 1) := by
  obtain ⟨⟨hy, -⟩, ⟨hm, hm'⟩, ⟨hd, -⟩⟩ := h
  obtain ⟨y, m, d⟩ := c
  obtain ⟨y, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by simp only at *; omega⟩
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp only at *; omega⟩
  have h1 := yearsSum y
  have h2 := monthsSum y m (by simp only at *; omega)
  simp only [CivilDate.number, CivilDate.months] at *
  push_cast at *
  rw [add_sub_cancel_right, add_sub_cancel_right]
  omega

theorem CivilDate.Valid.months {c : CivilDate} (h : c.Valid) :
    0 ≤ c.months ∧ c.months < 119988 := by
  obtain ⟨hy, hm, -⟩ := h
  unfold CivilDate.months
  omega

theorem CivilDate.Valid.inMonth {c : CivilDate} (h : c.Valid) : InMonth c.months c.number := by
  have := h.day
  unfold InMonth
  rw [monthStart_succ _ h.months.1, CivilDate.lengthOf_months ⟨h.year.1, h.month⟩,
    CivilDate.number_eq h]
  omega

/-- A day number is of one day of the calendar. -/
theorem CivilDate.number_injective {c c' : CivilDate} (h : c.Valid) (h' : c'.Valid)
    (he : c.number = c'.number) : c = c' := by
  have hm : c.months = c'.months :=
    h.inMonth.unique h.months.1 h'.months.1 (he ▸ h'.inMonth)
  have h1 := CivilDate.number_eq h
  have h2 := CivilDate.number_eq h'
  have h3 := h.month
  have h4 := h'.month
  have h5 := h.day
  have h6 := h'.day
  rw [hm] at h1
  unfold CivilDate.months at hm
  ext <;> omega

theorem CivilDate.number_lt {c : CivilDate} (h : c.Valid) : c.number < days := by
  have := (h.inMonth.bounds h.months.1).2.mpr h.months.2
  omega

/-- The day of the calendar that is `rest` days into a month. -/
def civilAt (months rest : Int) : CivilDate :=
  ⟨(months / 12 + 1).toNat, (months % 12 + 1).toNat, (rest + 1).toNat⟩

theorem civilAt_months {m r : Int} (h : 0 ≤ m) : (civilAt m r).months = m := by
  simp only [civilAt, CivilDate.months]
  omega

theorem civilAt_valid {m r : Int} (h : 0 ≤ m ∧ m < 119988) (hr : 0 ≤ r ∧ r < lengthOf m) :
    (civilAt m r).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [civilAt]; omega
  · simp only [civilAt]; omega
  · unfold lengthOf at hr
    simp only [civilAt]; omega

theorem civilAt_number {m r : Int} (h : 0 ≤ m ∧ m < 119988) (hr : 0 ≤ r ∧ r < lengthOf m) :
    ((civilAt m r).number : Int) = monthStart m + r := by
  rw [CivilDate.number_eq (civilAt_valid h hr), civilAt_months h.1]
  simp only [civilAt]
  omega

/-- Two valid days are ordered as year, month and day. -/
theorem CivilDate.number_lt_iff {c c' : CivilDate} (h : c.Valid) (h' : c'.Valid) :
    c.number < c'.number ↔
      c.year < c'.year ∨ c.year = c'.year ∧
        (c.month < c'.month ∨ c.month = c'.month ∧ c.day < c'.day) := by
  have h1 := CivilDate.number_eq h
  have h2 := CivilDate.number_eq h'
  have h3 := h.month
  have h4 := h'.month
  have h5 := h.day
  have h6 := h'.day
  rcases lt_trichotomy c.months c'.months with hm | hm | hm
  · have := h.inMonth.lt h'.inMonth h.months.1 hm
    unfold CivilDate.months at hm
    omega
  · rw [hm] at h1
    unfold CivilDate.months at hm
    omega
  · have := h'.inMonth.lt h.inMonth h'.months.1 hm
    unfold CivilDate.months at hm
    omega

/-! ## Weekdays -/

theorem weekday_add (n : Nat) : weekday (n + 7) = weekday n := by
  simp only [weekday]
  cases weekday n <;> rfl

theorem weekday_mod (n : Nat) : weekday n = weekday (n % 7) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 7
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
      rw [weekday_add, ih k (by omega), Nat.add_mod_right]

theorem weekday_monday (n : Nat) : weekday n = .monday ↔ n % 7 = 0 := by
  rw [weekday_mod]
  obtain h | h | h | h | h | h | h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨
    n % 7 = 5 ∨ n % 7 = 6 := by omega
  all_goals rw [h]
  all_goals simp [weekday, Weekday.next]

/-- 0001-01-01 has day number 0, so it was a Monday. -/
theorem first_day : (CivilDate.mk 1 1 1).number = 0 ∧ weekday 0 = .monday := by decide

/-- 2000-01-01 was a Saturday. -/
theorem first_day_2000 : weekday (CivilDate.mk 2000 1 1).number = .saturday := by
  have h := CivilDate.number_eq (c := ⟨2000, 1, 1⟩) ⟨by decide, by decide, by decide⟩
  have h' : monthStart (CivilDate.mk 2000 1 1).months = 730119 := by decide
  rw [h'] at h
  have hn : (CivilDate.mk 2000 1 1).number = 730119 := Int.ofNat.inj h
  rw [hn, weekday_mod]
  decide

/-! ## Months and days in Rust -/

@[simp, scalar_tac_simps] theorem MINUTE_val : calendar.MINUTE.val = 60000000 := by simp [global_simps]
@[simp, scalar_tac_simps] theorem DAY_val : calendar.DAY.val = 86400000000 := by simp [global_simps]
@[simp, scalar_tac_simps] theorem DAYS_val : calendar.DAYS.val = 3652059 := by simp [global_simps]
@[simp, scalar_tac_simps] theorem MONTHS_val : calendar.MONTHS.val = 119988 := by simp [global_simps]
@[simp, scalar_tac_simps] theorem MICROS_val : calendar.MICROS.val = 315537897600000000 := by simp [global_simps]

theorem val_inj (a b : I64) : a = b ↔ a.val = b.val := by
  constructor
  · rintro rfl; rfl
  · intro h; scalar_tac

theorem apart {a b : I64} (h : a = b → False) : a.val ≠ b.val := fun h' => h ((val_inj a b).mpr h')

/-- Division of numbers that are not negative. -/
theorem div_spec {x y : I64} (hx : 0 ≤ x.val) (hy : 0 < y.val) :
    x / y ⦃ z => z.val = x.val / y.val ⦄ := by
  obtain ⟨z, hz, hv⟩ := IScalar.div_spec (x := x) (y := y) (by omega) (by omega)
  rw [hz]
  simp only [spec_ok]
  rw [hv, Int.tdiv_eq_ediv_of_nonneg hx]

/-- The rest of a division of numbers that are not negative. -/
theorem rem_spec {x y : I64} (hx : 0 ≤ x.val) (hy : 0 < y.val) :
    x % y ⦃ z => z.val = x.val % y.val ⦄ := by
  step with IScalar.rem_spec x (y := y) (by omega) as ⟨z, hz⟩
  rw [hz, Int.tmod_eq_emod_of_nonneg hx]

@[step]
theorem is_below_spec (number limit : I64) :
    calendar.is_below number limit ⦃ r => r = true ↔ 0 ≤ number.val ∧ number.val < limit.val ⦄ := by
  unfold calendar.is_below
  split_ifs <;> simp <;> scalar_tac

@[step]
theorem is_offset_spec (offset : I64) :
    calendar.is_offset offset ⦃ r => r = true ↔ -1440 < offset.val ∧ offset.val < 1440 ⦄ := by
  unfold calendar.is_offset
  split_ifs <;> simp <;> scalar_tac

@[step]
theorem smaller_spec (a b : I64) : calendar.smaller a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold calendar.smaller
  split_ifs <;> simp <;> scalar_tac

@[step]
theorem days_of_years_spec (years : I64) (h : 0 ≤ years.val) (h' : years.val ≤ 100000) :
    calendar.days_of_years years ⦃ r => r.val = daysOfYears years.val ⦄ := by
  unfold calendar.days_of_years daysOfYears
  step as ⟨i, hi⟩
  step with div_spec as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with div_spec as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step with div_spec as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  scalar_tac

@[step]
theorem days_of_months_spec (months : I64) :
    calendar.days_of_months months ⦃ r => r.val = daysOfMonths months.val ⦄ := by
  unfold calendar.days_of_months daysOfMonths
  split
  case h_12 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    have g0 : months.val ≠ 0 := apart h0
    have g1 : months.val ≠ 1 := apart h1
    have g2 : months.val ≠ 2 := apart h2
    have g3 : months.val ≠ 3 := apart h3
    have g4 : months.val ≠ 4 := apart h4
    have g5 : months.val ≠ 5 := apart h5
    have g6 : months.val ≠ 6 := apart h6
    have g7 : months.val ≠ 7 := apart h7
    have g8 : months.val ≠ 8 := apart h8
    have g9 : months.val ≠ 9 := apart h9
    have g10 : months.val ≠ 10 := apart h10
    simp [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10]
  all_goals (simp only [spec_ok]; rfl)

@[step]
theorem is_leap_spec (year : I64) (h : 0 ≤ year.val) :
    calendar.is_leap year ⦃ r => r = true ↔ Leap year.val ⦄ := by
  unfold calendar.is_leap Leap
  step with rem_spec as ⟨i, hi⟩
  split_ifs with h4
  · step with rem_spec as ⟨i1, hi1⟩
    split_ifs with h100
    · simp; simp at h100; scalar_tac
    · step with rem_spec as ⟨i2, hi2⟩
      simp only [decide_eq_true_eq, val_inj]
      simp at h100; scalar_tac
  · simp; scalar_tac

@[step]
theorem is_past_leap_day_spec (year months : I64) (h : 0 ≤ year.val) :
    calendar.is_past_leap_day year months ⦃ r =>
      r = true ↔ 2 ≤ months.val ∧ Leap year.val ⦄ := by
  unfold calendar.is_past_leap_day
  split_ifs with hm
  · step as ⟨b, hb⟩
    rw [hb]
    have : 2 ≤ months.val := by scalar_tac
    tauto
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    intro h'
    scalar_tac

@[step]
theorem leap_days_spec (year months : I64) (h : 0 ≤ year.val) :
    calendar.leap_days year months ⦃ r => r.val = leapDays year.val months.val ⦄ := by
  unfold calendar.leap_days leapDays
  step as ⟨b, hb⟩
  simp only [← hb]
  split_ifs <;> simp

theorem daysOfYears_bounds {y : Int} (h : 0 ≤ y) :
    365 * y ≤ daysOfYears y ∧ daysOfYears y ≤ 366 * y := by
  unfold daysOfYears
  omega

theorem daysOfMonths_bounds (m : Int) : 0 ≤ daysOfMonths m ∧ daysOfMonths m ≤ 334 := by
  unfold daysOfMonths
  split_ifs <;> omega

theorem leapDays_bounds (y m : Int) : 0 ≤ leapDays y m ∧ leapDays y m ≤ 1 := by
  unfold leapDays
  split_ifs <;> omega

/-- A month starts 365 days a year on, at most 366 days a year and one year more. -/
theorem monthStart_bounds {m : Int} (h : 0 ≤ m) :
    0 ≤ monthStart m ∧ monthStart m ≤ 366 * (m / 12) + 335 := by
  have := daysOfYears_bounds (y := m / 12) (by omega)
  have := daysOfMonths_bounds (m % 12)
  have := leapDays_bounds (m / 12 + 1) (m % 12)
  unfold monthStart
  omega

@[step]
theorem month_start_spec (months : I64) (h : 0 ≤ months.val) (h' : months.val ≤ 1000000) :
    calendar.month_start months ⦃ r => r.val = monthStart months.val ⦄ := by
  have := daysOfYears_bounds (y := months.val / 12) (by omega)
  have := daysOfMonths_bounds (months.val % 12)
  have := leapDays_bounds (months.val / 12 + 1) (months.val % 12)
  unfold calendar.month_start monthStart
  step with div_spec as ⟨years, hy⟩
  step with rem_spec as ⟨rest, hr⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  rw [hy] at hi
  rw [hr] at hi1
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  rw [hi3, hy, hr] at hi4
  step as ⟨i5, hi5⟩
  scalar_tac

@[step]
theorem month_length_spec (months : I64) (h : 0 ≤ months.val) (h' : months.val < 1000000) :
    calendar.month_length months ⦃ r => r.val = lengthOf months.val ⦄ := by
  have := monthStart_bounds h
  have := monthStart_succ _ h
  have := lengthOf_bounds months.val
  unfold calendar.month_length
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  rw [hi] at hi1
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  scalar_tac

@[step]
theorem years_before_spec (day : I64) (h : 0 ≤ day.val) (h' : day.val ≤ 4000000) :
    calendar.years_before day ⦃ r => 0 ≤ r.val ∧ daysOfYears r.val ≤ day.val ∧
      day.val < daysOfYears (r.val + 1) ⦄ := by
  have hg := guess_year day.val
  unfold calendar.years_before calendar.years_by_guess
  step as ⟨i, hi⟩
  step with div_spec as ⟨g, hgv⟩
  rw [hi] at hgv
  rw [← hgv] at hg
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  rw [hi1] at hi2
  split_ifs with hc
  · simp only [spec_ok]
    rw [hi1]
    refine ⟨by scalar_tac, by scalar_tac, ?_⟩
    rw [add_assoc]; exact hg.2
  · simp only [spec_ok]
    refine ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩

/-- Every day is in a month. -/
@[step]
theorem month_of_spec (day : I64) (h : 0 ≤ day.val) (h' : day.val ≤ 4000000) :
    calendar.month_of day ⦃ r => 0 ≤ r.val ∧ r.val ≤ 200000 ∧ InMonth r.val day.val ⦄ := by
  unfold calendar.month_of calendar.months_in_year calendar.months_by_guess
  step as ⟨y, hy0, hy1, hy2⟩
  have hb := daysOfYears_bounds hy0
  have hb' := daysOfYears_succ y.val
  have hg := guess_month y.val day.val ⟨hy1, hy2⟩
  have hm := monthStart_years y.val
  step as ⟨m, hm'⟩
  step as ⟨i, hi⟩
  rw [hm', hm] at hi
  step as ⟨i1, hi1⟩
  rw [hi] at hi1
  step with div_spec as ⟨i2, hi2⟩
  rw [hi1] at hi2
  have : i2.val ≤ 11 := by split_ifs at hb' <;> scalar_tac
  rw [hm, ← hi2] at hg
  step as ⟨g, hg'⟩
  rw [hm'] at hg'
  rw [← hg'] at hg
  step as ⟨n, hn⟩
  step as ⟨s, hs⟩
  rw [hn] at hs
  unfold InMonth
  split_ifs with hc
  · simp only [spec_ok]
    rw [hn]
    refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, ?_⟩
    rw [add_assoc]; exact hg.2
  · simp only [spec_ok]
    refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩

/-! ## Civil days in Rust -/

/-- The day of the calendar a Rust value is: a number below zero is no year, month or day. -/
def civil (c : calendar.Civil) : CivilDate := ⟨c.year.val.toNat, c.month.val.toNat, c.day.val.toNat⟩

@[step]
theorem counts_to_spec (number last : I64) :
    calendar.counts_to number last ⦃ r => r = true ↔ 1 ≤ number.val ∧ number.val ≤ last.val ⦄ := by
  unfold calendar.counts_to
  split_ifs <;> simp <;> scalar_tac

@[step]
theorem is_month_spec (year month : I64) :
    calendar.is_month year month ⦃ r => r = true ↔
      (1 ≤ year.val ∧ year.val ≤ 9999) ∧ 1 ≤ month.val ∧ month.val ≤ 12 ⦄ := by
  unfold calendar.is_month
  step as ⟨b, hb⟩
  split_ifs with h
  · rw [hb] at h
    step as ⟨b', hb'⟩
    rw [hb']
    tauto
  · rw [hb] at h
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    exact fun h' => h ⟨h'.1, h'.2.1⟩

@[step]
theorem months_before_spec (year month : I64) (h : 1 ≤ year.val) (h' : year.val ≤ 9999)
    (hm : 1 ≤ month.val) (hm' : month.val ≤ 12) :
    calendar.months_before year month ⦃ r =>
      r.val = 12 * (year.val - 1) + (month.val - 1) ⦄ := by
  unfold calendar.months_before
  step*

theorem civil_months (c : calendar.Civil) (h : 1 ≤ c.year.val) (hm : 1 ≤ c.month.val) :
    (civil c).months = 12 * (c.year.val - 1) + (c.month.val - 1) := by
  simp only [civil, CivilDate.months]
  omega

/-- A Rust value is valid exactly when it is an existing day of the calendar. -/
@[step]
theorem is_valid_civil_spec (c : calendar.Civil) :
    calendar.is_valid_civil c ⦃ r => r = true ↔ (civil c).Valid ⦄ := by
  unfold calendar.is_valid_civil calendar.has_day
  step as ⟨b, hb⟩
  split_ifs with h
  · rw [hb] at h
    obtain ⟨hy, hy', hm, hm'⟩ := h
    step as ⟨m, hmv⟩
    step as ⟨l, hl⟩
    step as ⟨r, hr⟩
    rw [hr, hl, hmv, ← civil_months c hy hm,
      CivilDate.lengthOf_months (by simp only [civil]; omega)]
    constructor
    · intro hd
      refine ⟨?_, ?_, ?_⟩ <;> simp only [civil] at * <;> omega
    · intro hv
      have hd := hv.day
      simp only [civil] at *
      omega
  · rw [hb] at h
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨hy, hm, -⟩
    simp only [civil] at *
    omega

/-- The day number of a day of the calendar, for exactly the days that exist. -/
@[step]
theorem day_of_civil_spec (c : calendar.Civil) :
    calendar.day_of_civil c ⦃ r =>
      match r with
      | some day => (civil c).Valid ∧ day.val = (civil c).number
      | none => ¬ (civil c).Valid ⦄ := by
  unfold calendar.day_of_civil calendar.number_of
  step as ⟨b, hb⟩
  split_ifs with h
  · rw [hb] at h
    have hn := CivilDate.number_eq h
    have hs := h.months
    obtain ⟨hy, hm, hd⟩ := id h
    have hmo := civil_months c (by simp only [civil] at hy; omega) (by simp only [civil] at hm; omega)
    have hl : monthLength (civil c).year (civil c).month ≤ 31 := by
      unfold monthLength
      split <;> (try split_ifs) <;> omega
    rw [hmo] at hn hs
    have hb := monthStart_bounds hs.1
    simp only [civil] at hy hm hd hl
    step as ⟨m, hmv⟩
    step as ⟨s, hsv⟩
    rw [hmv] at hsv
    step as ⟨d, hdv⟩
    have hd31 : 1 ≤ c.day.val ∧ c.day.val ≤ 31 := by omega
    have hs31 : 0 ≤ s.val ∧ s.val ≤ 4000000 := by omega
    step as ⟨r, hr⟩
    refine ⟨h, ?_⟩
    rw [hn, hr, hsv, hdv]
    simp only [civil]
    omega
  · rw [hb] at h
    simpa only [spec_ok] using h

/-- The day of the calendar of a day number. -/
@[step]
theorem civil_of_day_spec (day : I64) (h : 0 ≤ day.val) (h' : day.val < days) :
    calendar.civil_of_day day ⦃ c => (civil c).Valid ∧ ((civil c).number : Int) = day.val ⦄ := by
  unfold days at h'
  unfold calendar.civil_of_day
  step as ⟨m, hm0, hm1, hm⟩
  have hb := (hm.bounds hm0).2.mp (by unfold days; omega)
  have hs := monthStart_bounds hm0
  have hl := monthStart_succ _ hm0
  have hl' := lengthOf_bounds m.val
  have hi := hm
  unfold InMonth at hi
  step with div_spec as ⟨y, hy⟩
  step as ⟨y', hy'⟩
  step with rem_spec as ⟨n, hn⟩
  step as ⟨n', hn'⟩
  step as ⟨s, hsv⟩
  step as ⟨d, hd⟩
  step as ⟨d', hd'⟩
  have hc : civil ⟨y', n', d'⟩ = civilAt m.val (day.val - monthStart m.val) := by
    simp only [civil, civilAt, CivilDate.mk.injEq]
    omega
  rw [hc]
  refine ⟨civilAt_valid (by omega) (by omega), ?_⟩
  rw [civilAt_number (by omega) (by omega)]
  omega

/-- The same values in Rust: a value is determined by the day of the calendar it is. -/
theorem civil_injective {c c' : calendar.Civil} (h : (civil c).Valid) (he : civil c = civil c') :
    c = c' := by
  obtain ⟨y, m, d⟩ := c
  obtain ⟨y', m', d'⟩ := c'
  obtain ⟨hy, hm, hd⟩ := h
  simp only [civil, CivilDate.mk.injEq] at *
  obtain ⟨h1, h2, h3⟩ := he
  rw [calendar.Civil.mk.injEq, val_inj, val_inj, val_inj]
  omega

/-- Day number to day of the calendar and back. -/
theorem day_civil_day (day : I64) (h : 0 ≤ day.val) (h' : day.val < days) :
    ∃ c, calendar.civil_of_day day = ok c ∧ calendar.day_of_civil c = ok (some day) := by
  obtain ⟨c, hc, hv, hn⟩ := spec_imp_exists (civil_of_day_spec day h h')
  obtain ⟨r, hr, hp⟩ := spec_imp_exists (day_of_civil_spec c)
  refine ⟨c, hc, ?_⟩
  cases r with
  | none => exact absurd hv hp
  | some d =>
    rw [hr, (val_inj d day).mpr (by rw [hp.2, hn])]

/-- Day of the calendar to day number and back. -/
theorem civil_day_civil (c : calendar.Civil) (h : (civil c).Valid) :
    ∃ day, calendar.day_of_civil c = ok (some day) ∧ calendar.civil_of_day day = ok c := by
  obtain ⟨r, hr, hp⟩ := spec_imp_exists (day_of_civil_spec c)
  cases r with
  | none => exact absurd h hp
  | some day =>
    have hn := CivilDate.number_lt h
    obtain ⟨c', hc, hv, hn'⟩ := spec_imp_exists
      (civil_of_day_spec day (by omega) (by rw [hp.2]; omega))
    refine ⟨day, hr, ?_⟩
    rw [hc, civil_injective h (CivilDate.number_injective h hv (by omega))]

/-- The day number of a day in the calendar is a bijection. -/
theorem number_bijective :
    Set.BijOn CivilDate.number {c | c.Valid} (Set.Iic 3652058) := by
  refine ⟨fun c h => ?_, fun c h c' h' he => CivilDate.number_injective h h' he, fun n hn => ?_⟩
  · have := CivilDate.number_lt h
    unfold days at this
    simp only [Set.mem_Iic]
    omega
  · simp only [Set.mem_Iic] at hn
    obtain ⟨day, hd⟩ : ∃ day : I64, day.val = n :=
      ⟨IScalar.ofIntCore n (by scalar_tac), by simp⟩
    obtain ⟨c, -, hv, hn'⟩ := spec_imp_exists
      (civil_of_day_spec day (by omega) (by unfold days; omega))
    exact ⟨civil c, hv, by omega⟩

end Lemma.Proofs.Calendar
