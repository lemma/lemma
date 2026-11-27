import Generated.LemmaCore
import Specification.Library

/-! The calendar (`CORE.md` 3.4, 8.4). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Calendar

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

/-- The offset of a date, in minutes. -/
def offset : math.calendar.Date → Int
  | .Day _ o => o.val
  | .Instant _ o => o.val

/-- The microseconds from 0001-01-01T00:00 to a date, in its offset: to the start of a day. -/
def wall : math.calendar.Date → Int
  | .Day d _ => d.val * 86400000000
  | .Instant m _ => m.val

/-- The instant of a date: its microseconds in UTC. -/
def instant (d : math.calendar.Date) : Int := wall d - offset d * 60000000

/-- The number of the day a date is in, in its offset. -/
def dayOf (d : math.calendar.Date) : Int := wall d / 86400000000

/-- The time of day of a date, in microseconds. -/
def timeOf (d : math.calendar.Date) : Int := wall d % 86400000000

/-- A date is a calendar day. -/
def IsDay : math.calendar.Date → Prop
  | .Day _ _ => True
  | .Instant _ _ => False

/-- An offset is less than 24 hours either way. -/
def ValidOffset (o : Int) : Prop := -1440 < o ∧ o < 1440

/-- A date is representable: of the years 0001 to 9999 in its offset. -/
structure ValidDate (d : math.calendar.Date) : Prop where
  low : 0 ≤ wall d
  high : wall d < days * 86400000000
  offset : ValidOffset (offset d)

/-- A time is representable. -/
structure ValidTime (t : math.calendar.Time) : Prop where
  low : 0 ≤ t.micros.val
  high : t.micros.val < 86400000000
  offset : ValidOffset t.offset.val

/-- A day number is of a day of the calendar. -/
def IsCivil (day : Int) (c : CivilDate) : Prop := c.Valid ∧ (c.number : Int) = day

/-- A date is at or before another. -/
def AtOrBefore (a b : math.calendar.Date) : Prop :=
  math.calendar.compare_dates a b = ok .Less ∨ math.calendar.compare_dates a b = ok .Equal

/-- A day of the calendar moved by months: the same day of the month, or its last. -/
def CivilDate.plusMonths (c : CivilDate) (n : Int) : CivilDate :=
  let months := 12 * ((c.year : Int) - 1) + (c.month - 1) + n
  let year := (months / 12 + 1).toNat
  let month := (months % 12 + 1).toNat
  ⟨year, month, min c.day (monthLength year month)⟩

/-- A date is a calendar day. -/
structure OnDay (d : math.calendar.Date) (c : CivilDate) (o : Int) : Prop where
  form : IsDay d
  offset : offset d = o
  civil : IsCivil (dayOf d) c

/-- A range of calendar days in the offset of a date, that the date is in. -/
structure RangeOf (r : math.calendar.DateRange) (d : math.calendar.Date) (low high : CivilDate) : Prop where
  lowValid : ValidDate r.low
  highValid : ValidDate r.high
  low : OnDay r.low low (offset d)
  high : OnDay r.high high (offset d)
  after : instant r.low ≤ instant d
  before : instant d < instant r.high

/-- The first day of the month after the month of a day. -/
def CivilDate.nextMonth (c : CivilDate) : CivilDate :=
  if c.month = 12 then ⟨c.year + 1, 1, 1⟩ else ⟨c.year, c.month + 1, 1⟩

/-- A date is a calendar day that is a Monday. -/
structure OnMonday (d : math.calendar.Date) (o : Int) : Prop where
  valid : ValidDate d
  form : IsDay d
  offset : offset d = o
  weekday : weekday (dayOf d).toNat = .monday

end Lemma.Calendar
