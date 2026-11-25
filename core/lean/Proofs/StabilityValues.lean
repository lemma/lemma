import Proofs.Combinators
import Specification.Stability

/-! Outcomes of two answers (`CORE.md` 12, theorems 3 and 7): what is made of the same values is the same
outcome. -/

open Aeneas Aeneas.Std

namespace Lemma.Stability

open evaluation.values evaluation.answer ir.program evaluation.request planning.operators planning planning.rejections planning.layout Specification Proofs

variable {F F' : List Frame}

/-! ## The same outcomes -/

theorem SameOut.veto_iff {o o' : Out} (h : SameOut F F' o o') : o.IsVeto ↔ o'.IsVeto := by
  cases h <;> simp [Out.IsVeto]

theorem SameOut.waiting_iff {o o' : Out} (h : SameOut F F' o o') :
    o.IsWaiting ↔ o'.IsWaiting := by
  cases h <;> simp [Out.IsWaiting]

theorem SameOut.vetoes {o o' : Out} (h : SameOut F F' o o') (hv : o.IsVeto) : o'.IsVeto :=
  (SameOut.veto_iff h).mp hv

theorem SameOut.hasValue {o o' : Out} (h : SameOut F F' o o') {v : Val} (hv : o = .value v) :
    ∃ v', o' = .value v' ∧ SameVal F F' v v' := by
  subst hv
  cases h with
  | value h => exact ⟨_, rfl, h⟩

theorem SameVal.boolean_iff {v v' : Val} (h : SameVal F F' v v') (b : Bool) :
    v = .boolean b ↔ v' = .boolean b := by
  cases h <;> simp

theorem SameOut.boolean_iff {o o' : Out} (h : SameOut F F' o o') (b : Bool) :
    o = .value (.boolean b) ↔ o' = .value (.boolean b) := by
  cases h with
  | value h => simpa using SameVal.boolean_iff h b
  | veto => simp
  | waits h => simp

theorem sameNeeds_empty : SameNeeds F F' ∅ ∅ := ⟨by simp, by simp⟩

theorem sameNeeds_singleton {k k' : Place} (l : Lack) (h : SamePlace F F' k k') :
    SameNeeds F F' {(k, l)} {(k', l)} := by
  constructor
  · rintro _ rfl
    exact ⟨_, rfl, h, rfl⟩
  · rintro _ rfl
    exact ⟨_, rfl, h, rfl⟩

theorem forall₂_mem {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {a : α} (ha : a ∈ l) : ∃ a' ∈ l', R a a' := by
  induction h with
  | nil => simp at ha
  | cons h _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a', ha', hr⟩ := ih ha
      exact ⟨a', List.mem_cons_of_mem _ ha', hr⟩

/-- What the same outcomes wait for is the same. -/
theorem sameNeeds_waited {os os' : List Out} (h : List.Forall₂ (SameOut F F') os os') :
    SameNeeds F F' (waited os) (waited os') := by
  constructor
  · rintro n ⟨N, hN, hn⟩
    obtain ⟨o', ho', hs⟩ := forall₂_mem h hN
    cases hs with
    | waits hs =>
      obtain ⟨n', hn', hr⟩ := hs.1 n hn
      exact ⟨n', ⟨_, ho', hn'⟩, hr⟩
  · rintro n' ⟨N', hN', hn'⟩
    obtain ⟨o, ho, hs⟩ := forall₂_mem h.flip hN'
    cases hs with
    | waits hs =>
      obtain ⟨n, hn, hr⟩ := hs.2 n' hn'
      exact ⟨n, ⟨_, ho, hn⟩, hr⟩

theorem filterMap_same {α β : Type} {Q : α → α → Prop} {R : β → β → Prop} {f : α → Option β}
    {l l' : List α} (h : List.Forall₂ Q l l') (hf : ∀ a a', Q a a' → Option.Rel R (f a) (f a')) :
    List.Forall₂ R (l.filterMap f) (l'.filterMap f) := by
  induction h with
  | nil => exact .nil
  | @cons a a' l l' ha _ ih =>
    have := hf a a' ha
    rw [List.filterMap_cons, List.filterMap_cons]
    generalize f a = x at this ⊢
    generalize f a' = y at this ⊢
    cases this with
    | none => exact ih
    | some hr => exact .cons hr ih

/-! ## Values made of the same values -/

/-- The same owner in two answers. -/
def SameOwner (F F' : List Frame) : Option Usize → Option Usize → Prop :=
  Option.Rel fun w w' => Same F F' w.val w'.val

/-- A value that has no frames. -/
def Scalar : Val → Prop
  | .boolean _ => True
  | .number _ => True
  | .ratio _ => True
  | .text _ => True
  | .date _ => True
  | .time _ => True
  | _ => False

theorem scalar_same {v v' : Val} (h : SameVal F F' v v') (hs : Scalar v) : v = v' := by
  cases h <;> first | rfl | exact hs.elim

theorem scalar_refl {v : Val} (hs : Scalar v) : SameVal F F' v v := by
  cases v <;> first | exact hs.elim | constructor

theorem scalars_same {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs')
    (hs : ∀ v ∈ vs, Scalar v) : vs = vs' := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [scalar_same h (hs _ (by simp)), ih fun v hv => hs v (List.mem_cons_of_mem _ hv)]

/-- An outcome without frames. -/
def Plain : Out → Prop
  | .value v => Scalar v ∨ ∃ a b, v = .range a b ∧ Scalar a ∧ Scalar b
  | .veto _ => True
  | .waits N => N = ∅

theorem plain_refl {o : Out} (h : Plain o) : SameOut F F' o o := by
  cases o with
  | value v =>
    rcases h with h | ⟨a, b, rfl, ha, hb⟩
    · exact .value (scalar_refl h)
    · exact .value (.range (scalar_refl ha) (scalar_refl hb))
  | veto m => exact .veto
  | waits N =>
    obtain rfl : N = ∅ := h
    exact .waits sameNeeds_empty

/-- The kinds of numbers. -/
def Amounts (kind : ℚ → Val) : Prop := ∀ q, Scalar (kind q)

theorem amounts_number : Amounts .number := fun _ => trivial

theorem amounts_ratio : Amounts .ratio := fun _ => trivial

theorem plain_exact {kind : ℚ → Val} (hk : Amounts kind) (q : ℚ) : Plain (exact kind q) := by
  unfold exact
  split
  · exact .inl (hk q)
  · trivial

theorem plain_divided {kind : ℚ → Val} (hk : Amounts kind) (q r : ℚ) :
    Plain (divided kind q r) := by
  unfold divided
  split
  · trivial
  · exact plain_exact hk q

theorem plain_stepped {kind : ℚ → Val} (hk : Amounts kind) (f : ℚ → Int) (q r : ℚ) :
    Plain (stepped kind f q r) := by
  unfold stepped
  split
  · exact plain_exact hk _
  · trivial

/-- The plain outcomes that there are. -/
def Plains (o : Option Out) : Prop := ∀ x, o = some x → Plain x

theorem plains_refl {o : Option Out} (h : Plains o) : Option.Rel (SameOut F F') o o := by
  cases o with
  | none => exact .none
  | some x => exact .some (plain_refl (h x rfl))

theorem plains_some {x : Out} (h : Plain x) : Plains (some x) := by
  rintro y hy
  cases hy
  exact h

theorem plains_none : Plains none := by rintro _ ⟨⟩

theorem plains_arithmetic {kind : ℚ → Val} (hk : Amounts kind) (op : Operator) (a b : ℚ) :
    Plains (arithmetic kind op a b) := by
  unfold arithmetic
  split
  all_goals first
    | exact plains_some (plain_exact hk _)
    | exact plains_some (plain_divided hk _ _)
    | exact plains_some (plain_stepped hk _ _ _)
    | exact plains_some (.inl trivial)
    | exact plains_none

theorem plains_single {kind : ℚ → Val} (hk : Amounts kind) (op : Operator) (a : ℚ) :
    Plains (single kind op a) := by
  unfold single
  split
  all_goals first
    | exact plains_some (.inl (hk _))
    | exact plains_some (plain_stepped hk _ _ _)
    | exact plains_none

theorem compareVals_same {a a' b b' : Val} (ha : SameVal F F' a a') (hb : SameVal F F' b b') :
    compareVals a b = compareVals a' b' := by
  cases ha <;> cases hb <;> rfl

theorem plains_ordered (op : Operator) (o : Option Ordering) : Plains (ordered op o) := by
  intro x hx
  unfold ordered at hx
  split at hx
  · rw [Option.map_eq_some_iff] at hx
    obtain ⟨b, -, rfl⟩ := hx
    exact .inl trivial
  · rw [Option.map_eq_some_iff] at hx
    obtain ⟨b, -, rfl⟩ := hx
    trivial

theorem plain_dateOut (P : math.calendar.Date → Prop) : Plain (dateOut P) := by
  unfold dateOut
  split
  · exact .inl trivial
  · trivial

theorem plain_dateRangeOut (P : math.calendar.DateRange → Prop) : Plain (dateRangeOut P) := by
  unfold dateRangeOut
  split
  · exact .inr ⟨_, _, rfl, trivial, trivial⟩
  · trivial

theorem plain_shiftDuration (d : math.calendar.Date) (q : ℚ) : Plain (shiftDuration d q) := by
  unfold shiftDuration
  split
  · exact plain_dateOut _
  · trivial

theorem plain_shiftCalendar (d : math.calendar.Date) (q : ℚ) : Plain (shiftCalendar d q) := by
  unfold shiftCalendar
  split
  · exact plain_dateOut _
  · trivial

theorem plain_toTime (d : math.calendar.Date) : Plain (toTime d) := by
  unfold toTime
  split
  · exact .inl trivial
  · rfl

theorem plains_calendarOut (op : Operator) (d : math.calendar.Date) : Plains (calendarOut op d) := by
  unfold calendarOut
  split
  all_goals first
    | exact plains_some (plain_dateRangeOut _)
    | exact plains_some (plain_toTime _)
    | exact plains_none

theorem plain_approximated {kind : ℚ → Val} (hk : Amounts kind)
    (x : Result math.approximate.Approximation) : Plain (approximated kind x) := by
  unfold approximated
  split
  · unfold approximation
    split
    · exact .inl (hk _)
    all_goals trivial
  · rfl

theorem one_same {a : Val} {vs' : List Val} (h : List.Forall₂ (SameVal F F') [a] vs') :
    ∃ a', vs' = [a'] ∧ SameVal F F' a a' := by
  cases h with
  | cons h h' => cases h'; exact ⟨_, rfl, h⟩

theorem two_same {a b : Val} {vs' : List Val} (h : List.Forall₂ (SameVal F F') [a, b] vs') :
    ∃ a' b', vs' = [a', b'] ∧ SameVal F F' a a' ∧ SameVal F F' b b' := by
  cases h with
  | cons h h' =>
    obtain ⟨b', rfl, hb⟩ := one_same h'
    exact ⟨_, b', rfl, h, hb⟩

theorem one_same' {a' : Val} {vs : List Val} (h : List.Forall₂ (SameVal F F') vs [a']) :
    ∃ a, vs = [a] ∧ SameVal F F' a a' := by
  cases h with
  | cons h h' => cases h'; exact ⟨_, rfl, h⟩

theorem two_same' {a' b' : Val} {vs : List Val} (h : List.Forall₂ (SameVal F F') vs [a', b']) :
    ∃ a b, vs = [a, b] ∧ SameVal F F' a a' ∧ SameVal F F' b b' := by
  cases h with
  | cons h h' =>
    obtain ⟨b, rfl, hb⟩ := one_same' h'
    exact ⟨_, b, rfl, h, hb⟩

theorem approximates_scalars {op : Operator} {vs : List Val} (h : approximates op vs ≠ none) :
    (∀ v ∈ vs, Scalar v) ∧ Plains (approximates op vs) := by
  unfold approximates at h ⊢
  split at h
  all_goals first
    | exact absurd rfl h
    | exact ⟨by simp [Scalar], plains_some (plain_approximated amounts_number _)⟩
    | exact ⟨by simp [Scalar], plains_some (plain_approximated amounts_ratio _)⟩

theorem sameVals_symm_scalars {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs')
    (hs : ∀ v ∈ vs', Scalar v) : vs = vs' := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [ih fun v hv => hs v (List.mem_cons_of_mem _ hv)]
    have := hs _ List.mem_cons_self
    cases h <;> first | rfl | exact this.elim

theorem approximates_same (op : Operator) {vs vs' : List Val}
    (h : List.Forall₂ (SameVal F F') vs vs') :
    Option.Rel (SameOut F F') (approximates op vs) (approximates op vs') := by
  by_cases hn : approximates op vs = none
  · by_cases hn' : approximates op vs' = none
    · rw [hn, hn']
      exact .none
    · obtain ⟨hs, hp⟩ := approximates_scalars hn'
      obtain rfl := sameVals_symm_scalars h hs
      exact plains_refl hp
  · obtain ⟨hs, hp⟩ := approximates_scalars hn
    obtain rfl := scalars_same h hs
    exact plains_refl hp

/-- Values that a primitive on dates or ranges may be applied to, but for scalars. -/
inductive Ranged : Operator → List Val → Prop
  | spanDuration {a b} : Ranged .SpanDuration [.range (.date a) (.date b)]
  | spanCalendar {a b} : Ranged .SpanCalendar [.range (.date a) (.date b)]
  | lower {a b} : Ranged .Lower [.range a b]
  | upper {a b} : Ranged .Upper [.range a b]
  | range {a b} : Ranged .Range [a, b]
  | member {a lo hi} : Ranged .Member [a, .range lo hi]

theorem applyDates_cases {op : Operator} {vs : List Val} (h : applyDates op vs ≠ none) :
    Ranged op vs ∨ ((∀ v ∈ vs, Scalar v) ∧ Plains (applyDates op vs)) := by
  unfold applyDates at h ⊢
  split at h
  all_goals first
    | exact absurd rfl h
    | exact .inl (by constructor)
    | exact .inr ⟨by simp [Scalar], plains_some (.inl trivial)⟩
    | exact .inr ⟨by simp [Scalar], plains_some (plain_shiftDuration _ _)⟩
    | exact .inr ⟨by simp [Scalar], plains_some (plain_shiftCalendar _ _)⟩
    | exact .inr ⟨by simp [Scalar], plains_calendarOut _ _⟩
    | exact .inr ⟨by simp [Scalar], plains_ordered _ _⟩

theorem ranged_same {op : Operator} {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs') :
    Ranged op vs ↔ Ranged op vs' := by
  constructor
  · intro hr
    cases hr with
    | spanDuration =>
      obtain ⟨a', rfl, hv⟩ := one_same h
      cases hv with | range h1 h2 => cases h1; cases h2; exact .spanDuration
    | spanCalendar =>
      obtain ⟨a', rfl, hv⟩ := one_same h
      cases hv with | range h1 h2 => cases h1; cases h2; exact .spanCalendar
    | lower => obtain ⟨a', rfl, hv⟩ := one_same h; cases hv; exact .lower
    | upper => obtain ⟨a', rfl, hv⟩ := one_same h; cases hv; exact .upper
    | range => obtain ⟨a', b', rfl, -, -⟩ := two_same h; exact .range
    | member => obtain ⟨a', b', rfl, -, hv⟩ := two_same h; cases hv; exact .member
  · intro hr
    cases hr with
    | spanDuration =>
      obtain ⟨a', rfl, hv⟩ := one_same' h
      cases hv with | range h1 h2 => cases h1; cases h2; exact .spanDuration
    | spanCalendar =>
      obtain ⟨a', rfl, hv⟩ := one_same' h
      cases hv with | range h1 h2 => cases h1; cases h2; exact .spanCalendar
    | lower => obtain ⟨a', rfl, hv⟩ := one_same' h; cases hv; exact .lower
    | upper => obtain ⟨a', rfl, hv⟩ := one_same' h; cases hv; exact .upper
    | range => obtain ⟨a', b', rfl, -, -⟩ := two_same' h; exact .range
    | member => obtain ⟨a', b', rfl, -, hv⟩ := two_same' h; cases hv; exact .member

theorem range_same {a a' b b' : Val} (ha : SameVal F F' a a') (hb : SameVal F F' b b') :
    Option.Rel (SameOut F F') (applyDates .Range [a, b]) (applyDates .Range [a', b']) := by
  simp only [applyDates]
  rw [compareVals_same ha hb]
  refine .some ?_
  split
  · exact .veto
  · exact .value (.range hb ha)
  · exact .value (.range ha hb)

theorem applyDates_same (op : Operator) {vs vs' : List Val}
    (h : List.Forall₂ (SameVal F F') vs vs') :
    Option.Rel (SameOut F F') (applyDates op vs) (applyDates op vs') := by
  by_cases hr : Ranged op vs
  · cases hr with
    | spanDuration =>
      obtain ⟨a', rfl, hv⟩ := one_same h
      cases hv with
      | range h1 h2 => cases h1; cases h2; exact .some (.value .number)
    | spanCalendar =>
      obtain ⟨a', rfl, hv⟩ := one_same h
      cases hv with
      | range h1 h2 => cases h1; cases h2; exact .some (.value .number)
    | lower =>
      obtain ⟨a', rfl, hv⟩ := one_same h
      cases hv with
      | range h1 h2 => simp only [applyDates]; exact .some (.value h1)
    | upper =>
      obtain ⟨a', rfl, hv⟩ := one_same h
      cases hv with
      | range h1 h2 => simp only [applyDates]; exact .some (.value h2)
    | range =>
      obtain ⟨a', b', rfl, h1, h2⟩ := two_same h
      exact range_same h1 h2
    | member =>
      obtain ⟨a', b', rfl, h1, h2⟩ := two_same h
      cases h2 with
      | range h3 h4 =>
        simp only [applyDates]
        rw [compareVals_same h3 h1, compareVals_same h4 h1]
        refine .some ?_
        split
        · exact .value .boolean
        · exact .veto
  · by_cases hn : applyDates op vs = none
    · by_cases hn' : applyDates op vs' = none
      · rw [hn, hn']
        exact .none
      · rcases applyDates_cases hn' with hr' | ⟨hs, hp⟩
        · exact absurd ((ranged_same h).mpr hr') hr
        · obtain rfl := sameVals_symm_scalars h hs
          exact plains_refl hp
    · rcases applyDates_cases hn with hr' | ⟨hs, hp⟩
      · exact absurd hr' hr
      · obtain rfl := scalars_same h hs
        exact plains_refl hp

theorem sameThunks_iff {ts ts' : List Thunk} :
    SameThunks F F' ts ts' ↔ List.Forall₂ (SameThunk F F') ts ts' := by
  constructor
  · intro h
    induction ts generalizing ts' with
    | nil => cases h; exact .nil
    | cons t ts ih => cases h with | cons h1 h2 => exact .cons h1 (ih h2)
  · intro h
    induction h with
    | nil => exact .nil
    | cons h _ ih => exact .cons h ih

theorem forall₂_append {α β : Type} {R : α → β → Prop} {a b : List α} {a' b' : List β}
    (h1 : List.Forall₂ R a a') (h2 : List.Forall₂ R b b') :
    List.Forall₂ R (a ++ b) (a' ++ b') := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h ih

theorem forall₂_take {α β : Type} {R : α → β → Prop} {a : List α} {a' : List β}
    (h : List.Forall₂ R a a') (n : Nat) : List.Forall₂ R (a.take n) (a'.take n) := by
  induction h generalizing n with
  | nil => simp
  | cons h _ ih => cases n with
    | zero => simp
    | succ n => exact .cons h (ih n)

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} {a : List α} {a' : List β}
    (h : List.Forall₂ R a a') (i : Nat) : Option.Rel R a[i]? a'[i]? := by
  induction h generalizing i with
  | nil => exact .none
  | cons h _ ih => cases i with
    | zero => exact .some h
    | succ n => exact ih n

theorem forall₂_map {α β α' β' : Type} {R : α → β → Prop} {S : α' → β' → Prop} {f : α → α'}
    {g : β → β'} {a : List α} {b : List β} (h : List.Forall₂ R a b)
    (hf : ∀ x y, R x y → S (f x) (g y)) : List.Forall₂ S (a.map f) (b.map g) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (hf _ _ h) ih

theorem forall₂_reverse {α β : Type} {R : α → β → Prop} {a : List α} {b : List β}
    (h : List.Forall₂ R a b) : List.Forall₂ R a.reverse b.reverse := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.reverse_cons, List.reverse_cons]
    exact forall₂_append ih (.cons h .nil)

theorem forall₂_self {α : Type} {R : α → α → Prop} {l : List α} (h : ∀ x ∈ l, R x x) :
    List.Forall₂ R l l := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .cons (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem top_same {es es' : List Thunk} (h : SameThunks F F' es es') (q : ℚ) :
    SameOut F F' (top es q) (top es' q) := by
  unfold top
  split
  · exact .value (.list (sameThunks_iff.mpr (forall₂_take (sameThunks_iff.mp h) _)))
  · exact .veto

theorem append_same {a a' b b' : List Thunk} (ha : SameThunks F F' a a')
    (hb : SameThunks F F' b b') : SameThunks F F' (a ++ b) (a' ++ b') :=
  sameThunks_iff.mpr (forall₂_append (sameThunks_iff.mp ha) (sameThunks_iff.mp hb))

/-- Values that a primitive on lists may be applied to. -/
inductive Listed : Operator → List Val → Prop
  | append {a b} : Listed .Append [.list a, .list b]
  | top {es q} : Listed .Top [.list es, .number q]

theorem applyPlain_cases {op : Operator} {vs : List Val} (h : applyPlain op vs ≠ none) :
    Listed op vs ∨ ((∀ v ∈ vs, Scalar v) ∧ Plains (applyPlain op vs)) := by
  unfold applyPlain at h ⊢
  split at h
  all_goals first
    | exact absurd rfl h
    | exact .inl (by constructor)
    | exact .inr ⟨by simp [Scalar], plains_some (.inl trivial)⟩
    | exact .inr ⟨by simp [Scalar], plains_some (plain_exact amounts_number _)⟩
    | exact .inr ⟨by simp [Scalar], plains_some (plain_exact amounts_ratio _)⟩
    | exact .inr ⟨by simp [Scalar], plains_some (plain_divided amounts_number _ _)⟩
    | exact .inr ⟨by simp [Scalar], plains_some (plain_divided amounts_ratio _ _)⟩
    | exact .inr ⟨by simp [Scalar], plains_arithmetic amounts_number _ _ _⟩
    | exact .inr ⟨by simp [Scalar], plains_arithmetic amounts_ratio _ _ _⟩
    | exact .inr ⟨by simp [Scalar], plains_single amounts_number _ _⟩
    | exact .inr ⟨by simp [Scalar], plains_single amounts_ratio _ _⟩

theorem listed_same {op : Operator} {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs')
    (hl : Listed op vs') : Listed op vs := by
  cases hl with
  | append => obtain ⟨a, b, rfl, h1, h2⟩ := two_same' h; cases h1; cases h2; exact .append
  | top => obtain ⟨a, b, rfl, h1, h2⟩ := two_same' h; cases h1; cases h2; exact .top

theorem applyPlain_same (op : Operator) {vs vs' : List Val}
    (h : List.Forall₂ (SameVal F F') vs vs') :
    Option.Rel (SameOut F F') (applyPlain op vs) (applyPlain op vs') := by
  by_cases hl : Listed op vs
  · cases hl with
    | append =>
      obtain ⟨a, b, rfl, h1, h2⟩ := two_same h
      cases h1 with
      | list h1 => cases h2 with
        | list h2 => exact .some (.value (.list (append_same h1 h2)))
    | top =>
      obtain ⟨a, b, rfl, h1, h2⟩ := two_same h
      cases h1 with
      | list h1 => cases h2; exact .some (top_same h1 _)
  · by_cases hn : applyPlain op vs = none
    · by_cases hn' : applyPlain op vs' = none
      · rw [hn, hn']
        exact .none
      · rcases applyPlain_cases hn' with hl' | ⟨hs, hp⟩
        · exact absurd (listed_same h hl') hl
        · obtain rfl := sameVals_symm_scalars h hs
          exact plains_refl hp
    · rcases applyPlain_cases hn with hl' | ⟨hs, hp⟩
      · exact absurd hl' hl
      · obtain rfl := scalars_same h hs
        exact plains_refl hp

theorem or_same {a a' b b' : Option Out} (ha : Option.Rel (SameOut F F') a a')
    (hb : Option.Rel (SameOut F F') b b') : Option.Rel (SameOut F F') (a.or b) (a'.or b') := by
  cases ha with
  | none => exact hb
  | some h => exact .some h

/-! ### Indices -/

theorem keyEnd_same {v v' : Val} (h : SameVal F F' v v') : keyEnd v = keyEnd v' := by
  cases h <;> rfl

theorem keyPart_same {v v' : Val} (h : SameVal F F' v v') : keyPart v = keyPart v' := by
  cases h with
  | range h1 h2 => simp only [keyPart, keyEnd_same h1, keyEnd_same h2]
  | _ => rfl

theorem keyParts_same {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs') :
    vs.mapM keyPart = vs'.mapM keyPart := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.mapM_cons, List.mapM_cons, keyPart_same h, ih]

theorem sameEntries_iff {es es' : List (Usize × List Val)} : SameEntries F F' es es' ↔
    List.Forall₂ (fun e e' => Same F F' e.1.val e'.1.val ∧ e.2 = e'.2) es es' := by
  constructor
  · intro h
    induction es generalizing es' with
    | nil => cases h; exact .nil
    | cons e es ih => cases h with
      | cons h1 h2 => exact .cons ⟨h1, rfl⟩ (ih h2)
  · intro h
    induction h with
    | nil => exact .nil
    | cons h _ ih =>
      rename_i e e' _ _ _
      obtain ⟨i, key⟩ := e
      obtain ⟨i', key'⟩ := e'
      obtain ⟨h1, h2⟩ := h
      simp only at h1 h2
      subst h2
      exact .cons h1 ih

/-- The keys of the same entries. -/
theorem sameEntries_keys {es es' : List (Usize × List Val)} (h : SameEntries F F' es es') :
    es.map (·.2) = es'.map (·.2) := by
  rw [sameEntries_iff] at h
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, h.2, ih]

theorem exists_key (es : List (Usize × List Val)) (P : List Val → Prop) :
    (∃ e ∈ es, P e.2) ↔ ∃ k ∈ es.map (·.2), P k := by
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e.2, List.mem_map_of_mem he, h⟩
  · rintro ⟨k, hk, h⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    exact ⟨e, he, h⟩

theorem unordered_iff (es : List (Usize × List Val)) : Unordered es ↔
    ∃ a ∈ es.map (·.2), ∃ b ∈ es.map (·.2), compareKeys a b = none := by
  unfold Unordered
  rw [exists_key es fun a => ∃ b ∈ es, compareKeys a b.2 = none]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  exact exists_key es fun b => compareKeys a b = none

theorem distinct_iff (es : List (Usize × List Val)) : Distinct es ↔
    (es.map (·.2)).Pairwise fun a b => ¬ Conflict a b := by
  unfold Distinct
  rw [List.pairwise_map]

theorem keys_unordered {es es' : List (Usize × List Val)} (h : SameEntries F F' es es') :
    Unordered es ↔ Unordered es' := by
  rw [unordered_iff, unordered_iff, sameEntries_keys h]

theorem keys_distinct {es es' : List (Usize × List Val)} (h : SameEntries F F' es es') :
    Distinct es ↔ Distinct es' := by
  rw [distinct_iff, distinct_iff, sameEntries_keys h]

theorem entryOut_same {i i' : Usize} (key : List Val) (h : Same F F' i.val i'.val) :
    SameOut F F' (entryOut i key) (entryOut i' key) := by
  unfold entryOut
  split_ifs
  · exact .veto
  · exact .value (.index (.cons h .nil))

theorem lookupOut_same {es es' : List (Usize × List Val)} (vs : List Val)
    (h : SameEntries F F' es es') : SameOut F F' (lookupOut es vs) (lookupOut es' vs) := by
  unfold lookupOut
  have hu : (∃ e ∈ es, compareKeys e.2 vs = none) ↔ ∃ e ∈ es', compareKeys e.2 vs = none := by
    rw [exists_key es fun k => compareKeys k vs = none,
      exists_key es' fun k => compareKeys k vs = none, sameEntries_keys h]
  by_cases hn : ∃ e ∈ es, compareKeys e.2 vs = none
  · rw [ite_eq_left hn, ite_eq_left (hu.mp hn)]
    exact .veto
  · rw [ite_eq_right hn, ite_eq_right (mt hu.mpr hn)]
    clear hu hn
    rw [sameEntries_iff] at h
    induction h with
    | nil => exact .veto
    | cons h _ ih =>
      rename_i e e' _ _ _
      rw [List.find?_cons, List.find?_cons, ← h.2]
      by_cases hm : KeyMatches e.2 vs
      · simp only [hm, decide_true]
        exact .value (.instance' h.1)
      · simp only [hm, decide_false]
        exact ih

theorem entriesOf_same {v v' : Val} (h : SameVal F F' v v') :
    SameEntries F F' (entriesOf v) (entriesOf v') := by
  cases h with
  | index h => exact h
  | _ => exact .nil

theorem allEntries_same {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs') :
    SameEntries F F' (vs.flatMap entriesOf) (vs'.flatMap entriesOf) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact sameEntries_iff.mpr (forall₂_append (sameEntries_iff.mp (entriesOf_same h))
      (sameEntries_iff.mp ih))

theorem uniqueOut_same {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs') :
    SameOut F F' (uniqueOut vs) (uniqueOut vs') := by
  have he := allEntries_same h
  unfold uniqueOut
  have hu := keys_unordered he
  have hd := keys_distinct he
  simp only
  by_cases hn : Unordered (vs'.flatMap entriesOf)
  · simp only [hu.mpr hn, hn, ite_true]
    exact .veto
  · simp only [mt hu.mp hn, hn, ite_false]
    rw [decide_eq_decide.mpr hd]
    exact .value .boolean

theorem indexOut_same {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs') :
    SameOut F F' (indexOut vs) (indexOut vs') := by
  have he := allEntries_same h
  unfold indexOut
  have hu := keys_unordered he
  have hd := keys_distinct he
  simp only
  by_cases hn : Unordered (vs'.flatMap entriesOf)
  · simp only [hu.mpr hn, hn, ite_true]
    exact .veto
  · by_cases hs : Distinct (vs'.flatMap entriesOf)
    · simp only [mt hu.mp hn, hn, hd.mpr hs, hs, ite_false, ite_true]
      exact .value (.index he)
    · simp only [mt hu.mp hn, hn, mt hd.mp hs, hs, ite_false]
      exact .veto

theorem applyIndex_same (op : Operator) {vs vs' : List Val}
    (h : List.Forall₂ (SameVal F F') vs vs') :
    Option.Rel (SameOut F F') (applyIndex op vs) (applyIndex op vs') := by
  cases h with
  | nil => cases op <;> exact .none
  | cons hv hs =>
    cases op with
    | Entry =>
      cases hv with
      | instance' hi =>
        simp only [applyIndex, keyParts_same hs]
        cases List.mapM keyPart _ with
        | none => exact .none
        | some key => exact .some (entryOut_same key hi)
      | _ => exact .none
    | Lookup =>
      cases hv with
      | index he =>
        simp only [applyIndex, keyParts_same hs]
        cases List.mapM keyPart _ with
        | none => exact .none
        | some key => exact .some (lookupOut_same key he)
      | _ => exact .none
    | _ => exact .none

/-- A primitive on the same values. -/
theorem apply_same (op : Operator) {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs') :
    Option.Rel (SameOut F F') (apply op vs) (apply op vs') :=
  or_same (or_same (approximates_same op h) (or_same (applyDates_same op h) (applyPlain_same op h)))
    (applyIndex_same op h)

theorem getD_same {a a' : Option Out} (h : Option.Rel (SameOut F F') a a') :
    SameOut F F' (a.getD (.waits ∅)) (a'.getD (.waits ∅)) := by
  cases h with
  | none => exact .waits sameNeeds_empty
  | some h => exact h

theorem base_same {v v' : Val} (h : SameVal F F' v v') : SameVal F F' (base v) (base v') := by
  cases h with
  | boolean => exact .boolean
  | number => exact .number
  | ratio => exact .ratio
  | text => exact .text
  | date => exact .date
  | time => exact .time
  | instance' h => exact .instance' h
  | unowned => exact .number
  | owned => exact .number
  | range h1 h2 => exact .range h1 h2
  | list h => exact .list h
  | index h => exact .index h

theorem bases_same {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs') :
    List.Forall₂ (SameVal F F') (vs.map base) (vs'.map base) :=
  forall₂_map h fun _ _ => base_same

theorem applyBases_same (op : Operator) {vs vs' : List Val}
    (h : List.Forall₂ (SameVal F F') vs vs') :
    SameOut F F' (applyBases op vs) (applyBases op vs') := by
  unfold applyBases
  refine getD_same (apply_same op ?_)
  split
  · exact h
  · exact bases_same h

theorem measure_same (q : ℚ) (family : Usize) {owner owner' : Option Usize}
    (h : SameOwner F F' owner owner') :
    SameVal F F' (.measure q family owner) (.measure q family owner') := by
  cases h with
  | none => exact .unowned
  | some h => exact .owned h

theorem measured_same (family : Usize) {owner owner' : Option Usize} {o o' : Out}
    (h : SameOwner F F' owner owner') (ho : SameOut F F' o o') :
    SameOut F F' (measured family owner o) (measured family owner' o') := by
  cases ho with
  | value hv =>
    cases hv with
    | number => exact .value (measure_same _ _ h)
    | _ => exact .waits sameNeeds_empty
  | veto => exact .veto
  | waits hr => exact .waits sameNeeds_empty

theorem applySized_same (op : Operator) (sizing : Sizing) {owner owner' : Option Usize}
    {vs vs' : List Val} (ho : SameOwner F F' owner owner')
    (h : List.Forall₂ (SameVal F F') vs vs') :
    SameOut F F' (applySized op sizing owner vs) (applySized op sizing owner' vs') := by
  unfold applySized
  cases sizing with
  | Keep j =>
    simp only
    have hj := forall₂_getElem? h j.val
    generalize vs[j.val]? = x at hj
    generalize vs'[j.val]? = x' at hj
    cases hj with
    | none => exact .waits sameNeeds_empty
    | some hv =>
      cases hv with
      | unowned => exact measured_same _ .none (applyBases_same op h)
      | owned hw => exact measured_same _ (.some hw) (applyBases_same op h)
      | _ => exact .waits sameNeeds_empty
  | Fresh family e => exact measured_same _ ho (applyBases_same op h)

theorem foldOut_same (op : Operator) {v v' : Val} {vs vs' : List Val} (hv : SameVal F F' v v')
    (h : List.Forall₂ (SameVal F F') vs vs') :
    SameOut F F' (foldOut op v vs) (foldOut op v' vs') := by
  unfold foldOut
  have ho : SameOut F F' (.value v) (.value v') := .value hv
  generalize Out.value v = o at ho
  generalize Out.value v' = o' at ho
  induction h generalizing o o' with
  | nil => exact ho
  | cons h _ ih =>
    refine ih _ _ ?_
    cases ho with
    | value ha => exact getD_same (apply_same op (.cons ha (.cons h .nil)))
    | veto => exact .veto
    | waits hr => exact .waits hr

theorem amount_same (kind : Amount) (q : ℚ) : SameVal F F' (amount kind q) (amount kind q) := by
  cases kind
  · exact .number
  · exact .ratio

theorem sumOut_same (total : Total) {owner owner' : Option Usize} {vs vs' : List Val}
    (ho : SameOwner F F' owner owner') (h : List.Forall₂ (SameVal F F') vs vs') :
    SameOut F F' (sumOut total owner vs) (sumOut total owner' vs') := by
  cases total with
  | Amount kind => exact foldOut_same .Add (amount_same kind 0) h
  | Loose family => exact measured_same _ ho (foldOut_same .Add .number (bases_same h))
  | Owned family e => exact measured_same _ ho (foldOut_same .Add .number (bases_same h))

theorem productOut_same (kind : Amount) {vs vs' : List Val}
    (h : List.Forall₂ (SameVal F F') vs vs') :
    SameOut F F' (if vs = [] then .veto .ListEmpty
        else foldOut .Multiply (amount kind 1) vs)
      (if vs' = [] then .veto .ListEmpty
        else foldOut .Multiply (amount kind 1) vs') := by
  cases h with
  | nil => exact .veto
  | cons h1 h2 => exact foldOut_same .Multiply (amount_same kind 1) (.cons h1 h2)

/-- The same key and element in two answers. -/
def SameKeyed (F F' : List Frame) (x x' : Val × Thunk) : Prop :=
  SameVal F F' x.1 x'.1 ∧ SameThunk F F' x.2 x'.2

theorem zip_same {vs vs' : List Val} {es es' : List Thunk}
    (h : List.Forall₂ (SameVal F F') vs vs') (he : SameThunks F F' es es') :
    List.Forall₂ (SameKeyed F F') (vs.zip es) (vs'.zip es') := by
  rw [sameThunks_iff] at he
  induction h generalizing es es' with
  | nil => exact .nil
  | cons h _ ih => cases he with
    | nil => exact .nil
    | cons h1 h2 => exact .cons ⟨h, h1⟩ (ih h2)

theorem insertElement_same (descending : Bool) {x x' : Val × Thunk} {l l' : List (Val × Thunk)}
    (hx : SameKeyed F F' x x') (h : List.Forall₂ (SameKeyed F F') l l') :
    List.Forall₂ (SameKeyed F F') (insertElement descending x l)
      (insertElement descending x' l') := by
  induction h with
  | nil => exact .cons hx .nil
  | @cons y y' _ _ h hl ih =>
    unfold insertElement
    rw [compareVals_same hx.1 h.1]
    by_cases hc : compareVals x'.1 y'.1 = some (if descending then Ordering.gt else .lt)
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact .cons hx (.cons h hl)
    · rw [ite_eq_right hc, ite_eq_right hc]
      exact .cons h ih

theorem sortElements_same (descending : Bool) {es es' : List Thunk} {vs vs' : List Val}
    (he : SameThunks F F' es es') (h : List.Forall₂ (SameVal F F') vs vs') :
    SameThunks F F' (sortElements descending es vs) (sortElements descending es' vs') := by
  unfold sortElements
  rw [sameThunks_iff]
  refine forall₂_map (R := SameKeyed F F') ?_ fun _ _ h => h.2
  have key : ∀ {l l' s s' : List (Val × Thunk)}, List.Forall₂ (SameKeyed F F') l l' →
      List.Forall₂ (SameKeyed F F') s s' → List.Forall₂ (SameKeyed F F')
        (l.foldl (fun sorted x => insertElement descending x sorted) s)
        (l'.foldl (fun sorted x => insertElement descending x sorted) s') := by
    intro l l' s s' hl hs
    induction hl generalizing s s' with
    | nil => exact hs
    | cons h _ ih => exact ih (insertElement_same descending h hs)
  exact key (zip_same h he) .nil

theorem unordered_same {vs vs' : List Val} (h : List.Forall₂ (SameVal F F') vs vs') :
    (∃ a ∈ vs, ∃ b ∈ vs, compareVals a b = none) ↔
      ∃ a ∈ vs', ∃ b ∈ vs', compareVals a b = none := by
  have get : ∀ (i j : Nat) a b a' b', vs[i]? = some a → vs[j]? = some b → vs'[i]? = some a' →
      vs'[j]? = some b' → compareVals a b = compareVals a' b' := by
    intro i j a b a' b' h1 h2 h3 h4
    have e1 := forall₂_getElem? h i
    have e2 := forall₂_getElem? h j
    rw [h1, h3] at e1
    rw [h2, h4] at e2
    cases e1 with
    | some e1 => cases e2 with
      | some e2 => exact compareVals_same e1 e2
  constructor
  · rintro ⟨a, ha, b, hb, hn⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    have hi' := h.length_eq ▸ hi
    have hj' := h.length_eq ▸ hj
    refine ⟨_, List.getElem_mem hi', _, List.getElem_mem hj', ?_⟩
    rw [← get i j _ _ _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
      (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hj')]
    exact hn
  · rintro ⟨a, ha, b, hb, hn⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    have hi' := h.length_eq ▸ hi
    have hj' := h.length_eq ▸ hj
    refine ⟨_, List.getElem_mem hi', _, List.getElem_mem hj', ?_⟩
    rw [get i j _ _ _ _ (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hj')
      (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)]
    exact hn

theorem sortOut_same (descending : Bool) {es es' : List Thunk} {vs vs' : List Val}
    (he : SameThunks F F' es es') (h : List.Forall₂ (SameVal F F') vs vs') :
    SameOut F F' (sortOut descending es vs) (sortOut descending es' vs') := by
  unfold sortOut
  by_cases hu : ∃ a ∈ vs, ∃ b ∈ vs, compareVals a b = none
  · rw [ite_eq_left hu, ite_eq_left ((unordered_same h).mp hu)]
    exact .veto
  · rw [ite_eq_right hu, ite_eq_right fun c => hu ((unordered_same h).mpr c)]
    exact .value (.list (sortElements_same descending he h))

theorem keepElements_same {es es' : List Thunk} {vs vs' : List Val}
    (he : SameThunks F F' es es') (h : List.Forall₂ (SameVal F F') vs vs') :
    SameThunks F F' (keepElements es vs) (keepElements es' vs') := by
  unfold keepElements
  rw [sameThunks_iff]
  refine forall₂_map (R := SameKeyed F F') ?_ fun _ _ h => h.2
  have hz := zip_same h he
  generalize vs.zip es = l at hz
  generalize vs'.zip es' = l' at hz
  induction hz with
  | nil => exact .nil
  | @cons x x' _ _ h _ ih =>
    have hb := SameVal.boolean_iff h.1 true
    by_cases hx : x.1 = .boolean true
    · simp only [List.filter_cons, hx, hb.mp hx, decide_true, ite_true]
      exact .cons h ih
    · simp only [List.filter_cons, hx, mt hb.mpr hx, decide_false, Bool.false_eq_true, ite_false]
      exact ih

/-! ### Measures and request values -/

theorem inUnit_same (family : Usize) {owner owner' : Option Usize} (n scale : ℚ)
    (h : SameOwner F F' owner owner') :
    SameOut F F' (inUnit family owner n scale) (inUnit family owner' n scale) := by
  unfold inUnit
  split
  · split
    · exact .value (measure_same _ _ h)
    · exact .veto
  · exact .veto

theorem magnitudeIn_same (q scale : ℚ) :
    SameOut F F' (magnitudeIn q scale) (magnitudeIn q scale) := by
  unfold magnitudeIn
  split
  · split
    · exact .value .number
    · exact .veto
  · exact .veto

theorem scaleOf_same (p : Program) (family : Usize) (units : List Usize) {vs vs' : List Val}
    (h : List.Forall₂ (SameVal F F') vs vs') :
    scaleOf p family units vs = scaleOf p family units vs' := by
  have key : ∀ u, Option.Rel (fun x x' : Usize × Val => SameVal F F' x.2 x'.2)
      ((units.zip vs).find? (fun x => x.1 = u)) ((units.zip vs').find? (fun x => x.1 = u)) := by
    intro u
    induction h generalizing units with
    | nil => simp
    | cons h _ ih => cases units with
      | nil => exact .none
      | cons w units =>
        rw [List.zip_cons_cons, List.zip_cons_cons, List.find?_cons, List.find?_cons]
        by_cases hw : w = u
        · simp only [hw, decide_true]
          exact .some h
        · simp only [hw, decide_false]
          exact ih units
  funext u
  unfold scaleOf
  split
  · split
    · rfl
    · have hk := key u
      generalize (units.zip vs).find? (fun x => x.1 = u) = x at hk
      generalize (units.zip vs').find? (fun x => x.1 = u) = x' at hk
      cases hk with
      | none => rfl
      | @some y y' h =>
        obtain ⟨y1, y2⟩ := y
        obtain ⟨z1, z2⟩ := y'
        simp only at h
        cases h <;> rfl
  · rfl

/-- Two readers of one request value. -/
structure SameReader (F F' : List Frame) (x x' : Reader) : Prop where
  family : x.family = x'.family
  owner : SameOwner F F' x.owner x'.owner
  scale : x.scale = x'.scale
  offset : x.offset = x'.offset

theorem reader_same {family : Usize} {owner owner' : Option Usize} {scale : Usize → ℚ}
    {offset : I64} (h : SameOwner F F' owner owner') :
    SameReader F F' ⟨family, owner, scale, offset⟩ ⟨family, owner', scale, offset⟩ :=
  ⟨rfl, h, rfl, rfl⟩

theorem givenEnd_same {x x' : Reader} (h : SameReader F F' x x') (g : GivenEnd) :
    SameOut F F' (givenEnd x g) (givenEnd x' g) := by
  cases g with
  | Number r => exact .value .number
  | Ratio r => exact .value .ratio
  | Date d => simp only [givenEnd, h.offset]; exact .value .date
  | Time t => simp only [givenEnd, h.offset]; exact .value .time
  | Magnitude n u => simp only [givenEnd, h.family, h.scale]; exact inUnit_same _ _ _ h.owner

theorem rangeOut_same {a a' b b' : Out} (ha : SameOut F F' a a') (hb : SameOut F F' b b') :
    SameOut F F' (rangeOut a b) (rangeOut a' b') := by
  cases ha with
  | value ha => cases hb with
    | value hb => exact getD_same (range_same ha hb)
    | veto => exact .veto
    | waits hb => exact .waits hb
  | veto => exact .veto
  | waits ha => exact .waits ha

theorem givenItem_same {x x' : Reader} (h : SameReader F F' x x') (g : GivenItem) :
    SameOut F F' (givenItem x g) (givenItem x' g) := by
  cases g with
  | Boolean b => exact .value .boolean
  | Number r => exact .value .number
  | Ratio r => exact .value .ratio
  | Text t => exact .value .text
  | Date d => simp only [givenItem, h.offset]; exact .value .date
  | Time t => simp only [givenItem, h.offset]; exact .value .time
  | Magnitude n u => simp only [givenItem, h.family, h.scale]; exact inUnit_same _ _ _ h.owner
  | Range a b => exact rangeOut_same (givenEnd_same h a) (givenEnd_same h b)

theorem listOut_same {os os' : List Out} (h : List.Forall₂ (SameOut F F') os os') :
    SameOut F F' (listOut os) (listOut os') := by
  unfold listOut
  have h1 : Option.Rel (SameOut F F')
      (os.findSome? fun o => match o with | .value _ => none | o => some o)
      (os'.findSome? fun o => match o with | .value _ => none | o => some o) := by
    induction h with
    | nil => exact .none
    | cons h _ ih =>
      simp only [List.findSome?_cons]
      cases h with
      | value h => exact ih
      | veto => exact .some .veto
      | waits h => exact .some (.waits h)
  have h2 : SameThunks F F' ((os.filterMap Out.value?).map .ready)
      ((os'.filterMap Out.value?).map .ready) := by
    rw [sameThunks_iff]
    refine forall₂_map (R := SameVal F F') (filterMap_same h ?_) fun _ _ h => .ready h
    intro a a' ha
    cases ha with
    | value h => exact .some h
    | veto => exact .none
    | waits h => exact .none
  generalize (os.findSome? fun o => match o with | .value _ => none | o => some o) = x at h1
  generalize (os'.findSome? fun o => match o with | .value _ => none | o => some o) = y at h1
  cases h1 with
  | none => exact .value (.list h2)
  | some h => exact h

theorem givenOut_same {x x' : Reader} (h : SameReader F F' x x') (g : Given) :
    SameOut F F' (givenOut x g) (givenOut x' g) := by
  cases g with
  | Item i => exact givenItem_same h i
  | List is => exact listOut_same (forall₂_map (R := Eq) (forall₂_self fun _ _ => rfl)
      fun i _ e => e ▸ givenItem_same h i)
  | Rows ns => exact .waits sameNeeds_empty
  | Invalid n => exact .waits sameNeeds_empty

/-! ### What is found in outcomes -/

theorem instanceOf_none (a : Out) (h : a.NoValue) : instanceOf a = none := by
  cases a with
  | value v => exact absurd rfl (h v)
  | veto m => rfl
  | waits N => rfl

theorem instanceOf_same {a a' : Out} (h : SameOut F F' a a') :
    SameOwner F F' (instanceOf a) (instanceOf a') := by
  unfold instanceOf
  cases h with
  | value h => cases h with
    | instance' h => exact .some h
    | _ => exact .none
  | veto => exact .none
  | waits h => exact .none

/-- The elements of the list that a term has as its value. -/
def listOf (a : Out) : Option (List Thunk) :=
  match a with
  | .value (.list es) => some es
  | _ => none

theorem listOf_none (a : Out) (h : a.NoValue) : listOf a = none := by
  cases a with
  | value v => exact absurd rfl (h v)
  | veto m => rfl
  | waits N => rfl

theorem listOf_same {a a' : Out} (h : SameOut F F' a a') :
    Option.Rel (SameThunks F F') (listOf a) (listOf a') := by
  unfold listOf
  cases h with
  | value h => cases h with
    | list h => exact .some h
    | _ => exact .none
  | veto => exact .none
  | waits h => exact .none

/-- The magnitude and the owner of the measure that a term has as its value. -/
def magnitudeOf (a : Out) : Option (ℚ × Option Usize) :=
  match a with
  | .value (.measure q _ owner) => some (q, owner)
  | _ => none

theorem magnitudeOf_none (a : Out) (h : a.NoValue) : magnitudeOf a = none := by
  cases a with
  | value v => exact absurd rfl (h v)
  | veto m => rfl
  | waits N => rfl

theorem magnitudeOf_same {a a' : Out} (h : SameOut F F' a a') :
    Option.Rel (fun x x' => x.1 = x'.1 ∧ SameOwner F F' x.2 x'.2) (magnitudeOf a)
      (magnitudeOf a') := by
  unfold magnitudeOf
  cases h with
  | value h => cases h with
    | unowned => exact .some ⟨rfl, .none⟩
    | owned h => exact .some ⟨rfl, .some h⟩
    | _ => exact .none
  | veto => exact .none
  | waits h => exact .none

end Lemma.Stability
