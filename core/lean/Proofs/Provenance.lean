import Specification.Core

/-! Theorem 4 of `CORE.md` 12: every veto has a source that 3.2 names. -/

open Aeneas Aeneas.Std

namespace Lemma.Provenance

open answers programs Specification

/-! ## The sources of vetoes (3.2) -/

/-- The messages with which an operator vetoes (8). -/
def messages : Operator → List Message
  | .Add => [.BeyondExact]
  | .Subtract => [.BeyondExact]
  | .Multiply => [.BeyondExact]
  | .Divide => [.DivisionByZero, .BeyondExact]
  | .Modulo => [.DivisionByZero, .BeyondExact]
  | .Round => [.StepNotPositive, .BeyondExact]
  | .Floor => [.StepNotPositive, .BeyondExact]
  | .Ceiling => [.StepNotPositive, .BeyondExact]
  | .Less => [.NoOrdering]
  | .AtMost => [.NoOrdering]
  | .Greater => [.NoOrdering]
  | .AtLeast => [.NoOrdering]
  | .Range => [.NoOrdering]
  | .Member => [.NoOrdering]
  | .Top => [.CountNotWhole]
  | .Sqrt => [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided]
  | .Sin => [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided]
  | .Cos => [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided]
  | .Tan => [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided]
  | .Asin => [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided]
  | .Acos => [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided]
  | .Atan => [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided]
  | .Log => [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided]
  | .Exp => [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided]
  | .Power => [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided]
  | .ShiftDuration => [.NotMicroseconds, .DateOutOfRange]
  | .ShiftCalendar => [.NotMonths, .DateOutOfRange]
  | .CalendarYear => [.DateOutOfRange]
  | .CalendarMonth => [.DateOutOfRange]
  | .CalendarWeek => [.DateOutOfRange]
  | _ => []

/-- Places whose outcomes are values. -/
def Values (α : Analyses) (ps : List Place) (vs : List Val) : Prop :=
  ps.map (fun q => (α q).outcome) = vs.map .value

/-- A list operator with the elements of its list, and the frames of its bodies. -/
def Over (frames : List Frame) (α : Analyses) (place : Place) (each : Each) (es : List Thunk)
    (ks : List Usize) : Prop :=
  (α ⟨place.frame, each.list⟩).outcome = .value (.list es) ∧
    AreElements frames ks place each.scope es

/-- 7.8: a predicate with a message that is false for the value of the parameter of a place. -/
def Refuted (p : Program) (request : Request) (frames : List Frame) (α : Analyses)
    (frame : Frame) (place : Place) (x message : Usize) : Prop :=
  ∃ (definition : Definition) (parameter : Parameter) (c : Predicate) (k : Usize) (v : Val),
    definitionAt p frames place.frame = some definition ∧
    definition.parameters.val[x.val]? = some parameter ∧
    (raw p request α frame parameter place x).reading.outcome = .value v ∧
    c ∈ parameter.predicates.val ∧ c.message = message ∧
    IsPredicate frames k place parameter.scope v ∧
    (α ⟨k, c.condition⟩).outcome = .value (.boolean false)

/-- 7.8: the request gives the value of a parameter. -/
def ByRequest (p : Program) (request : Request) (frame : Frame) (place : Place) (x : Usize) :
    Prop :=
  argumentPlace p frame place.frame x = none ∧ provided request frame x ≠ none

/-- 3.2: the sites of the reasons other than `missing`: the term and the place of an occurrence,
and the reason that it is the site of. -/
inductive Site (p : Program) (request : Request) (frames : List Frame) (α : Analyses) :
    Term → Place → Why → Prop
  | user {m place} : Site p request frames α (.Veto .User m) place (.user m)
  | stated {m place} :
      Site p request frames α (.Veto .Computation m) place (.computation (.Program m))
  | invalidData {x m place frame} : frames[place.frame.val]? = some frame →
      Refuted p request frames α frame place x m → ByRequest p request frame place x →
      Site p request frames α (.Parameter x) place (.invalidData place m)
  | refuted {x m place frame} : frames[place.frame.val]? = some frame →
      Refuted p request frames α frame place x m → ¬ ByRequest p request frame place x →
      Site p request frames α (.Parameter x) place (.computation (.Program m))
  | primitive {op es place vs m} : Values α (es.val.map (⟨place.frame, ·⟩)) vs →
      applyBases op vs = .veto (.computation m) → m ∈ messages op →
      Site p request frames α (.Primitive op es) place (.computation m)
  | sized {op es sizing place vs m} : Values α (es.val.map (⟨place.frame, ·⟩)) vs →
      applyBases op vs = .veto (.computation m) → m ∈ messages op →
      Site p request frames α (.Sized op es sizing) place (.computation m)
  | quantity {q place owner scale m} :
      inUnit q.family owner (rational q.number) scale = .veto (.computation m) →
      m ∈ [Message.BeyondExact, .ScaleNotPositive] →
      Site p request frames α (.Quantity q) place (.computation m)
  | magnitude {x place q family owner scale m} :
      (α ⟨place.frame, x.measure⟩).outcome = .value (.measure q family owner) →
      magnitudeIn q scale = .veto (.computation m) →
      m ∈ [Message.BeyondExact, .ScaleNotPositive] →
      Site p request frames α (.Magnitude x) place (.computation m)
  | given {x place frame g reader m} : frames[place.frame.val]? = some frame →
      provided request frame x = some g → givenOut reader g = .veto (.computation m) →
      m ∈ [Message.BeyondExact, .ScaleNotPositive, .NoOrdering] →
      Site p request frames α (.Given x) place (.computation m)
  | sorted {each place es ks vs descending a b} : Over frames α place each es ks →
      each.operator = .Sort descending → Values α (ks.map (⟨·, each.body⟩)) vs →
      a ∈ vs → b ∈ vs → compareVals a b = none →
      Site p request frames α (.Each each) place (.computation .NoOrdering)
  | unmatched {each place es ks y} : Over frames α place each es ks →
      each.operator = .Find y →
      (∀ k ∈ ks, ∃ v, (α ⟨k, each.body⟩).outcome = .value v ∧ v ≠ .boolean true) →
      Site p request frames α (.Each each) place (.computation .NoMatch)
  | sum {each place es ks vs total owner} : Over frames α place each es ks →
      each.operator = .Sum total → Values α (ks.map (⟨·, each.body⟩)) vs →
      sumOut total owner vs = .veto (.computation .BeyondExact) →
      Site p request frames α (.Each each) place (.computation .BeyondExact)
  | product {each place es ks vs kind} : Over frames α place each es ks →
      each.operator = .Product kind → Values α (ks.map (⟨·, each.body⟩)) vs →
      foldOut .Multiply (amount kind 1) vs = .veto (.computation .BeyondExact) →
      Site p request frames α (.Each each) place (.computation .BeyondExact)
  | emptyProduct {each place kind} :
      (α ⟨place.frame, each.list⟩).outcome = .value (.list []) → each.operator = .Product kind →
      Site p request frames α (.Each each) place (.computation .ListEmpty)
  | emptyEnd {last list place} : (α ⟨place.frame, list⟩).outcome = .value (.list []) →
      Site p request frames α (.End last list) place (.computation .ListEmpty)

/-- 3.2: the site of a missing key: the request value of a parameter that the request does not
provide, and that is not read as the empty list. -/
def MissingSite (p : Program) (request : Request) (frames : List Frame) (place : Place)
    (a : Reading) (key : Place) (t : Term) : Prop :=
  ∃ x frame definition parameter, t = .Given x ∧ frames[place.frame.val]? = some frame ∧
    definitionAt p frames place.frame = some definition ∧
    definition.parameters.val[x.val]? = some parameter ∧
    provided request frame x = none ∧ parameter.declared.list = none ∧
    key = ⟨place.frame, parameter.term⟩ ∧ a = ⟨.veto (.missing {key}), {key}, {key}⟩

/-- The operands of a primitive are values for which the operator table has no row, which types
exclude. -/
inductive Undefined (frames : List Frame) (α : Analyses) : Term → Place → Prop
  | primitive {op es place vs} : Values α (es.val.map (⟨place.frame, ·⟩)) vs →
      applyBases op vs = .veto (.missing ∅) → Undefined frames α (.Primitive op es) place
  | sized {op es sizing place owner vs} : Values α (es.val.map (⟨place.frame, ·⟩)) vs →
      applySized op sizing owner vs = .veto (.missing ∅) →
      Undefined frames α (.Sized op es sizing) place
  | sum {each place es ks vs total owner} : Over frames α place each es ks →
      each.operator = .Sum total → Values α (ks.map (⟨·, each.body⟩)) vs →
      sumOut total owner vs = .veto (.missing ∅) → Undefined frames α (.Each each) place
  | product {each place es ks vs kind} : Over frames α place each es ks →
      each.operator = .Product kind → Values α (ks.map (⟨·, each.body⟩)) vs → vs ≠ [] →
      foldOut .Multiply (amount kind 1) vs = .veto (.missing ∅) →
      Undefined frames α (.Each each) place

/-- The reason of a veto is not `missing`. -/
def IsHard : Why → Prop
  | .missing _ => False
  | _ => True

theorem isHard_iff {r : Why} : IsHard r ↔ ∀ K, r ≠ .missing K := by
  cases r <;> simp [IsHard]

theorem Site.hard {p : Program} {request : Request} {frames : List Frame} {α : Analyses}
    {t : Term} {place : Place} {r : Why} (h : Site p request frames α t place r) : IsHard r := by
  cases h <;> trivial

/-! ## What the operators give -/

/-- The outcome is a value, a veto of one of the messages, or not defined. -/
def Says (ms : List Message) (o : Out) : Prop :=
  ∀ r, o = .veto r → r = .missing ∅ ∨ ∃ m ∈ ms, r = .computation m

theorem Says.value {ms : List Message} {v : Val} : Says ms (.value v) := nofun

theorem Says.veto {ms : List Message} {m : Message} (h : m ∈ ms) :
    Says ms (.veto (.computation m)) := by
  rintro r ⟨⟩
  exact .inr ⟨m, h, rfl⟩

theorem Says.none {ms : List Message} : Says ms (.veto (.missing ∅)) := by
  rintro r ⟨⟩
  exact .inl rfl

theorem exact_says {kind : ℚ → Val} {q : ℚ} {ms : List Message} (h : .BeyondExact ∈ ms) :
    Says ms (Specification.exact kind q) := by
  unfold Specification.exact
  split_ifs
  · exact .value
  · exact .veto h

theorem stepped_says {kind : ℚ → Val} {f : ℚ → Int} {q s : ℚ} :
    Says [.StepNotPositive, .BeyondExact] (stepped kind f q s) := by
  unfold stepped
  split_ifs
  · exact exact_says (by simp)
  · exact .veto (by simp)

theorem divided_says {kind : ℚ → Val} {q b : ℚ} :
    Says [.DivisionByZero, .BeyondExact] (divided kind q b) := by
  unfold divided
  split_ifs
  · exact .veto (by simp)
  · exact exact_says (by simp)

theorem approximated_says {kind : ℚ → Val} {x : Result approximate.Approximation} :
    Says [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided] (approximated kind x) := by
  unfold approximated
  split_ifs with h
  · cases h.choose
    · exact .value
    all_goals exact .veto (by simp)
  · exact .none

theorem dateOut_says {P : calendar.Date → Prop} {ms : List Message}
    (h : .DateOutOfRange ∈ ms) : Says ms (dateOut P) := by
  unfold dateOut
  split_ifs
  · exact .value
  · exact .veto h

theorem dateRangeOut_says {P : calendar.DateRange → Prop} {ms : List Message}
    (h : .DateOutOfRange ∈ ms) : Says ms (dateRangeOut P) := by
  unfold dateRangeOut
  split_ifs
  · exact .value
  · exact .veto h

theorem arithmetic_says {kind : ℚ → Val} {op : Operator} {a b : ℚ} {o : Out}
    (h : arithmetic kind op a b = some o) : Says (messages op) o := by
  cases op <;> simp only [arithmetic, Option.some.injEq, reduceCtorEq] at h <;> subst h
  all_goals first
    | exact .value
    | exact exact_says (by simp [messages])
    | exact stepped_says
    | exact divided_says

theorem single_says {kind : ℚ → Val} {op : Operator} {a : ℚ} {o : Out}
    (h : single kind op a = some o) : Says (messages op) o := by
  cases op <;> simp only [single, Option.some.injEq, reduceCtorEq] at h <;> subst h
  all_goals first
    | exact .value
    | exact stepped_says

theorem calendarOut_says {op : Operator} {d : calendar.Date} {o : Out}
    (h : calendarOut op d = some o) : Says (messages op) o := by
  cases op <;> simp only [calendarOut, Option.some.injEq, reduceCtorEq] at h <;> subst h
  case ToTime =>
    unfold toTime
    split_ifs
    · exact .value
    · exact .none
  all_goals exact dateRangeOut_says (by simp [messages])

theorem ordered_says {op : Operator} {x : Option Ordering} {o : Out}
    (h : ordered op x = some o) (his : op = .Is → x ≠ none) : Says (messages op) o := by
  cases x with
  | none =>
    cases op <;> simp only [ordered, holds, Option.map_some, Option.map_none, Option.some.injEq,
      reduceCtorEq] at h <;> subst h
    case Is => exact absurd rfl (his rfl)
    all_goals exact .veto (by simp [messages])
  | some x =>
    simp only [ordered, Option.map_eq_some_iff] at h
    obtain ⟨b, -, rfl⟩ := h
    exact .value

theorem approximates_says {op : Operator} {vs : List Val} {o : Out}
    (h : approximates op vs = some o) : Says (messages op) o := by
  unfold approximates at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    exact approximated_says

theorem applyDates_says {op : Operator} {vs : List Val} {o : Out}
    (h : applyDates op vs = some o) : Says (messages op) o := by
  unfold applyDates at h
  split at h
  case h_3 => exact calendarOut_says h
  case h_13 => exact ordered_says h (by simp [compareVals])
  case h_14 =>
    refine ordered_says h fun hop => ?_
    subst hop
    simp_all
  all_goals simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals subst h
  case h_4 =>
    unfold shiftDuration
    split_ifs
    · exact dateOut_says (by simp [messages])
    · exact .veto (by simp [messages])
  case h_5 =>
    unfold shiftCalendar
    split_ifs
    · exact dateOut_says (by simp [messages])
    · exact .veto (by simp [messages])
  all_goals try exact .value
  all_goals split
  all_goals first
    | exact .value
    | exact .veto (by simp [messages])

theorem applyPlain_says {op : Operator} {vs : List Val} {o : Out}
    (h : applyPlain op vs = some o) : Says (messages op) o := by
  unfold applyPlain at h
  split at h
  case h_15 => exact arithmetic_says h
  case h_16 => exact arithmetic_says h
  case h_17 => exact single_says h
  case h_18 => exact single_says h
  all_goals simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals subst h
  case h_2 =>
    unfold top
    split_ifs
    · exact .value
    · exact .veto (by simp [messages])
  all_goals first
    | exact .value
    | exact exact_says (by simp [messages])
    | exact divided_says

theorem apply_says {op : Operator} {vs : List Val} {o : Out}
    (h : Specification.apply op vs = some o) : Says (messages op) o := by
  unfold Specification.apply at h
  cases ha : approximates op vs with
  | some x =>
    rw [ha] at h
    exact approximates_says (ha.trans h)
  | none =>
    cases hd : applyDates op vs with
    | some x =>
      rw [ha, hd] at h
      exact applyDates_says (hd.trans h)
    | none =>
      rw [ha, hd] at h
      exact applyPlain_says h

theorem applyGet_says {op : Operator} {vs : List Val} :
    Says (messages op) ((Specification.apply op vs).getD (.veto (.missing ∅))) := by
  cases h : Specification.apply op vs with
  | none => exact .none
  | some o => exact apply_says h

theorem applyBases_says {op : Operator} {vs : List Val} :
    Says (messages op) (applyBases op vs) := applyGet_says

/-- A primitive of measures vetoes when it has no row, or its bases veto. -/
theorem measured_veto {family : Usize} {owner : Option Usize} {o : Out} {r : Why}
    (h : measured family owner o = .veto r) : r = .missing ∅ ∨ o = .veto r := by
  unfold measured at h
  split at h
  · simp at h
  · exact .inl (by simpa using h.symm)
  · exact .inr h

theorem applySized_veto {op : Operator} {sizing : Sizing} {owner : Option Usize} {vs : List Val}
    {r : Why} (h : applySized op sizing owner vs = .veto r) :
    r = .missing ∅ ∨ applyBases op vs = .veto r := by
  unfold applySized at h
  split at h
  · split at h
    · exact measured_veto h
    · exact .inl (by simpa using h.symm)
  · exact measured_veto h

theorem foldOut_says {op : Operator} {first : Val} {vs : List Val} :
    Says (messages op) (foldOut op first vs) := by
  unfold foldOut
  have hstep : ∀ (l : List Val) (total : Out), Says (messages op) total →
      Says (messages op) (l.foldl (fun total v =>
        match total with
        | .value a => (Specification.apply op [a, v]).getD (.veto (.missing ∅))
        | .veto r => .veto r) total) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons v l ih =>
      intro total h
      refine ih _ ?_
      cases total with
      | value a => exact applyGet_says
      | veto r => exact h
  exact hstep vs _ .value

theorem sumOut_says {total : Total} {owner : Option Usize} {vs : List Val} :
    Says [.BeyondExact] (sumOut total owner vs) := by
  intro r h
  unfold sumOut at h
  split at h
  · exact foldOut_says r h
  · rcases measured_veto h with h | h
    · exact .inl h
    · exact foldOut_says r h
  · rcases measured_veto h with h | h
    · exact .inl h
    · exact foldOut_says r h

/-- The outcome is a value, or a veto of one of the messages. -/
def Tells (ms : List Message) (o : Out) : Prop :=
  ∀ r, o = .veto r → ∃ m ∈ ms, r = .computation m

theorem Tells.value {ms : List Message} {v : Val} : Tells ms (.value v) := nofun

theorem Tells.veto {ms : List Message} {m : Message} (h : m ∈ ms) :
    Tells ms (.veto (.computation m)) := by
  rintro r ⟨⟩
  exact ⟨m, h, rfl⟩

theorem Tells.mono {ms ms' : List Message} {o : Out} (h : Tells ms o) (hs : ms ⊆ ms') :
    Tells ms' o := fun r hr => by
  obtain ⟨m, hm, rfl⟩ := h r hr
  exact ⟨m, hs hm, rfl⟩

theorem inUnit_tells {family : Usize} {owner : Option Usize} {n scale : ℚ} :
    Tells [.BeyondExact, .ScaleNotPositive] (inUnit family owner n scale) := by
  unfold inUnit
  split_ifs
  · exact .value
  · exact .veto (by simp)
  · exact .veto (by simp)

theorem magnitudeIn_tells {q scale : ℚ} :
    Tells [.BeyondExact, .ScaleNotPositive] (magnitudeIn q scale) := by
  unfold magnitudeIn
  split_ifs
  · exact .value
  · exact .veto (by simp)
  · exact .veto (by simp)

theorem givenEnd_tells {x : Reader} {e : GivenEnd} :
    Tells [.BeyondExact, .ScaleNotPositive, .NoOrdering] (givenEnd x e) := by
  cases e <;> first | exact .value | exact inUnit_tells.mono (by simp)

theorem rangeOut_tells {ms : List Message} {a b : Out} (ha : Tells ms a) (hb : Tells ms b)
    (hm : .NoOrdering ∈ ms) : Tells ms (rangeOut a b) := by
  cases a with
  | veto r => exact ha
  | value a =>
    cases b with
    | veto r => exact hb
    | value b =>
      simp only [rangeOut, applyDates, Option.getD_some]
      split
      · exact .veto hm
      · exact .value
      · exact .value

theorem givenItem_tells {x : Reader} {i : GivenItem} :
    Tells [.BeyondExact, .ScaleNotPositive, .NoOrdering] (givenItem x i) := by
  cases i
  case Range a b => exact rangeOut_tells givenEnd_tells givenEnd_tells (by simp)
  case Magnitude n u => exact inUnit_tells.mono (by simp)
  all_goals exact .value

theorem listOut_tells {ms : List Message} {os : List Out} (h : ∀ o ∈ os, Tells ms o) :
    Tells ms (listOut os) := by
  unfold listOut
  split
  · next r hr =>
    obtain ⟨o, ho, hor⟩ := List.exists_of_findSome?_eq_some hr
    cases o with
    | value v => simp at hor
    | veto r' =>
      obtain rfl : r' = r := by simpa using hor
      exact h _ ho
  · exact .value

theorem givenOut_tells {x : Reader} {g : Given} (h : ∀ rows, g ≠ .Rows rows) :
    Tells [.BeyondExact, .ScaleNotPositive, .NoOrdering] (givenOut x g) := by
  cases g with
  | Item i => exact givenItem_tells
  | List is =>
    refine listOut_tells fun o ho => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ho
    exact givenItem_tells
  | Rows rows => exact absurd rfl (h rows)

/-! ## Where the veto of a rule comes from -/

/-- The veto of a demanded read, or the merged keys of demanded reads, or from a source. -/
inductive Traced (α : Analyses) (reads : List (Place × Bool)) (S : Why → Prop) : Why → Prop
  | read {q r} : (q, true) ∈ reads → (α q).outcome = .veto r → Traced α reads S r
  | merged {qs : List Place} : qs ≠ [] →
      (∀ q ∈ qs, (q, true) ∈ reads ∧ (α q).isMissing) →
      Traced α reads S (.missing {k | ∃ q ∈ qs, k ∈ (α q).missing})
  | source {r} : S r → Traced α reads S r

theorem Traced.mono {α : Analyses} {reads reads' : List (Place × Bool)} {S S' : Why → Prop}
    {r : Why} (h : Traced α reads S r) (hr : reads ⊆ reads') (hs : ∀ r, S r → S' r) :
    Traced α reads' S' r := by
  cases h with
  | read hq ho => exact .read (hr hq) ho
  | merged hne hq => exact .merged hne fun q h => ⟨hr (hq q h).1, (hq q h).2⟩
  | source h => exact .source (hs _ h)

@[simp] theorem analysis_outcome (o : Out) (K A : Set Place) : (analysis o K A).outcome = o := by
  cases o <;> rfl

@[simp] theorem dependent_outcome (a b : Reading) : (dependent a b).outcome = b.outcome := by
  simp [dependent]

theorem hard_eq {a : Reading} {r : Why} : a.hard = some r ↔ a.outcome = .veto r ∧ IsHard r := by
  cases ho : a.outcome with
  | value v => simp [Reading.hard, ho]
  | veto r' =>
    cases r' <;> simp only [Reading.hard, ho, reduceCtorEq, false_iff, Option.some.injEq,
      Out.veto.injEq]
    · rintro ⟨rfl, h⟩
      exact h
    all_goals exact ⟨fun h => ⟨h, h ▸ trivial⟩, fun h => h.1⟩

section Demand

variable {β : Type} {g : β → Reading} {stops ends : Reading → Prop}

theorem readUntil_eq {l : List Reading} (h : ∀ a ∈ readUntil stops l, ¬ stops a) :
    readUntil stops l = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold readUntil at h ⊢
    split_ifs at h ⊢ with hs
    · exact absurd hs (h a (by simp))
    · rw [ih fun x hx => h x (by simp [hx])]

theorem demandUntil_eq {l : List Reading} (h : ∀ a ∈ l, ¬ ends a) :
    demandUntil ends l = l.map fun _ => true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [demandUntil, List.map_cons, List.cons.injEq, true_and]
    rw [ite_eq_right (h a (by simp)), ih fun x hx => h x (by simp [hx])]

/-- Without an operand that ends the demand, every operand that is read is demanded. -/
theorem read_demanded {items : List β} {a : Reading}
    (h : ∀ a ∈ readUntil stops (items.map g), ¬ ends a)
    (ha : a ∈ readUntil stops (items.map g)) :
    ∃ x, (x, true) ∈ items.zip (demandUntil ends (readUntil stops (items.map g))) ∧ g x = a := by
  rw [demandUntil_eq h]
  clear h
  induction items with
  | nil => simp [readUntil] at ha
  | cons x items ih =>
    simp only [List.map_cons, readUntil] at ha ⊢
    split_ifs at ha ⊢ with hs
    · exact ⟨x, by simp, (List.mem_singleton.mp ha).symm⟩
    · rcases List.mem_cons.mp ha with ha | ha
      · exact ⟨x, by simp, ha.symm⟩
      · obtain ⟨y, hy, hya⟩ := ih ha
        exact ⟨y, List.mem_cons_of_mem _ hy, hya⟩

/-- The first veto with a reason other than `missing` is demanded. -/
theorem hard_demanded {items : List β} {r : Why}
    (h : ((readUntil Reading.Definitive (items.map g)).filterMap Reading.hard).head? = some r) :
    ∃ x, (x, true) ∈ items.zip
      (demandUntil Reading.Hard (readUntil Reading.Definitive (items.map g))) ∧
      (g x).outcome = .veto r := by
  induction items with
  | nil => simp [readUntil] at h
  | cons x items ih =>
    simp only [List.map_cons, readUntil] at h ⊢
    cases hx : (g x).hard with
    | some r' =>
      refine ⟨x, ?_, ?_⟩
      · split_ifs <;> simp [demandUntil]
      · have : r' = r := by
          split_ifs at h <;> simpa [hx] using h
        subst this
        exact (hard_eq.mp hx).1
    | none =>
      split_ifs at h ⊢ with hs
      · exact absurd hx hs.2
      · rw [List.filterMap_cons_none hx] at h
        obtain ⟨y, hy, hyr⟩ := ih h
        refine ⟨y, ?_, hyr⟩
        simp [demandUntil, Reading.Hard, hx, hy]

end Demand

theorem mem_zip_map {β γ δ : Type} {f : β → γ} {l : List β} {m : List δ} {x : β} {b : δ}
    (h : (x, b) ∈ l.zip m) : (f x, b) ∈ (l.map f).zip m := by
  rw [List.zip_map_left]
  exact List.mem_map.mpr ⟨(x, b), h, rfl⟩

theorem missing_of_not {a : Reading} (h : ¬ a.isMissing) : a.missing = ∅ := by
  unfold Reading.missing
  split
  · next K hK => exact absurd ⟨K, hK⟩ h
  · rfl

theorem values_of {β : Type} {g : β → Reading} {items : List β}
    (hh : ∀ x ∈ items, (g x).hard = none) (hm : ∀ x ∈ items, ¬ (g x).isMissing) :
    items.map (fun x => (g x).outcome) = ((items.map g).filterMap Reading.value?).map .value := by
  induction items with
  | nil => rfl
  | cons x items ih =>
    have ih := ih (fun y hy => hh y (by simp [hy])) fun y hy => hm y (by simp [hy])
    have hx := hh x (by simp)
    have hx' := hm x (by simp)
    cases ho : (g x).outcome with
    | value v =>
      rw [List.map_cons, List.map_cons, List.filterMap_cons_some (b := v)
        (by simp [Reading.value?, ho]), List.map_cons, ih, ho]
    | veto r =>
      cases r with
      | missing K => exact absurd ⟨K, ho⟩ hx'
      | _ => simp [Reading.hard, ho] at hx

/-- 7.4: the veto of a strict operator. -/
theorem strict_traced {β : Type} {α : Analyses} {g : β → Reading} {at' : β → Place}
    {items : List β} {f : List Val → Out} {S : Why → Prop} {r : Why}
    (hg : ∀ x ∈ items, ∀ r, (g x).outcome = .veto r →
      (α (at' x)).outcome = .veto r ∨ S r ∧ IsHard r)
    (hf : ∀ vs, items.map (fun x => (g x).outcome) = vs.map .value → f vs = .veto r → S r)
    (h : (strict (items.map g) f).outcome = .veto r) :
    Traced α ((items.map at').zip
      (demandUntil Reading.Hard (readUntil Reading.Definitive (items.map g)))) S r := by
  simp only [strict, analysis_outcome, strictOut] at h
  split at h
  · next r' hr =>
    obtain rfl : r' = r := by simpa using h
    obtain ⟨x, hx, ho⟩ := hard_demanded hr
    rcases hg x (List.of_mem_zip hx).1 _ ho with hα | hS
    · exact .read (mem_zip_map hx) hα
    · exact .source hS.1
  · next hn =>
    have hn : ∀ a ∈ readUntil Reading.Definitive (items.map g), a.hard = none := by
      simpa using hn
    have hrs := readUntil_eq (stops := Reading.Definitive) (l := items.map g)
      fun a ha hd => hd.2 (hn a ha)
    rw [hrs] at h hn ⊢
    have hd : demandUntil Reading.Hard (items.map g) = (items.map g).map fun _ => true :=
      demandUntil_eq fun a ha hh => hh (hn a ha)
    rw [hd]
    have hin : ∀ x ∈ items, (at' x, true) ∈ (items.map at').zip
        ((items.map g).map fun _ => true) := by
      intro x hx
      rw [List.map_map, List.zip_map']
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    have hα : ∀ x ∈ items, (g x).isMissing → (α (at' x)).outcome = (g x).outcome := by
      rintro x hx ⟨K, hK⟩
      rcases hg x hx _ hK with hα | hS
      · rw [hα, hK]
      · exact hS.2.elim
    split_ifs at h with hm
    · obtain rfl : Why.missing (union ((items.map g).map Reading.missing)) = r := by simpa using h
      obtain ⟨a, ha, ham⟩ := hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      classical
      have hset : union ((items.map g).map Reading.missing) =
          {k | ∃ q ∈ (items.filter fun x => decide (g x).isMissing).map at',
            k ∈ (α q).missing} := by
        ext k
        simp only [union, List.map_map, List.mem_map, Function.comp_apply, Set.mem_ofPred_eq,
          List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
        constructor
        · rintro ⟨y, hy, hk⟩
          have hym : (g y).isMissing := by
            by_contra hc
            rw [missing_of_not hc] at hk
            exact hk
          refine ⟨y, ⟨hy, hym⟩, ?_⟩
          unfold Reading.missing at hk ⊢
          rw [hα y hy hym]
          exact hk
        · rintro ⟨y, ⟨hy, hym⟩, hk⟩
          refine ⟨y, hy, ?_⟩
          unfold Reading.missing at hk ⊢
          rw [hα y hy hym] at hk
          exact hk
      rw [hset]
      refine .merged ?_ ?_
      · exact List.ne_nil_of_mem (List.mem_map_of_mem
          (List.mem_filter.mpr ⟨hx, by simpa using ham⟩))
      · intro q hq
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
        obtain ⟨hy, hym⟩ := List.mem_filter.mp hy
        have hym : (g y).isMissing := by simpa using hym
        obtain ⟨K, hK⟩ := hym
        exact ⟨hin y hy, K, (hα y hy ⟨K, hK⟩).trans hK⟩
    · refine .source (hf _ (values_of (fun x hx => hn _ (List.mem_map_of_mem hx)) ?_) h)
      exact fun x hx hxm => hm ⟨g x, List.mem_map_of_mem hx, hxm⟩

/-- A strict operator on places. -/
theorem places_traced {α : Analyses} {ps : List Place} {f : List Val → Out} {S : Why → Prop}
    {r : Why} (hf : ∀ vs, Values α ps vs → f vs = .veto r → S r)
    (h : (strict (ps.map α) f).outcome = .veto r) : Traced α (primitiveReads α ps) S r := by
  have := strict_traced (α := α) (g := α) (at' := id) (S := S)
    (fun x _ r hr => .inl hr) hf h
  rwa [List.map_id] at this

/-- 7.5: the veto of a junction. -/
theorem junction_traced {α : Analyses} {β : Bool} {ps : List Place} {S : Why → Prop} {r : Why}
    (h : (junctionOf α β ps).outcome = .veto r) : Traced α (junctionReads α β ps) S r := by
  simp only [junctionOf, junction] at h
  split_ifs at h with hd
  simp only [analysis_outcome, junctionOut] at h
  split_ifs at h with ha
  split at h
  · next r' hr =>
    obtain rfl : r' = r := by simpa using h
    obtain ⟨a, har, hwhy⟩ := List.mem_filterMap.mp (List.mem_of_head? hr)
    obtain ⟨q, hq, rfl⟩ := read_demanded (ends := Reading.Absorbs β)
      (fun a hm hab => ha ⟨a, hm, hab⟩) har
    refine .read hq ?_
    unfold Reading.why? at hwhy
    split at hwhy
    · simp at hwhy
    · next hv => rw [hv]; simpa using hwhy
  · simp at h

/-- 7.6: the veto of a choice. -/
theorem choose_traced {α : Analyses} {d : Option Place} {S : Why → Prop} {r : Why} :
    ∀ {cs : List (Place × Place)},
    (d = none → (∀ c ∈ cs, ∃ v, (α c.1).outcome = .value v ∧ v ≠ .boolean true) →
      S (.computation .NoMatch)) →
    (choose α cs d).outcome = .veto r → Traced α (chooseReads α cs d true) S r
  | [], hS, h => by
    cases d with
    | none =>
      obtain rfl : Why.computation .NoMatch = r := by simpa [choose, ending, fixed] using h
      exact .source (hS rfl (by simp))
    | some d => exact .read (q := d) (by simp [chooseReads, endingReads]) h
  | (c, b) :: rest, hS, h => by
    simp only [choose, branch] at h
    simp only [chooseReads, Bool.true_and]
    have hrest : ∀ v, (α c).outcome = .value v → v ≠ .boolean true →
        (choose α rest d).outcome = .veto r → Traced α (chooseReads α rest d true) S r := by
      intro v hv hne hr
      refine choose_traced (fun hd hall => hS hd ?_) hr
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨v, hv, hne⟩
      · exact hall x hx
    cases hc : (α c).outcome with
    | veto r' =>
      have : r' = r := by
        split_ifs at h <;> simpa [hc, fixed] using h
      subst this
      exact .read (q := c) (by simp) hc
    | value v =>
      by_cases hv : v = .boolean true
      · subst hv
        have hb : (α b).outcome = .veto r := by
          split_ifs at h <;> simpa [hc] using h
        exact .read (q := b) (by split_ifs <;> first | contradiction | simp) hb
      · have hr : (choose α rest d).outcome = .veto r := by
          split_ifs at h
          all_goals
            revert h
            rw [hc]
            split
            · next heq => exact absurd (by simpa using heq) hv
            · simp
            · next heq => simp at heq
        have hno : ∃ v', Out.value v = .value v' ∧ v' ≠ .boolean true := ⟨v, rfl, hv⟩
        have hyes : ¬ Out.value v = .value (.boolean true) := by simpa using hv
        refine (hrest v hc hv hr).mono ?_ fun _ h => h
        split_ifs
        · simp
        · have hdec : @decide _ (Classical.propDecidable
              (∃ v', Out.value v = .value v' ∧ v' ≠ .boolean true)) = true :=
            @decide_eq_true _ (Classical.propDecidable _) hno
          rw [hdec]
          exact fun x hx => by simp [hx]

/-- A read of another place. -/
theorem follows_traced {α : Analyses} {q : Place} {a : Reading} {reads : List (Place × Bool)}
    {S : Why → Prop} {r : Why} (h : Follows α q a reads) (ha : a.outcome = .veto r) :
    Traced α reads S r := by
  obtain ⟨rfl, rfl⟩ := h
  exact .read (q := q) (by simp) ha

theorem force_traced {α : Analyses} {x : Thunk} {S : Why → Prop} {r : Why}
    (h : (force α x).1.outcome = .veto r) : Traced α (force α x).2 S r := by
  cases x with
  | ready v => simp [force, settledValue] at h
  | place q => exact .read (q := q) (by simp [force]) h

theorem headed_traced {α : Analyses} {head : Place} {rest : Reading × List (Place × Bool)}
    {a : Reading} {reads : List (Place × Bool)} {S : Why → Prop} {r : Why}
    (h : (a, reads) = headed α head rest) (ha : a.outcome = .veto r)
    (hr : rest.1.outcome = .veto r → Traced α rest.2 S r) : Traced α reads S r := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rw [dependent_outcome] at ha
  exact (hr ha).mono (by simp) fun _ h => h

theorem scaled_traced {p : Program} {α : Analyses} {d family owner : Usize} {units : List Usize}
    {f : (Usize → ℚ) → Out} {S : Why → Prop} {r : Why}
    (hf : ∀ scale, f scale = .veto r → S r)
    (h : (scaled p α d family units owner f).1.outcome = .veto r) :
    Traced α (scaled p α d family units owner f).2 S r :=
  places_traced (fun _ _ h => hf _ h) h

theorem sum_traced {α : Analyses} {frame : Usize} {total : Total} {ps : List Place}
    {S : Why → Prop} {r : Why}
    (hf : ∀ vs owner, Values α ps vs → sumOut total owner vs = .veto r → S r)
    (h : (sumRule α frame total ps).1.outcome = .veto r) :
    Traced α (sumRule α frame total ps).2 S r := by
  unfold sumRule at h ⊢
  simp only at h ⊢
  split at h
  · next family e =>
    split at h
    · exact .read (q := ⟨frame, e⟩) (by simp) h
    · exact headed_traced rfl h fun h => places_traced (fun vs hv h => hf vs _ hv h) h
  · next hne =>
    cases total with
    | Owned family e => exact absurd rfl (hne family e)
    | _ => exact places_traced (fun vs hv h => hf vs _ hv h) h

section Rules

variable {p : Program} {request : Request} {frames : List Frame} {α : Analyses} {place : Place}
  {a : Reading} {reads : List (Place × Bool)} {r : Why}

/-- What an occurrence is the source of. -/
def Source (p : Program) (request : Request) (frames : List Frame) (α : Analyses) (place : Place)
    (a : Reading) (t : Term) (r : Why) : Prop :=
  Site p request frames α t place r ∨
  (∃ key, r = .missing {key} ∧ MissingSite p request frames place a key t) ∨
  (r = .missing ∅ ∧ Undefined frames α t place)

theorem raw_traced {frame : Frame} {parameter : Parameter} {x : Usize} {S : Why → Prop}
    (h : (raw p request α frame parameter place x).reading.outcome = .veto r) :
    Traced α (raw p request α frame parameter place x).reads S r := by
  unfold raw at h ⊢
  simp only at h ⊢
  split at h
  · next b _ => exact .read (q := b) (by simp) h
  · split at h
    · exact .read (q := ⟨place.frame, parameter.given⟩) (by simp) h
    · split at h
      · next t _ => exact .read (q := ⟨place.frame, t⟩) (by simp) h
      · exact .read (q := ⟨place.frame, parameter.given⟩) (by simp) h

theorem raw_provided {frame : Frame} {parameter : Parameter} {x : Usize} :
    (raw p request α frame parameter place x).provided = true ↔
      ByRequest p request frame place x := by
  unfold raw ByRequest
  simp only
  split
  · simp_all
  · split
    · simp_all
    · split <;> simp_all

theorem parameter_traced {x : Usize}
    (h : ParameterRule p request frames α place x a reads) (ha : a.outcome = .veto r) :
    Traced α reads (Source p request frames α place a (.Parameter x)) r := by
  obtain ⟨frame, definition, parameter, hf, hd, hp, h⟩ := h
  rcases h with ⟨-, rfl, rfl⟩ | ⟨v, k, hv, -, hk, rfl, rfl⟩
  · exact raw_traced ha
  · rw [dependent_outcome] at ha
    refine (strict_traced (α := α) (at' := fun c : Predicate => ⟨k, c.condition⟩)
      (S := Source p request frames α place _ (.Parameter x)) ?_ ?_ ha).mono
      (List.subset_append_right _ _) fun _ h => h
    · intro c hc r' hr
      unfold Specification.check at hr
      split_ifs at hr with hfalse
      · right
        obtain rfl : refusal place _ c.message = r' := by simpa using hr
        have hre : Refuted p request frames α frame place x c.message :=
          ⟨definition, parameter, c, k, v, hd, hp, hv, hc, rfl, hk, hfalse⟩
        unfold refusal
        split_ifs with hprov
        · exact ⟨.inl (.invalidData hf hre (raw_provided.mp hprov)), trivial⟩
        · exact ⟨.inl (.refuted hf hre fun hb => hprov (raw_provided.mpr hb)), trivial⟩
      · exact .inl hr
    · intro vs _ h
      simp at h

theorem given_traced {x : Usize}
    (h : GivenRule p request frames α place x a reads) (ha : a.outcome = .veto r) :
    Traced α reads (Source p request frames α place a (.Given x)) r := by
  obtain ⟨frame, definition, parameter, hf, hd, hp, h⟩ := h
  split at h
  · obtain ⟨-, d, is, -, -, rfl⟩ := h
    simp [settledValue] at ha
  · next g hne hg =>
    have hsite : ∀ reader, givenOut reader g = .veto r →
        Source p request frames α place a (.Given x) r := by
      intro reader ho
      obtain ⟨m, hm, rfl⟩ := givenOut_tells (fun rows hr => hne rows hr) _ ho
      exact .inl (.given hf hg ho hm)
    split at h
    · unfold GivenMeasure at h
      split at h
      · obtain ⟨rfl, rfl⟩ := h
        exact .source (hsite _ ha)
      · next e =>
        simp only at h
        split at h
        · exact follows_traced h ha
        · obtain ⟨d, -, h⟩ := h
          exact headed_traced h ha (scaled_traced fun scale h => hsite _ h)
    · obtain ⟨rfl, rfl⟩ := h
      exact .source (hsite _ ha)
  · next hnone =>
    obtain ⟨rfl, h⟩ := h
    split_ifs at h with hl
    · subst h
      obtain rfl : Why.missing _ = r := by simpa using ha
      exact .source (.inr (.inl ⟨_, rfl, x, frame, definition, parameter, rfl, hf, hd, hp, hnone,
        hl, rfl, rfl⟩))
    · subst h
      simp [settledValue] at ha

theorem each_traced {each : Each}
    (h : EachRule frames α place each a reads) (ha : a.outcome = .veto r) :
    Traced α reads (Source p request frames α place a (.Each each)) r := by
  unfold EachRule at h
  simp only at h
  split at h
  · next es hes =>
    obtain ⟨ks, hks, h⟩ := h
    have hover : Over frames α place each es ks := ⟨hes, hks⟩
    obtain ⟨rfl, rfl⟩ := h
    rw [dependent_outcome] at ha
    generalize dependent _ _ = a at *
    refine Traced.mono (reads := (eachOf α place.frame each.operator es ks each.body).2) ?_
      (by simp) fun _ h => h
    cases hop : each.operator with
    | Map => simp [eachOf, hop, settledValue] at ha
    | Filter =>
      rw [hop] at ha
      exact places_traced (fun vs _ h => by simp at h) ha
    | «Sort» descending =>
      rw [hop] at ha
      refine places_traced (fun vs hv h => ?_) ha
      unfold sortOut at h
      split_ifs at h with hn
      obtain ⟨x, hx, y, hy, hxy⟩ := hn
      obtain rfl : Why.computation .NoOrdering = r := by simpa using h
      exact .inl (.sorted hover hop hv hx hy hxy)
    | Find y =>
      rw [hop] at ha
      refine choose_traced (fun _ hall => .inl (.unmatched hover hop ?_)) ha
      intro k hk
      exact hall (⟨k, each.body⟩, ⟨k, y⟩) (List.mem_map.mpr ⟨k, hk, rfl⟩)
    | Junction β =>
      rw [hop] at ha
      exact junction_traced ha
    | Sum total =>
      rw [hop] at ha
      refine sum_traced (fun vs owner hv h => ?_) ha
      rcases sumOut_says _ h with rfl | ⟨m, hm, rfl⟩
      · exact .inr (.inr ⟨rfl, .sum hover hop hv h⟩)
      · obtain rfl : m = .BeyondExact := by simpa using hm
        exact .inl (.sum hover hop hv h)
    | Product kind =>
      rw [hop] at ha
      refine places_traced (fun vs hv h => ?_) ha
      split_ifs at h with hnil
      · obtain rfl : Why.computation .ListEmpty = r := by simpa using h
        have hks' : ks = [] := by simpa [Values, hnil] using hv
        have hes' : es = [] := by
          have := hks.1
          rw [hks', List.length_nil] at this
          exact List.eq_nil_of_length_eq_zero this.symm
        subst hes'
        exact .inl (.emptyProduct hes hop)
      · rcases foldOut_says _ h with rfl | ⟨m, hm, rfl⟩
        · exact .inr (.inr ⟨rfl, .product hover hop hv hnil h⟩)
        · obtain rfl : m = .BeyondExact := by simpa [messages] using hm
          exact .inl (.product hover hop hv h)
  · exact follows_traced h ha

theorem end_traced {last : Bool} {list : Usize}
    (h : EndRule α ⟨place.frame, list⟩ last a reads) (ha : a.outcome = .veto r) :
    Traced α reads (Source p request frames α place a (.End last list)) r := by
  unfold EndRule at h
  split at h
  · next es hes =>
    simp only at h
    split at h
    · obtain ⟨rfl, rfl⟩ := h
      rw [dependent_outcome] at ha
      exact (force_traced ha).mono (by simp) fun _ h => h
    · next hn =>
      have hnil : es = [] := by
        split_ifs at hn <;> simpa using hn
      subst hnil
      obtain ⟨rfl, rfl⟩ := h
      rw [dependent_outcome] at ha
      obtain rfl : Why.computation .ListEmpty = r := by simpa [fixed] using ha
      exact .source (.inl (.emptyEnd hes))
  · exact follows_traced h ha

theorem project_traced {operand : Place} {label : Usize} {S : Why → Prop}
    (h : ProjectRule p frames α operand label a reads) (ha : a.outcome = .veto r) :
    Traced α reads S r := by
  unfold ProjectRule at h
  split at h
  · exact follows_traced h ha
  · obtain ⟨definition, f, -, -, rfl, rfl⟩ := h
    rw [dependent_outcome] at ha
    exact .read (by simp) ha

theorem quantity_traced {q : Quantity}
    (h : QuantityRule p frames α place q a reads) (ha : a.outcome = .veto r) :
    Traced α reads (Source p request frames α place a (.Quantity q)) r := by
  have hsite : ∀ owner scale, inUnit q.family owner (rational q.number) scale = .veto r →
      Source p request frames α place a (.Quantity q) r := by
    intro owner scale ho
    obtain ⟨m, hm, rfl⟩ := inUnit_tells _ ho
    exact .inl (.quantity ho hm)
  unfold QuantityRule at h
  split at h
  · obtain ⟨rfl, rfl⟩ := h
    exact .source (hsite _ _ ha)
  · simp only at h
    split at h
    · exact follows_traced h ha
    · obtain ⟨d, -, h⟩ := h
      exact headed_traced h ha (scaled_traced fun scale h => hsite _ _ h)

theorem magnitude_traced {m : Magnitude}
    (h : MagnitudeRule p frames α place m a reads) (ha : a.outcome = .veto r) :
    Traced α reads (Source p request frames α place a (.Magnitude m)) r := by
  have hsite : ∀ q family owner scale,
      (α ⟨place.frame, m.measure⟩).outcome = .value (.measure q family owner) →
      magnitudeIn q scale = .veto r →
      Source p request frames α place a (.Magnitude m) r := by
    intro q family owner scale hv ho
    obtain ⟨n, hn, rfl⟩ := magnitudeIn_tells _ ho
    exact .inl (.magnitude hv ho hn)
  unfold MagnitudeRule at h
  simp only at h
  split at h
  · next hv =>
    obtain ⟨d, -, h⟩ := h
    exact headed_traced h ha (scaled_traced fun scale h => hsite _ _ _ _ hv h)
  · next hv => exact headed_traced h ha fun h => .source (hsite _ _ _ _ hv h)
  · exact follows_traced h ha

theorem sized_traced {op : Operator} {es : alloc.vec.Vec Usize} {sizing : Sizing}
    (h : SizedRule α place op es.val sizing a reads) (ha : a.outcome = .veto r) :
    Traced α reads (Source p request frames α place a (.Sized op es sizing)) r := by
  have hsite : ∀ owner vs, Values α (es.val.map (⟨place.frame, ·⟩)) vs →
      applySized op sizing owner vs = .veto r →
      Source p request frames α place a (.Sized op es sizing) r := by
    intro owner vs hv ho
    by_cases hr : r = .missing ∅
    · subst hr
      exact .inr (.inr ⟨rfl, .sized hv ho⟩)
    · have hb := (applySized_veto ho).resolve_left hr
      obtain ⟨m, hm, rfl⟩ := (applyBases_says _ hb).resolve_left hr
      exact .inl (.sized hv hb hm)
  unfold SizedRule at h
  simp only at h
  split at h
  · split at h
    · exact follows_traced h ha
    · exact headed_traced h ha (places_traced fun vs hv h => hsite _ vs hv h)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact places_traced (fun vs hv h => hsite _ vs hv h) ha

/-- The veto of every term comes from what it demands, or the term is its source. -/
theorem rule_traced {t : Term} (h : Rule p request frames α place a reads t)
    (ha : a.outcome = .veto r) :
    Traced α reads (Source p request frames α place a t) r := by
  cases t with
  | Parameter x => exact parameter_traced h ha
  | Given x => exact given_traced h ha
  | Read l =>
    obtain ⟨_, _, _, -, -, -, h⟩ := h
    exact follows_traced h ha
  | Binder k =>
    obtain ⟨_, _, -, -, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact force_traced ha
  | Implicit g =>
    obtain ⟨_, _, -, -, h⟩ := h
    split at h
    · exact follows_traced h ha
    · obtain ⟨_, -, h⟩ := h
      exact follows_traced h ha
  | Project e label ds => exact project_traced h ha
  | Primitive op es =>
    obtain ⟨rfl, rfl⟩ := h
    refine places_traced (fun vs hv h => ?_) ha
    rcases applyBases_says _ h with rfl | ⟨m, hm, rfl⟩
    · exact .inr (.inr ⟨rfl, .primitive hv h⟩)
    · exact .inl (.primitive hv h hm)
  | Junction β es =>
    obtain ⟨rfl, rfl⟩ := h
    exact junction_traced ha
  | Choose d bs =>
    obtain ⟨rfl, rfl⟩ := h
    exact choose_traced (by simp) ha
  | Veto k m =>
    obtain ⟨rfl, rfl⟩ := h
    cases k with
    | User =>
      obtain rfl : Why.user m = r := by simpa [Specification.veto, fixed] using ha
      exact .source (.inl .user)
    | Computation =>
      obtain rfl : Why.computation (.Program m) = r := by simpa [Specification.veto, fixed] using ha
      exact .source (.inl .stated)
  | Each each => exact each_traced h ha
  | End last list => exact end_traced h ha
  | Quantity q => exact quantity_traced h ha
  | Magnitude m => exact magnitude_traced h ha
  | Sized op es sizing => exact sized_traced h ha
  | Apply application =>
    obtain ⟨_, _, -, rfl, -⟩ := h
    simp [settledValue] at ha
  | Own =>
    obtain ⟨_, -, rfl, -⟩ := h
    simp [settledValue] at ha
  | Probe e =>
    obtain ⟨rfl, -⟩ := h
    simp [probe] at ha
  | _ =>
    obtain ⟨rfl, -⟩ := h
    simp [settledValue] at ha

end Rules

/-! ## Answers -/

/-- 10.1: an entry demands another, and itself. -/
inductive Demands (answer : Answer) : Nat → Nat → Prop
  | refl {i} : Demands answer i i
  | step {i j k e r} : answer.entries.val[i]? = some e → r ∈ e.reads.val → r.demanded = true →
      r.entry.val = j → Demands answer j k → Demands answer i k

/-- The analyses of the places of an answer. -/
noncomputable abbrev analyses (answer : Answer) : Analyses := analysisAt answer.entries.val

/-- No entry is an operator on values for which the operator table has no row. -/
def Defined (p : Program) (answer : Answer) : Prop :=
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
    ¬ Undefined answer.frames.val (analyses answer) node.term e.place

/-- The entry of a missing site (3.2), and its key. -/
def IsMissingSite (p : Program) (request : Request) (answer : Answer) (j : Nat) (key : Place) :
    Prop :=
  ∃ e node, answer.entries.val[j]? = some e ∧ p.terms.val[e.place.term.val]? = some node ∧
    MissingSite p request answer.frames.val e.place (reading e.analysis) key node.term

section Answers

variable {p : Program} {request : Request} {answer : Answer}

theorem analysisAt_entry {entries : List Entry} (hn : (entries.map (·.place)).Nodup) {e : Entry}
    (he : e ∈ entries) : analysisAt entries e.place = reading e.analysis := by
  unfold analysisAt
  split
  · next e' hf =>
    have hp : e'.place = e.place := by simpa using List.find?_some hf
    rw [List.inj_on_of_nodup_map hn (List.mem_of_find?_eq_some hf) he hp]
  · next hf => simpa using List.find?_eq_none.mp hf e he

/-- A place that is read with demand is a demanded earlier entry. -/
theorem read_entry (h : IsAnswer p request answer) {i : Nat} {e : Entry}
    (he : answer.entries.val[i]? = some e) {reads : List (Place × Bool)}
    (hr : readPlaces answer.entries.val e.reads.val = reads.map fun r => (some r.1, r.2))
    {q : Place} (hq : (q, true) ∈ reads) :
    ∃ r ∈ e.reads.val, r.demanded = true ∧ r.entry.val < i ∧
      ∃ e', answer.entries.val[r.entry.val]? = some e' ∧
        analyses answer q = reading e'.analysis := by
  have hmem : (some q, true) ∈ readPlaces answer.entries.val e.reads.val := by
    rw [hr]
    exact List.mem_map.mpr ⟨_, hq, rfl⟩
  obtain ⟨r, hrm, hrq⟩ := List.mem_map.mp hmem
  obtain ⟨hp, hd⟩ := Prod.mk.inj hrq
  obtain ⟨e', he', hq'⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp he
  refine ⟨r, hrm, hd, h.before i hi r hrm, e', he', ?_⟩
  subst hq'
  exact analysisAt_entry h.once (List.mem_of_getElem? he')

/-- The veto of an entry comes from what it demands, or the entry is its source. -/
theorem entry_traced (h : IsAnswer p request answer) {i : Nat} {e : Entry}
    (he : answer.entries.val[i]? = some e) {r : Why}
    (hr : (reading e.analysis).outcome = .veto r) :
    ∃ node reads, p.terms.val[e.place.term.val]? = some node ∧
      readPlaces answer.entries.val e.reads.val = reads.map (fun r => (some r.1, r.2)) ∧
      Traced (analyses answer) reads
        (Source p request answer.frames.val (analyses answer) e.place (reading e.analysis)
          node.term) r := by
  obtain ⟨node, _, hn, -, -, reads, hreads, hrule⟩ := h.ruled e (List.mem_of_getElem? he)
  exact ⟨node, reads, hn, hreads, rule_traced hrule hr⟩

/-- Theorem 4 of 12, for the reasons other than `missing`: a veto is that of a demanded entry that
is a site of its reason, and that demands no entry with that veto. -/
theorem veto_source (h : IsAnswer p request answer) {i : Nat} {e : Entry}
    (he : answer.entries.val[i]? = some e) {r : Why}
    (hr : (reading e.analysis).outcome = .veto r) (hh : ∀ K, r ≠ .missing K) :
    ∃ j e' node, Demands answer i j ∧ answer.entries.val[j]? = some e' ∧
      (reading e'.analysis).outcome = .veto r ∧
      (∀ x ∈ e'.reads.val, x.demanded = true → ∀ e'', answer.entries.val[x.entry.val]? = some e'' →
        (reading e''.analysis).outcome ≠ .veto r) ∧
      p.terms.val[e'.place.term.val]? = some node ∧
      Site p request answer.frames.val (analyses answer) node.term e'.place r := by
  induction i using Nat.strong_induction_on generalizing e with
  | _ i ih =>
    by_cases hdeep : ∃ x ∈ e.reads.val, x.demanded = true ∧
        ∃ e', answer.entries.val[x.entry.val]? = some e' ∧
          (reading e'.analysis).outcome = .veto r
    · obtain ⟨x, hx, hd, e', he', hr'⟩ := hdeep
      have hlt : x.entry.val < i := by
        obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp he
        exact h.before i hi x hx
      obtain ⟨j, e'', node, hj, hrest⟩ := ih _ hlt he' hr'
      exact ⟨j, e'', node, .step he hx hd rfl hj, hrest⟩
    · obtain ⟨node, reads, hn, hreads, ht⟩ := entry_traced h he hr
      refine ⟨i, e, node, .refl, he, hr,
        fun x hx hd e' he' hr' => hdeep ⟨x, hx, hd, e', he', hr'⟩, hn, ?_⟩
      cases ht with
      | read hq hqr =>
        obtain ⟨x, hx, hd, -, e', he', hα⟩ := read_entry h he hreads hq
        exact absurd ⟨x, hx, hd, e', he', hα ▸ hqr⟩ hdeep
      | merged => exact absurd rfl (hh _)
      | source hs =>
        rcases hs with hs | ⟨key, rfl, -⟩ | ⟨rfl, -⟩
        · exact hs
        · exact absurd rfl (hh _)
        · exact absurd rfl (hh _)

/-- The sites of the keys of several sets. -/
theorem merge_sites {P : Nat → Place → Prop} {f : Place → Set Place} {qs : List Place}
    (h : ∀ q ∈ qs, ∃ S : List Nat, S ≠ [] ∧ (∀ j ∈ S, ∃ key, P j key) ∧
      f q = {k | ∃ j ∈ S, P j k}) (hne : qs ≠ []) :
    ∃ S : List Nat, S ≠ [] ∧ (∀ j ∈ S, ∃ key, P j key) ∧
      {k | ∃ q ∈ qs, k ∈ f q} = {k | ∃ j ∈ S, P j k} := by
  have hall : ∃ S : List Nat, (qs ≠ [] → S ≠ []) ∧ (∀ j ∈ S, ∃ key, P j key) ∧
      {k | ∃ q ∈ qs, k ∈ f q} = {k | ∃ j ∈ S, P j k} := by
    clear hne
    induction qs with
    | nil => exact ⟨[], by simp, by simp, by simp⟩
    | cons q qs ih =>
      obtain ⟨S, -, hP, hS⟩ := ih fun x hx => h x (by simp [hx])
      obtain ⟨T, hT, hQ, hTq⟩ := h q (by simp)
      refine ⟨T ++ S, fun _ => by simp [hT], ?_, ?_⟩
      · intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · exact hQ j hj
        · exact hP j hj
      · ext k
        have hk := Set.ext_iff.mp hS k
        have hk' := Set.ext_iff.mp hTq k
        simp only [Set.mem_ofPred_eq] at hk hk' ⊢
        simp only [List.mem_cons, List.mem_append, or_and_right, exists_or, exists_eq_left, hk,
          hk']
  obtain ⟨S, hS, hrest⟩ := hall
  exact ⟨S, hS hne, hrest⟩

/-- Theorem 4 of 12, for `missing`, with what excludes operators without a row: that no veto of an
entry is of no keys. -/
theorem missing_source_of (h : IsAnswer p request answer)
    (hd : ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
      (reading e.analysis).outcome = .veto (.missing ∅) →
      ¬ Undefined answer.frames.val (analyses answer) node.term e.place)
    {i : Nat} {e : Entry} (he : answer.entries.val[i]? = some e) {K : Set Place}
    (hK : (reading e.analysis).outcome = .veto (.missing K)) :
    K.Nonempty ∧ ∃ S : List Nat, S ≠ [] ∧
      (∀ j ∈ S, Demands answer i j ∧ ∃ key, IsMissingSite p request answer j key) ∧
      K = {k | ∃ j ∈ S, IsMissingSite p request answer j k} := by
  have hmain : ∃ S : List Nat, S ≠ [] ∧
      (∀ j ∈ S, ∃ key, Demands answer i j ∧ IsMissingSite p request answer j key) ∧
      K = {k | ∃ j ∈ S, Demands answer i j ∧ IsMissingSite p request answer j k} := by
    induction i using Nat.strong_induction_on generalizing e K with
    | _ i ih =>
      obtain ⟨node, reads, hn, hreads, ht⟩ := entry_traced h he hK
      have hread : ∀ q K', (q, true) ∈ reads → (analyses answer q).outcome = .veto (.missing K') →
          ∃ S : List Nat, S ≠ [] ∧
            (∀ j ∈ S, ∃ key, Demands answer i j ∧ IsMissingSite p request answer j key) ∧
            K' = {k | ∃ j ∈ S, Demands answer i j ∧ IsMissingSite p request answer j k} := by
        intro q K' hq hqK
        obtain ⟨x, hx, hdem, hlt, e', he', hα⟩ := read_entry h he hreads hq
        obtain ⟨S, hS, hsites, hSK⟩ := ih _ hlt he' (hα ▸ hqK)
        have hstep : ∀ {j}, Demands answer x.entry.val j → Demands answer i j :=
          fun hj => .step he hx hdem rfl hj
        refine ⟨S, hS, fun j hj => ?_, hSK.trans ?_⟩
        · obtain ⟨key, hj, hsite⟩ := hsites j hj
          exact ⟨key, hstep hj, hsite⟩
        · ext k
          constructor
          · rintro ⟨j, hj, hjd, hsite⟩
            exact ⟨j, hj, hstep hjd, hsite⟩
          · rintro ⟨j, hj, -, hsite⟩
            obtain ⟨_, hjd, -⟩ := hsites j hj
            exact ⟨j, hj, hjd, hsite⟩
      cases ht with
      | read hq hqK => exact hread _ _ hq hqK
      | merged hne hqs =>
        refine merge_sites (fun q hq => ?_) hne
        obtain ⟨hq, K', hK'⟩ := hqs q hq
        have hm : (analyses answer q).missing = K' := by simp [Reading.missing, hK']
        rw [hm]
        exact hread q K' hq hK'
      | source hs =>
        rcases hs with hs | ⟨key, hkey, hs⟩ | ⟨hempty, hs⟩
        · exact hs.hard.elim
        · obtain rfl : K = {key} := by simpa using hkey
          have hsite : IsMissingSite p request answer i key := ⟨e, node, he, hn, hs⟩
          refine ⟨[i], by simp, ?_, ?_⟩
          · intro j hj
            obtain rfl : j = i := by simpa using hj
            exact ⟨key, .refl, hsite⟩
          · ext k
            simp only [Set.mem_singleton_iff, List.mem_singleton, Set.mem_ofPred_eq,
              exists_eq_left]
            constructor
            · rintro rfl
              exact ⟨.refl, hsite⟩
            · rintro ⟨-, e', node', he', hn', hs'⟩
              obtain rfl : e = e' := by simpa [he] using he'
              obtain rfl : node = node' := by simpa [hn] using hn'
              obtain ⟨_, _, _, _, -, -, -, -, -, -, -, hk⟩ := hs
              obtain ⟨_, _, _, _, -, -, -, -, -, -, -, hk'⟩ := hs'
              rw [hk] at hk'
              have := congrArg Reading.openKeys hk'
              exact (Set.singleton_eq_singleton_iff.mp this).symm
        · exact absurd hs (hd e (List.mem_of_getElem? he) node hn (hempty ▸ hK))
  obtain ⟨S, hS, hsites, hSK⟩ := hmain
  refine ⟨?_, S, hS, fun j hj => ?_, hSK.trans ?_⟩
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil S hS
    obtain ⟨key, hkey⟩ := hsites j hj
    exact ⟨key, hSK ▸ ⟨j, hj, hkey⟩⟩
  · obtain ⟨key, hd, hs⟩ := hsites j hj
    exact ⟨hd, key, hs⟩
  · ext k
    constructor
    · rintro ⟨j, hj, -, hs⟩
      exact ⟨j, hj, hs⟩
    · rintro ⟨j, hj, hs⟩
      obtain ⟨_, hd, -⟩ := hsites j hj
      exact ⟨j, hj, hd, hs⟩

/-- Theorem 4 of 12, for `missing`: the keys are those of demanded missing sites. -/
theorem missing_source (h : IsAnswer p request answer) (hd : Defined p answer)
    {i : Nat} {e : Entry} (he : answer.entries.val[i]? = some e) {K : Set Place}
    (hK : (reading e.analysis).outcome = .veto (.missing K)) :
    K.Nonempty ∧ ∃ S : List Nat, S ≠ [] ∧
      (∀ j ∈ S, Demands answer i j ∧ ∃ key, IsMissingSite p request answer j key) ∧
      K = {k | ∃ j ∈ S, IsMissingSite p request answer j k} :=
  missing_source_of h (fun e he node hn _ => hd e he node hn) he hK

/-- The same, from the keys of the answer alone. -/
theorem missing_source_of_nonempty (h : IsAnswer p request answer)
    (hne : ∀ e ∈ answer.entries.val, (reading e.analysis).outcome ≠ .veto (.missing ∅))
    {i : Nat} {e : Entry} (he : answer.entries.val[i]? = some e) {K : Set Place}
    (hK : (reading e.analysis).outcome = .veto (.missing K)) :
    K.Nonempty ∧ ∃ S : List Nat, S ≠ [] ∧
      (∀ j ∈ S, Demands answer i j ∧ ∃ key, IsMissingSite p request answer j key) ∧
      K = {k | ∃ j ∈ S, IsMissingSite p request answer j k} :=
  missing_source_of h (fun e he _ _ ho => absurd ho (hne e he)) he hK

end Answers

end Lemma.Provenance
