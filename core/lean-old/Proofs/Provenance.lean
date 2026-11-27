import Proofs.Combinators
import Specification.Sources
import Specification.Answers

/-! Theorem 4 of `CORE.md` 12: every veto, and what is waited for, has a source that 3.2 names. -/

open Aeneas Aeneas.Std

namespace Lemma.Provenance

open evaluation.values evaluation.answer ir.program evaluation.request Specification Specification.Provenance Lemma.Proofs

/-! ## The sources of vetoes (3.2) -/

/-- What an outcome has: a veto, or a need that it waits for. -/
inductive Target where
  | veto (m : Message)
  | need (n : Place × Lack)

def Target.In : Target → Out → Prop
  | .veto m, o => o = .veto m
  | .need n, o => ∃ N, o = .waits N ∧ n ∈ N

theorem Target.not_value {t : Target} {v : Val} : ¬ t.In (.value v) := by
  cases t <;> simp [Target.In]

theorem Target.in_veto {t : Target} {m : Message} (h : t.In (.veto m)) : t = .veto m := by
  cases t with
  | veto m' => simp only [Target.In, Out.veto.injEq] at h; rw [h]
  | need n => simp [Target.In] at h

theorem Target.in_waits {t : Target} {N : Needs} (h : t.In (.waits N)) : ∃ n ∈ N, t = .need n := by
  cases t with
  | veto m' => simp [Target.In] at h
  | need n =>
    simp only [Target.In, Out.waits.injEq, exists_eq_left'] at h
    exact ⟨n, h, rfl⟩

theorem Target.not_empty {t : Target} : ¬ t.In (.waits ∅) := by
  intro h
  obtain ⟨n, hn, -⟩ := Target.in_waits h
  exact hn

/-! ## What the operators give -/

/-- What the outcome has is a veto with one of the messages. -/
def Says (ms : List Message) (o : Out) : Prop := ∀ t : Target, t.In o → ∃ m ∈ ms, t = .veto m

theorem Says.value {ms : List Message} {v : Val} : Says ms (.value v) :=
  fun _ h => absurd h Target.not_value

theorem Says.veto {ms : List Message} {m : Message} (h : m ∈ ms) : Says ms (.veto m) :=
  fun _ ht => ⟨m, h, Target.in_veto ht⟩

theorem Says.none {ms : List Message} : Says ms (.waits ∅) := fun _ h => absurd h Target.not_empty

theorem Says.mono {ms ms' : List Message} {o : Out} (h : Says ms o) (hs : ms ⊆ ms') :
    Says ms' o := fun t ht => by
  obtain ⟨m, hm, rfl⟩ := h t ht
  exact ⟨m, hs hm, rfl⟩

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

theorem approximated_says {kind : ℚ → Val} {x : Result math.approximate.Approximation} :
    Says [.BeyondExact, .OutsideDomain, .DivisionByZero, .NotDecided] (approximated kind x) := by
  unfold approximated
  split_ifs with h
  · cases h.choose
    · exact .value
    all_goals exact .veto (by simp)
  · exact .none

theorem dateOut_says {P : math.calendar.Date → Prop} {ms : List Message}
    (h : .DateOutOfRange ∈ ms) : Says ms (dateOut P) := by
  unfold dateOut
  split_ifs
  · exact .value
  · exact .veto h

theorem dateRangeOut_says {P : math.calendar.DateRange → Prop} {ms : List Message}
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

theorem calendarOut_says {op : Operator} {d : math.calendar.Date} {o : Out}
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

theorem applyIndex_says {op : Operator} {vs : List Val} {o : Out}
    (h : applyIndex op vs = some o) : Says (messages op) o := by
  unfold applyIndex at h
  split at h
  · obtain ⟨key, -, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold entryOut
    split_ifs
    · exact .veto (by simp [messages])
    · exact .value
  · obtain ⟨key, -, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold lookupOut
    split_ifs
    · exact .veto (by simp [messages])
    · split
      · exact .value
      · exact .veto (by simp [messages])
  · simp at h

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
      cases hp : applyPlain op vs with
      | some x =>
        rw [hp] at h
        exact applyPlain_says (hp.trans h)
      | none =>
        rw [hp] at h
        exact applyIndex_says h

theorem applyGet_says {op : Operator} {vs : List Val} :
    Says (messages op) ((Specification.apply op vs).getD (.waits ∅)) := by
  cases h : Specification.apply op vs with
  | none => exact .none
  | some o => exact apply_says h

theorem applyBases_says {op : Operator} {vs : List Val} :
    Says (messages op) (applyBases op vs) := applyGet_says

/-- What a primitive of measures has, its bases have. -/
theorem measured_in {family : Usize} {owner : Option Usize} {o : Out} {t : Target}
    (h : t.In (measured family owner o)) : t.In o := by
  unfold measured at h
  split at h
  · exact absurd h Target.not_value
  · exact absurd h Target.not_empty
  · exact h
  · exact absurd h Target.not_empty

theorem applySized_in {op : Operator} {sizing : Sizing} {owner : Option Usize} {vs : List Val}
    {t : Target} (h : t.In (applySized op sizing owner vs)) : t.In (applyBases op vs) := by
  unfold applySized at h
  split at h
  · split at h
    · exact measured_in h
    · exact absurd h Target.not_empty
  · exact measured_in h

theorem foldOut_says {op : Operator} {first : Val} {vs : List Val} :
    Says (messages op) (foldOut op first vs) := by
  unfold foldOut
  have hstep : ∀ (l : List Val) (total : Out), Says (messages op) total →
      Says (messages op) (l.foldl (fun total v =>
        match total with
        | .value a => (Specification.apply op [a, v]).getD (.waits ∅)
        | o => o) total) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons v l ih =>
      intro total h
      refine ih _ ?_
      cases total with
      | value a => exact applyGet_says
      | veto r => exact h
      | waits N => exact h
  exact hstep vs _ .value

theorem sumOut_says {total : Total} {owner : Option Usize} {vs : List Val} :
    Says [.BeyondExact] (sumOut total owner vs) := by
  intro r h
  unfold sumOut at h
  split at h
  · exact foldOut_says r h
  · exact foldOut_says r (measured_in h)
  · exact foldOut_says r (measured_in h)

theorem inUnit_says {family : Usize} {owner : Option Usize} {n scale : ℚ} :
    Says [.BeyondExact, .ScaleNotPositive] (inUnit family owner n scale) := by
  unfold inUnit
  split_ifs
  · exact .value
  · exact .veto (by simp)
  · exact .veto (by simp)

theorem magnitudeIn_says {q scale : ℚ} :
    Says [.BeyondExact, .ScaleNotPositive] (magnitudeIn q scale) := by
  unfold magnitudeIn
  split_ifs
  · exact .value
  · exact .veto (by simp)
  · exact .veto (by simp)

theorem givenEnd_says {x : Reader} {e : GivenEnd} :
    Says [.BeyondExact, .ScaleNotPositive, .NoOrdering] (givenEnd x e) := by
  cases e <;> first | exact .value | exact inUnit_says.mono (by simp)

theorem rangeOut_says {ms : List Message} {a b : Out} (ha : Says ms a) (hb : Says ms b)
    (hm : .NoOrdering ∈ ms) : Says ms (rangeOut a b) := by
  cases a with
  | veto r => exact ha
  | waits N => exact ha
  | value a =>
    cases b with
    | veto r => exact hb
    | waits N => exact hb
    | value b =>
      simp only [rangeOut, applyDates, Option.getD_some]
      split
      · exact .veto hm
      · exact .value
      · exact .value

theorem givenItem_says {x : Reader} {i : GivenItem} :
    Says [.BeyondExact, .ScaleNotPositive, .NoOrdering] (givenItem x i) := by
  cases i
  case Range a b => exact rangeOut_says givenEnd_says givenEnd_says (by simp)
  case Magnitude n u => exact inUnit_says.mono (by simp)
  all_goals exact .value

theorem listOut_says {ms : List Message} {os : List Out} (h : ∀ o ∈ os, Says ms o) :
    Says ms (listOut os) := by
  unfold listOut
  split
  · next r hr =>
    obtain ⟨o, ho, hor⟩ := List.exists_of_findSome?_eq_some hr
    cases o with
    | value v => simp at hor
    | veto m =>
      obtain rfl : Out.veto m = r := by simpa using hor
      exact h _ ho
    | waits N =>
      obtain rfl : Out.waits N = r := by simpa using hor
      exact h _ ho
  · exact .value

theorem givenOut_says {x : Reader} {g : Given} (h : ∀ rows, g ≠ .Rows rows) :
    Says [.BeyondExact, .ScaleNotPositive, .NoOrdering] (givenOut x g) := by
  cases g with
  | Item i => exact givenItem_says
  | List is =>
    refine listOut_says fun o ho => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ho
    exact givenItem_says
  | Rows rows => exact absurd rfl (h rows)
  | Invalid n => exact .none

/-! ## Where what a rule has comes from -/

/-- What a read has, or from a source that reads no veto. -/
def Traced (α : Analyses) (reads : List Place) (S : Target → Prop) (t : Target) : Prop :=
  (∃ q ∈ reads, t.In (α q)) ∨ S t ∧ ∀ q ∈ reads, ¬ (α q).IsVeto

theorem Traced.read {α : Analyses} {reads : List Place} {S : Target → Prop} {t : Target} {q : Place}
    (hq : q ∈ reads) (h : t.In (α q)) : Traced α reads S t := .inl ⟨q, hq, h⟩

/-- More reads, which are no vetoes. -/
theorem Traced.mono {α : Analyses} {reads reads' : List Place} {S : Target → Prop} {t : Target}
    (h : Traced α reads S t) (hr : reads ⊆ reads')
    (hv : ∀ q ∈ reads', q ∉ reads → ¬ (α q).IsVeto) : Traced α reads' S t := by
  rcases h with ⟨q, hq, h⟩ | ⟨h, hn⟩
  · exact .inl ⟨q, hr hq, h⟩
  · refine .inr ⟨h, fun q hq => ?_⟩
    by_cases hm : q ∈ reads
    · exact hn q hm
    · exact hv q hq hm

/-- A strict operator, of outcomes that come from those of places, or from a source. -/
theorem strict_traced {ι : Type} {α : Analyses} {g : ι → Out} {at' : ι → Place}
    {items : List ι} {f : List Val → Out} {S : Target → Prop} {t : Target}
    (hg : ∀ x ∈ items, ∀ t : Target, t.In (g x) →
      t.In (α (at' x)) ∨ S t ∧ ¬ (α (at' x)).IsVeto)
    (hn : ∀ x ∈ items, (α (at' x)).IsVeto → (g x).IsVeto)
    (hf : ∀ vs, items.map g = vs.map .value → t.In (f vs) → S t)
    (h : t.In (strict (items.map g) f)) :
    Traced α ((readUntil (fun x => (g x).IsVeto) items).map at') S t := by
  rcases strict_cases (items.map g) f with ⟨pre, m, post, hs, hpre, hm⟩ | ⟨hv, -, hw⟩ | ⟨vs, hvs, hf'⟩
  · obtain ⟨l, r, rfl, hl, hr⟩ := List.map_eq_append_iff.mp hs
    obtain ⟨x, r, rfl, hx, -⟩ := List.map_eq_cons_iff.mp hr
    have hpre : ∀ y ∈ l, ¬ (g y).IsVeto := fun y hy => hpre _ (hl ▸ List.mem_map_of_mem hy)
    rw [readUntil_split hpre ⟨m, hx⟩]
    rw [hm, ← hx] at h
    rcases hg x (by simp) t h with ha | ⟨hS, hx⟩
    · exact .read (by simp) ha
    · refine .inr ⟨hS, fun q hq => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      rcases List.mem_append.mp hy with hy' | hy'
      · exact fun hα => hpre y hy' (hn y (by simp [hy']) hα)
      · rwa [List.mem_singleton.mp hy']
  · have hv : ∀ x ∈ items, ¬ (g x).IsVeto := fun x hx => hv _ (List.mem_map_of_mem hx)
    rw [readUntil_all hv]
    rw [hw] at h
    obtain ⟨n, ⟨N, hN, hn'⟩, rfl⟩ := Target.in_waits h
    obtain ⟨x, hx, hxN⟩ := List.mem_map.mp hN
    rcases hg x hx (.need n) ⟨N, hxN, hn'⟩ with ha | ⟨hS, -⟩
    · exact .read (List.mem_map_of_mem hx) ha
    · refine .inr ⟨hS, fun q hq => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      exact fun hα => hv y hy (hn y hy hα)
  · rw [hf'] at h
    refine .inr ⟨hf vs hvs h, fun q hq => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
    intro hα
    obtain ⟨m, hm⟩ := hn y (mem_readUntil hy) hα
    have hmem : g y ∈ vs.map Out.value := hvs ▸ List.mem_map_of_mem (mem_readUntil hy)
    simp [hm] at hmem

/-- A strict operator on places. -/
theorem places_traced {α : Analyses} {ps : List Place} {f : List Val → Out} {S : Target → Prop}
    {t : Target} (hf : ∀ vs, Values α ps vs → t.In (f vs) → S t)
    (h : t.In (strict (ps.map α) f)) : Traced α (strictReads α ps) S t := by
  have := strict_traced (α := α) (g := α) (at' := id) (S := S)
    (fun x _ t ht => .inl ht) (fun _ _ h => h) hf h
  rwa [List.map_id] at this

/-- 7.5: what a junction has. -/
theorem junction_traced {α : Analyses} {β : Bool} {ps : List Place} {t : Target}
    (h : t.In (junctionOf α β ps)) : ∃ q ∈ junctionReads α β ps, t.In (α q) := by
  unfold junctionOf at h
  have hall : (∀ o ∈ ps.map α, ¬ o.Absorbs β) → junctionReads α β ps = ps := fun hn =>
    readUntil_all fun q hq => hn _ (List.mem_map_of_mem hq)
  rcases junction_cases β (ps.map α) with
    ⟨_, _, -, -, hj⟩ | ⟨hn, -, hj⟩ | ⟨hn, -, pre, m, post, hs, -, hj⟩ | ⟨-, -, hj⟩
  · exact absurd (hj ▸ h) Target.not_value
  · rw [hall hn]
    rw [hj] at h
    obtain ⟨n, ⟨N, hN, hn⟩, rfl⟩ := Target.in_waits h
    obtain ⟨q, hq, hqN⟩ := List.mem_map.mp hN
    exact ⟨q, hq, N, hqN, hn⟩
  · rw [hall hn]
    rw [hj] at h
    have hm : Out.veto m ∈ ps.map α := by rw [hs]; simp
    obtain ⟨q, hq, hqm⟩ := List.mem_map.mp hm
    exact ⟨q, hq, hqm ▸ h⟩
  · exact absurd (hj ▸ h) Target.not_value

/-- 7.6: what a choice has. -/
theorem choose_traced {α : Analyses} {d : Option Place} {S : Target → Prop} {t : Target} :
    ∀ {cs : List (Place × Place)},
    (d = none → (∀ c ∈ cs, ∃ v, α c.1 = .value v ∧ v ≠ .boolean true) → S (.veto .NoMatch)) →
    t.In (choose α cs d) → Traced α (chooseReads α cs d) S t := by
  intro cs
  induction cs with
  | nil =>
    intro hS h
    cases d with
    | none =>
      rw [Target.in_veto h]
      exact .inr ⟨hS rfl (by simp), by simp [chooseReads]⟩
    | some d => exact .read (q := d) (by simp [chooseReads]) h
  | cons c rest ih =>
    obtain ⟨c, b⟩ := c
    intro hS h
    simp only [choose] at h
    simp only [chooseReads]
    by_cases hc : (α c).NoValue
    · rw [branch_stop hc] at h
      exact .read (by simp) h
    · obtain ⟨v, hv⟩ : ∃ v, α c = .value v := by
        simpa [Out.NoValue] using hc
      rw [hv] at h ⊢
      by_cases ht : v = .boolean true
      · subst ht
        exact .read (q := b) (by simp) h
      · rw [branch_false ht] at h
        split
        · next he => exact absurd (Out.value.inj he) ht
        · refine (ih (fun hd hall => hS hd ?_) h).mono (by simp) fun q hq hn => ?_
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨v, hv, ht⟩
            · exact hall x hx
          · rcases List.mem_cons.mp hq with rfl | hq
            · simp [hv, Out.IsVeto]
            · exact absurd hq hn
        · next hne => exact absurd rfl (hne v)

/-- A read of another place. -/
theorem follows_traced {α : Analyses} {q : Place} {a : Out} {reads : List Place}
    {S : Target → Prop} {t : Target} (h : Follows α q a reads) (ha : t.In a) :
    Traced α reads S t := by
  obtain ⟨rfl, rfl⟩ := h
  exact .read (q := q) (by simp) ha

theorem force_traced {α : Analyses} {x : Thunk} {S : Target → Prop} {t : Target}
    (h : t.In (force α x).1) : Traced α (force α x).2 S t := by
  cases x with
  | ready v => exact absurd h Target.not_value
  | place q => exact .read (q := q) (by simp [force]) h

/-- What depends on a place with a value. -/
theorem headed_traced {α : Analyses} {head : Place} {rest : Out × List Place}
    {a : Out} {reads : List Place} {S : Target → Prop} {t : Target}
    (hv : ¬ (α head).IsVeto) (h : (a, reads) = headed head rest) (ha : t.In a)
    (hr : t.In rest.1 → Traced α rest.2 S t) : Traced α reads S t := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  refine (hr ha).mono (by simp) fun q hq hn => ?_
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hv
  · exact absurd hq hn

theorem scaled_traced {p : Program} {α : Analyses} {d family owner : Usize} {units : List Usize}
    {f : (Usize → ℚ) → Out} {S : Target → Prop} {t : Target}
    (hf : ∀ scale, t.In (f scale) → S t)
    (h : t.In (scaled p α d family units owner f).1) :
    Traced α (scaled p α d family units owner f).2 S t :=
  places_traced (fun _ _ h => hf _ h) h

theorem instance_noVeto {o : Out} {w : Usize} (h : instanceOf o = some w) : ¬ o.IsVeto := by
  rintro ⟨m, rfl⟩
  cases h

theorem sum_traced {α : Analyses} {frame : Usize} {total : Total} {ps : List Place}
    {S : Target → Prop} {t : Target}
    (hf : ∀ vs owner, Values α ps vs → t.In (sumOut total owner vs) → S t)
    (h : t.In (sumRule α frame total ps).1) :
    Traced α (sumRule α frame total ps).2 S t := by
  unfold sumRule at h ⊢
  simp only at h ⊢
  split at h
  · next family e =>
    split at h
    · exact .read (q := ⟨frame, e⟩) (by simp) h
    · next w hw =>
      exact headed_traced (instance_noVeto hw) rfl h fun h =>
        places_traced (fun vs hv h => hf vs _ hv h) h
  · next hne =>
    cases total with
    | Owned family e => exact absurd rfl (hne family e)
    | _ => exact places_traced (fun vs hv h => hf vs _ hv h) h

section Rules

variable {p : Program} {request : Request} {frames : List Frame} {α : Analyses} {place : Place}
  {a : Out} {reads : List Place} {t : Target}

/-- What an occurrence is the source of. -/
def Source (p : Program) (request : Request) (frames : List Frame) (α : Analyses) (place : Place)
    (term : Term) : Target → Prop
  | .veto m => Site p request frames α term place m
  | .need n => NeedSite p request frames α term place n

theorem raw_traced {frame : Frame} {parameter : Parameter} {x : Usize} {S : Target → Prop}
    (h : t.In (raw p request α frame parameter place x).outcome) :
    Traced α (raw p request α frame parameter place x).reads S t := by
  unfold raw at h ⊢
  simp only at h ⊢
  split at h
  · next b _ => exact .read (q := b) (by simp) h
  · split at h
    · exact .read (q := ⟨place.frame, parameter.given⟩) (by simp) h
    · split at h
      · next t _ => exact .read (q := ⟨place.frame, t⟩) (by simp) h
      · exact .read (q := ⟨place.frame, parameter.given⟩) (by simp) h

theorem raw_reads {frame : Frame} {parameter : Parameter} {x : Usize} {q : Place}
    (h : q ∈ (raw p request α frame parameter place x).reads) :
    α q = (raw p request α frame parameter place x).outcome := by
  unfold raw at h ⊢
  simp only at h ⊢
  repeat' split at h
  all_goals simp_all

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
    (h : ParameterRule p request frames α place x a reads) (ha : t.In a) :
    Traced α reads (Source p request frames α place (.Parameter x)) t := by
  obtain ⟨frame, definition, parameter, hf, hd, hp, h⟩ := h
  rcases h with ⟨-, rfl, rfl⟩ | ⟨v, k, hv, -, hk, rfl, rfl⟩
  · exact raw_traced ha
  · refine (strict_traced (α := α) (at' := fun c : Predicate => ⟨k, c.condition⟩)
      (S := Source p request frames α place (.Parameter x)) ?_ ?_ ?_ ha).mono
      (List.subset_append_right _ _) ?_
    · intro c hc t ht
      unfold Specification.check at ht
      split_ifs at ht with hfalse
      · refine .inr ⟨?_, by simp [hfalse, Out.IsVeto]⟩
        have hre : Refuted p request frames α frame place x c.message :=
          ⟨definition, parameter, c, k, v, hd, hp, hv, hc, rfl, hk, hfalse⟩
        unfold refusal at ht
        split_ifs at ht with hprov
        · obtain ⟨n, hn, rfl⟩ := Target.in_waits ht
          rw [Set.mem_singleton_iff.mp hn]
          exact .refused hf hre (raw_provided.mp hprov)
        · rw [Target.in_veto ht]
          exact .refuted hf hre fun hb => hprov (raw_provided.mpr hb)
      · exact .inl ht
    · rintro c - ⟨m, hm⟩
      exact ⟨m, by simp [Specification.check, hm]⟩
    · exact fun _ _ h => absurd h Target.not_value
    · intro q hq hn
      rcases List.mem_append.mp hq with hq | hq
      · rw [raw_reads hq, hv]
        simp [Out.IsVeto]
      · exact absurd hq hn

/-- The place of a request value. Where the request gives it a value or nothing, nothing binds the
parameter and it has no default. -/
theorem given_traced {x : Usize}
    (hu : ∀ frame definition parameter, frames[place.frame.val]? = some frame →
      definitionAt p frames place.frame = some definition →
      definition.parameters.val[x.val]? = some parameter →
      argumentPlace p frame place.frame x = none ∧
        (provided request frame x = none → parameter.default = none))
    (h : GivenRule p request frames α place x a reads) (ha : t.In a) :
    Traced α reads (Source p request frames α place (.Given x)) t := by
  obtain ⟨frame, definition, parameter, hf, hd, hp, h⟩ := h
  obtain ⟨harg, hdef⟩ := hu frame definition parameter hf hd hp
  have hun : Unbound p frames place x frame parameter := ⟨hf, harg, definition, hd, hp⟩
  split at h
  · obtain ⟨-, d, is, -, -, rfl⟩ := h
    exact absurd ha Target.not_value
  · next n hg =>
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨n, hn, rfl⟩ := Target.in_waits ha
    rw [Set.mem_singleton_iff.mp hn]
    exact .inr ⟨.shape hun hg, by simp⟩
  · next g hne _ hg =>
    have hsite : ∀ reader, t.In (givenOut reader g) →
        Source p request frames α place (.Given x) t := by
      intro reader ho
      obtain ⟨m, hm, rfl⟩ := givenOut_says hne t ho
      exact .given hf hg ho hm
    split at h
    · unfold GivenMeasure at h
      split at h
      · obtain ⟨rfl, rfl⟩ := h
        exact .inr ⟨hsite _ ha, by simp⟩
      · next e =>
        simp only at h
        split at h
        · exact follows_traced h ha
        · next w hw =>
          obtain ⟨d, -, h⟩ := h
          exact headed_traced (instance_noVeto hw) h ha (scaled_traced fun scale h => hsite _ h)
    · obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨hsite _ ha, by simp⟩
  · next hnone =>
    obtain ⟨rfl, h⟩ := h
    split_ifs at h with hl
    · subst h
      obtain ⟨n, hn, rfl⟩ := Target.in_waits ha
      rw [Set.mem_singleton_iff.mp hn]
      exact .inr ⟨.missing hun hnone (hdef hnone) hl, by simp⟩
    · subst h
      exact absurd ha Target.not_value

theorem each_traced {each : Each}
    (h : EachRule frames α place each a reads) (ha : t.In a) :
    Traced α reads (Source p request frames α place (.Each each)) t := by
  unfold EachRule at h
  simp only at h
  split at h
  · next es hes =>
    obtain ⟨ks, hks, rfl, rfl⟩ := h
    have hover : Over frames α place each es ks := ⟨hes, hks⟩
    have hhead : ¬ (α ⟨place.frame, each.list⟩).IsVeto := by simp [hes, Out.IsVeto]
    refine headed_traced hhead rfl ha fun ha => ?_
    cases hop : each.operator with
    | Map =>
      rw [hop] at ha
      exact absurd ha Target.not_value
    | Filter =>
      rw [hop] at ha
      exact places_traced (fun vs _ h => absurd h Target.not_value) ha
    | «Sort» descending =>
      rw [hop] at ha
      refine places_traced (fun vs hv h => ?_) ha
      unfold sortOut at h
      split_ifs at h with hn
      · obtain ⟨x, hx, y, hy, hxy⟩ := hn
        rw [Target.in_veto h]
        exact .sorted hover hop hv hx hy hxy
      · exact absurd h Target.not_value
    | Find y =>
      rw [hop] at ha
      refine choose_traced (fun _ hall => .unmatched hover hop ?_) ha
      intro k hk
      exact hall (⟨k, each.body⟩, ⟨k, y⟩) (List.mem_map.mpr ⟨k, hk, rfl⟩)
    | Junction β =>
      rw [hop] at ha
      exact .inl (junction_traced ha)
    | Sum total =>
      rw [hop] at ha
      refine sum_traced (fun vs owner hv h => ?_) ha
      obtain ⟨m, hm, rfl⟩ := sumOut_says t h
      obtain rfl := List.mem_singleton.mp hm
      exact .sum hover hop hv h
    | Product kind =>
      rw [hop] at ha
      simp only [eachOf] at ha ⊢
      refine places_traced (fun vs hv h => ?_) ha
      split_ifs at h with hnil
      · rw [Target.in_veto h]
        have hks' : ks = [] := by simpa [Values, hnil] using hv
        have hes' : es = [] := by
          have := hks.1
          rw [hks', List.length_nil] at this
          exact List.eq_nil_of_length_eq_zero this.symm
        subst hes'
        exact .emptyProduct hes hop
      · obtain ⟨m, hm, rfl⟩ := foldOut_says t h
        obtain rfl : m = .BeyondExact := by simpa [messages] using hm
        exact .product hover hop hv h
    | Unique =>
      rw [hop] at ha
      refine places_traced (fun vs hv h => ?_) ha
      unfold uniqueOut at h
      simp only at h
      split_ifs at h with hn
      · obtain ⟨x, hx, y, hy, hxy⟩ := hn
        rw [Target.in_veto h]
        exact .unordered hover (.inl hop) hv hx hy hxy
      · exact absurd h Target.not_value
    | Index =>
      rw [hop] at ha
      refine places_traced (fun vs hv h => ?_) ha
      unfold indexOut at h
      simp only at h
      split_ifs at h with hn hd
      · obtain ⟨x, hx, y, hy, hxy⟩ := hn
        rw [Target.in_veto h]
        exact .unordered hover (.inr hop) hv hx hy hxy
      · exact absurd h Target.not_value
      · rw [Target.in_veto h]
        exact .duplicate hover hop hv hd
  · exact follows_traced h ha

theorem end_traced {last : Bool} {list : Usize}
    (h : EndRule α ⟨place.frame, list⟩ last a reads) (ha : t.In a) :
    Traced α reads (Source p request frames α place (.End last list)) t := by
  unfold EndRule at h
  split at h
  · next es hes =>
    have hhead : ¬ (α ⟨place.frame, list⟩).IsVeto := by simp [hes, Out.IsVeto]
    simp only at h
    split at h
    · obtain ⟨rfl, rfl⟩ := h
      exact headed_traced hhead rfl ha force_traced
    · next hn =>
      have hnil : es = [] := by
        split_ifs at hn <;> simpa using hn
      subst hnil
      obtain ⟨rfl, rfl⟩ := h
      rw [Target.in_veto ha]
      exact .inr ⟨.emptyEnd hes, by simp [hes, Out.IsVeto]⟩
  · exact follows_traced h ha

theorem project_traced {operand : Place} {label : Usize} {S : Target → Prop}
    (h : ProjectRule p frames α operand label a reads) (ha : t.In a) :
    Traced α reads S t := by
  unfold ProjectRule at h
  split at h
  · exact follows_traced h ha
  · obtain ⟨definition, f, -, -, rfl, rfl⟩ := h
    exact .read (by simp) ha

theorem quantity_traced {q : Quantity}
    (h : QuantityRule p frames α place q a reads) (ha : t.In a) :
    Traced α reads (Source p request frames α place (.Quantity q)) t := by
  have hsite : ∀ owner scale, t.In (inUnit q.family owner (rational q.number) scale) →
      Source p request frames α place (.Quantity q) t := by
    intro owner scale ho
    obtain ⟨m, hm, rfl⟩ := inUnit_says t ho
    exact .quantity ho hm
  unfold QuantityRule at h
  split at h
  · obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨hsite _ _ ha, by simp⟩
  · simp only at h
    split at h
    · exact follows_traced h ha
    · next hw =>
      obtain ⟨d, -, h⟩ := h
      exact headed_traced (instance_noVeto hw) h ha (scaled_traced fun scale h => hsite _ _ h)

theorem magnitude_traced {m : Magnitude}
    (h : MagnitudeRule p frames α place m a reads) (ha : t.In a) :
    Traced α reads (Source p request frames α place (.Magnitude m)) t := by
  have hsite : ∀ q family owner scale,
      α ⟨place.frame, m.measure⟩ = .value (.measure q family owner) →
      t.In (magnitudeIn q scale) → Source p request frames α place (.Magnitude m) t := by
    intro q family owner scale hv ho
    obtain ⟨n, hn, rfl⟩ := magnitudeIn_says t ho
    exact .magnitude hv ho hn
  unfold MagnitudeRule at h
  simp only at h
  split at h
  · next hv =>
    obtain ⟨d, -, h⟩ := h
    exact headed_traced (by simp [hv, Out.IsVeto]) h ha
      (scaled_traced fun scale h => hsite _ _ _ _ hv h)
  · next hv =>
    exact headed_traced (by simp [hv, Out.IsVeto]) h ha
      fun h => .inr ⟨hsite _ _ _ _ hv h, by simp⟩
  · exact follows_traced h ha

theorem sized_traced {op : Operator} {es : alloc.vec.Vec Usize} {sizing : Sizing}
    (h : SizedRule α place op es.val sizing a reads) (ha : t.In a) :
    Traced α reads (Source p request frames α place (.Sized op es sizing)) t := by
  have hsite : ∀ owner vs, Values α (es.val.map (⟨place.frame, ·⟩)) vs →
      t.In (applySized op sizing owner vs) →
      Source p request frames α place (.Sized op es sizing) t := by
    intro owner vs hv ho
    have hb := applySized_in ho
    obtain ⟨m, hm, rfl⟩ := applyBases_says t hb
    exact .sized hv hb hm
  unfold SizedRule at h
  simp only at h
  split at h
  · split at h
    · exact follows_traced h ha
    · next hw =>
      exact headed_traced (instance_noVeto hw) h ha
        (places_traced fun vs hv h => hsite _ vs hv h)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact places_traced (fun vs hv h => hsite _ vs hv h) ha

/-- What every term has comes from what it reads, or the term is its source. Of the place of a request
value this needs that nothing binds its parameter. -/
theorem rule_traced {term : Term}
    (hu : ∀ x, term = .Given x → ∀ frame definition parameter,
      frames[place.frame.val]? = some frame →
      definitionAt p frames place.frame = some definition →
      definition.parameters.val[x.val]? = some parameter →
      argumentPlace p frame place.frame x = none ∧
        (provided request frame x = none → parameter.default = none))
    (h : Rule p request frames α place a reads term) (ha : t.In a) :
    Traced α reads (Source p request frames α place term) t := by
  cases term with
  | Parameter x => exact parameter_traced h ha
  | Given x => exact given_traced (hu x rfl) h ha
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
    obtain ⟨m, hm, rfl⟩ := applyBases_says t h
    exact .primitive hv h hm
  | Junction β es =>
    obtain ⟨rfl, rfl⟩ := h
    exact .inl (junction_traced ha)
  | Choose d bs =>
    obtain ⟨rfl, rfl⟩ := h
    exact choose_traced (by simp) ha
  | Veto m =>
    obtain ⟨rfl, rfl⟩ := h
    rw [Target.in_veto ha]
    exact .inr ⟨.stated, by simp⟩
  | Each each => exact each_traced h ha
  | End last list => exact end_traced h ha
  | Quantity q => exact quantity_traced h ha
  | Magnitude m => exact magnitude_traced h ha
  | Sized op es sizing => exact sized_traced h ha
  | Apply application =>
    obtain ⟨_, _, -, rfl, -⟩ := h
    exact absurd ha Target.not_value
  | Own =>
    obtain ⟨_, -, rfl, -⟩ := h
    exact absurd ha Target.not_value
  | Probe e =>
    obtain ⟨rfl, rfl⟩ := h
    refine .read (q := ⟨place.frame, e⟩) (by simp) ?_
    cases hα : α ⟨place.frame, e⟩ with
    | waits N => rwa [hα] at ha
    | _ =>
      rw [hα] at ha
      exact absurd ha Target.not_value
  | _ =>
    obtain ⟨rfl, -⟩ := h
    exact absurd ha Target.not_value

end Rules

/-! ## Answers -/

section Answers

variable {p : Program} {request : Request} {answer : Answer}

theorem analysisAt_entry {entries : List Entry} (hn : (entries.map (·.place)).Nodup) {e : Entry}
    (he : e ∈ entries) : analysisAt entries e.place = out e.outcome := by
  unfold analysisAt
  split
  · next e' hf =>
    have hp : e'.place = e.place := by simpa using List.find?_some hf
    rw [List.inj_on_of_nodup_map hn (List.mem_of_find?_eq_some hf) he hp]
  · next hf => simpa using List.find?_eq_none.mp hf e he

/-- A place that is read is an earlier entry. -/
theorem read_entry (h : IsAnswer p request answer) {i : Nat} {e : Entry}
    (he : answer.entries.val[i]? = some e) {reads : List Place}
    (hr : readPlaces answer.entries.val e.reads.val = reads.map some)
    {q : Place} (hq : q ∈ reads) :
    ∃ r ∈ e.reads.val, r.val < i ∧ ∃ e', answer.entries.val[r.val]? = some e' ∧ e'.place = q ∧
      analyses answer q = out e'.outcome := by
  have hmem : some q ∈ readPlaces answer.entries.val e.reads.val := by
    rw [hr]
    exact List.mem_map.mpr ⟨_, hq, rfl⟩
  obtain ⟨r, hrm, hp⟩ := List.mem_map.mp hmem
  obtain ⟨e', he', hq'⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp he
  refine ⟨r, hrm, h.before i hi r hrm, e', he', hq', ?_⟩
  subst hq'
  exact analysisAt_entry h.once (List.mem_of_getElem? he')

/-- The places of request values are read of parameters that nothing binds. -/
def GivenUnbound (p : Program) (request : Request) (answer : Answer) : Prop :=
  ∀ e ∈ answer.entries.val, ∀ node x, p.terms.val[e.place.term.val]? = some node →
    node.term = .Given x → ∀ frame definition parameter,
    answer.frames.val[e.place.frame.val]? = some frame →
    definitionAt p answer.frames.val e.place.frame = some definition →
    definition.parameters.val[x.val]? = some parameter →
    argumentPlace p frame e.place.frame x = none ∧
      (provided request frame x = none → parameter.default = none)

/-- What an entry has comes from what it reads, or the entry is its source. -/
theorem entry_traced (h : IsAnswer p request answer) (hu : GivenUnbound p request answer)
    {i : Nat} {e : Entry} (he : answer.entries.val[i]? = some e) {t : Target}
    (ht : t.In (out e.outcome)) :
    ∃ node reads, p.terms.val[e.place.term.val]? = some node ∧
      readPlaces answer.entries.val e.reads.val = reads.map some ∧
      Traced (analyses answer) reads
        (Source p request answer.frames.val (analyses answer) e.place node.term) t := by
  obtain ⟨node, _, hn, -, -, reads, hreads, hrule⟩ := h.ruled e (List.mem_of_getElem? he)
  exact ⟨node, reads, hn, hreads, rule_traced
    (fun x hx => hu e (List.mem_of_getElem? he) node x hn hx) hrule ht⟩

/-- Theorem 4 of 12, for vetoes: a veto is that of an entry that is read for it, that is a site of its
message, and that reads no veto. -/
theorem veto_source (h : IsAnswer p request answer) (hu : GivenUnbound p request answer) {i : Nat}
    {e : Entry} (he : answer.entries.val[i]? = some e) {m : Message}
    (hm : out e.outcome = .veto m) :
    ∃ j e' node, ReadFrom answer i j ∧ answer.entries.val[j]? = some e' ∧
      out e'.outcome = .veto m ∧
      (∀ x ∈ e'.reads.val, ∀ e'', answer.entries.val[x.val]? = some e'' →
        ¬ (out e''.outcome).IsVeto) ∧
      p.terms.val[e'.place.term.val]? = some node ∧
      Site p request answer.frames.val (analyses answer) node.term e'.place m := by
  induction i using Nat.strong_induction_on generalizing e with
  | _ i ih =>
    obtain ⟨node, reads, hn, hreads, ht⟩ := entry_traced h hu he (t := .veto m) hm
    rcases ht with ⟨q, hq, hqm⟩ | ⟨hs, hv⟩
    · obtain ⟨x, hx, hlt, e', he', -, hα⟩ := read_entry h he hreads hq
      obtain ⟨j, e'', node, hj, hrest⟩ := ih _ hlt he' (hα ▸ hqm)
      exact ⟨j, e'', node, .read he hx rfl hj, hrest⟩
    · refine ⟨i, e, node, .self, he, hm, fun x hx e' he' => ?_, hn, hs⟩
      have hmem : some e'.place ∈ reads.map some := by
        rw [← hreads]
        exact List.mem_map.mpr ⟨x, hx, by rw [he']; rfl⟩
      rw [← analysisAt_entry h.once (List.mem_of_getElem? he')]
      exact hv _ (by simpa using hmem)

/-- Theorem 4 of 12, for what is waited for: every need has a site among what is read for it. -/
theorem need_source (h : IsAnswer p request answer) (hu : GivenUnbound p request answer) {i : Nat}
    {e : Entry} (he : answer.entries.val[i]? = some e) {N : Needs}
    (hN : out e.outcome = .waits N) {n : Place × Lack} (hn : n ∈ N) :
    ∃ j e' node, ReadFrom answer i j ∧ answer.entries.val[j]? = some e' ∧
      p.terms.val[e'.place.term.val]? = some node ∧
      NeedSite p request answer.frames.val (analyses answer) node.term e'.place n := by
  induction i using Nat.strong_induction_on generalizing e N with
  | _ i ih =>
    obtain ⟨node, reads, hn', hreads, ht⟩ := entry_traced h hu he (t := .need n) ⟨N, hN, hn⟩
    rcases ht with ⟨q, hq, N', hqN, hn⟩ | ⟨hs, -⟩
    · obtain ⟨x, hx, hlt, e', he', -, hα⟩ := read_entry h he hreads hq
      obtain ⟨j, e'', node, hj, hrest⟩ := ih _ hlt he' (hα ▸ hqN) hn
      exact ⟨j, e'', node, .read he hx rfl hj, hrest⟩
    · exact ⟨i, e, node, .self, he, hn', hs⟩

end Answers

end Lemma.Provenance
