import Specification.Trees
import Proofs.WrittenTypes

/-! The rules of typing (`CORE.md` 6.3) one at a time, for part 2 of `TreesValid`.

`Meaning.HasType` is a derivation. Here a rule is by itself: with what it asks of the parts of a term,
of the body of a list operator, and of literal arguments. So an induction over a derivation has one
case, and what is said of the rules is said by cases, without an induction. -/

namespace Lemma.Proofs.Valid

open Meaning

/-- What a rule asks: that a term has a type in a scope. -/
structure Hyp where
  scope : Scope
  term : Term
  ty : Ty

/-- What a rule asks of a literal argument: the parameter that it binds, and its level. -/
structure LiteralUse where
  parameter : Nat
  level : Level
  hyp : Hyp

/-- `orig` (6.3), with what it asks of the owner. -/
inductive Owner : Scope → Option Term → Origin → List Hyp → Prop
  | nobody {Γ} : Owner Γ none .none []
  | path {Γ ω π ds} : ω.path = some π →
      Owner Γ (some ω) (.one π ds) [⟨Γ, ω, .item (.inst ds)⟩]

/-- What a rule asks of terms that each have a type that is not of lists. -/
def items (Γ : Scope) (es : List Term) (Es : List Base) : List Hyp :=
  List.zipWith (fun e E => ⟨Γ, e, .item E⟩) es Es

open Classical in
/-- What a rule asks of an argument. A veto term is an argument of any type (6.3): it is typed as a
boolean. -/
noncomputable def argumentTy (S : Signature) (f : Nat) (a : Nat × Bool × Term) : Ty :=
  if Meaning.IsVeto a.2.2 then .item .boolean else S.parameter f a.1

/-- What a rule asks of the arguments and the providers of an application that are its parts. -/
noncomputable def applyParts (S : Signature) (Γ : Scope) (f : Nat) (ls ms : Nat → Level)
    (arguments : List (Nat × Bool × Term)) (providers : List (Nat × Term)) : List Hyp :=
  ((arguments.filter fun a => !a.2.1).map fun a => ⟨Γ.at (ls a.1), a.2.2, argumentTy S f a⟩) ++
    providers.map fun b => ⟨Γ.at (ms b.1), b.2, S.implicit b.1⟩

/-- What a rule asks of the literal arguments of an application. -/
def applyLiterals (S : Signature) (Γ : Scope) (f : Nat) (ls : Nat → Level)
    (arguments : List (Nat × Bool × Term)) : List LiteralUse :=
  (arguments.filter fun a => a.2.1).map fun a =>
    ⟨a.1, ls a.1, ⟨Γ.literal f (ls a.1), a.2.2, S.parameter f a.1⟩⟩

/-- A rule of `Meaning.RuleType`, with what it asks of the parts of the term, in the order of
`Specification.Composes`, of the body of a list operator, and of literal arguments. -/
inductive Rule (P : Program) (S : Signature) :
    Scope → Term → List Hyp → Option Hyp → List LiteralUse → Ty → Prop
  | boolean {Γ b} : Rule P S Γ (.boolean b) [] none [] (.item .boolean)
  | number {Γ q} : Fits q → Rule P S Γ (.number q) [] none [] (.item .number)
  | ratio {Γ q} : Fits q → Rule P S Γ (.ratio q) [] none [] (.item (.scalar .ratio))
  | text {Γ s} : IsText s → Rule P S Γ (.text s) [] none [] (.item (.scalar .text))
  | date {Γ d written} : (d.placed written 0).Valid →
      Rule P S Γ (.date d written) [] none [] (.item .date)
  | time {Γ t written} : (t.placed written 0).Valid →
      Rule P S Γ (.time t written) [] none [] (.item (.scalar .time))
  | instant {Γ} : Γ.definition = none → Rule P S Γ .instant [] none [] (.item .date)
  | quantity {Γ n F u U ω o hs} : Fits n → u ∈ U → Owner Γ ω o hs →
      (ω = none → IsLiteralUnit P F u) → Γ.UnitBelow P F u →
      Rule P S Γ (.quantity n F u ω) hs none [] (.item (.measure ⟨F, U, o⟩))
  | self {Γ f} : Γ.definition = some f → Rule P S Γ .self [] none [] (.item (.inst {f}))
  | parameter {Γ f D x} : Γ.definition = some f → P.definitions[f]? = some D →
      x < D.parameters.length → Γ.Below (·.parameter f x) →
      Rule P S Γ (.parameter x) [] none [] (S.parameter f x)
  | result {Γ f D r} : Γ.definition = some f → P.definitions[f]? = some D →
      r < D.results.length → Γ.Below (·.result f r) →
      Rule P S Γ (.result r) [] none [] (S.result f r)
  | binder {Γ k T} : Γ.binders[k]? = some T → Γ.VariableBelow k →
      Rule P S Γ (.binder k) [] none [] T
  | implicit {Γ g} : g < P.implicits.length → Γ.ImplicitBelow g →
      Rule P S Γ (.implicit g) [] none [] (S.implicit g)
  | project {Γ e label ds T} : (∀ d ∈ ds, FieldFits P S d label e T) →
      (∀ d ∈ ds, Γ.FieldBelow P d label (Γ.Passes P e)) →
      Rule P S Γ (.project e label) [⟨Γ, e, .item (.inst ds)⟩] none [] T
  | projectRow {Γ e label d T} : FieldFits P S d label e T → Γ.FieldBelow P d label True →
      Rule P S Γ (.project e label) [⟨Γ, e, .item (.row d)⟩] none [] T
  | apply {Γ f n arguments providers D} (ls ms : Nat → Level) : P.definitions[f]? = some D →
      Γ.body = false →
      (∀ d, Γ.definition = some d → f < d) →
      (arguments.map (·.1)).Nodup → (providers.map (·.1)).Nodup →
      (∀ x literal t, (x, literal, t) ∈ arguments →
        x < D.parameters.length ∧ Rowless (S.parameter f x)) →
      (∀ x t, (x, false, t) ∈ arguments → ¬ Meaning.IsVeto t → Pathless (S.parameter f x)) →
      (∀ x t, (x, true, t) ∈ arguments → IsLiteralArgument t) →
      (∀ x literal t, (x, literal, t) ∈ arguments → Γ.ArgumentBelow f x literal (ls x)) →
      (∀ g t, (g, t) ∈ providers → g < P.implicits.length ∧ ¬ S.fixed g) →
      (∀ g t, (g, t) ∈ providers → Γ.ProviderBelow g (ms g)) →
      Rule P S Γ (.apply f n arguments providers) (applyParts S Γ f ls ms arguments providers) none
        (applyLiterals S Γ f ls arguments) (.item (.inst {f}))
  | plain {Γ op es Es E} : ¬ Shifting op → es.length = Es.length → Table op Es E →
      Rule P S Γ (.primitive op es) (items Γ es Es) none [] (.item E)
  | keepSum {Γ op a b j F U o o₁ o₂} : op ∈ [Operator.add, .subtract] →
      (j = 0 ∧ o = o₁ ∨ j = 1 ∧ o = o₂) → o ≠ .several → (o₁ = o ∨ o₁ = .none) →
      (o₂ = o ∨ o₂ = .none) →
      Rule P S Γ (.keep op [a, b] j)
        [⟨Γ, a, .item (.measure ⟨F, U, o₁⟩)⟩, ⟨Γ, b, .item (.measure ⟨F, U, o₂⟩)⟩] none []
        (.item (.measure ⟨F, U, o⟩))
  | looseSum {Γ op a b F U o₁ o₂} : op ∈ [Operator.add, .subtract] →
      Rule P S Γ (.fresh op [a, b] F none)
        [⟨Γ, a, .item (.measure ⟨F, U, o₁⟩)⟩, ⟨Γ, b, .item (.measure ⟨F, U, o₂⟩)⟩] none []
        (.item (.measure ⟨F, U, .several⟩))
  | comparison {Γ op a b F U o₁ o₂} : Comparison op →
      Rule P S Γ (.primitive op [a, b])
        [⟨Γ, a, .item (.measure ⟨F, U, o₁⟩)⟩, ⟨Γ, b, .item (.measure ⟨F, U, o₂⟩)⟩] none []
        (.item .boolean)
  | keepLeft {Γ op a b F U o k} : op ∈ [Operator.multiply, .divide] → k.Numeric → o ≠ .several →
      Rule P S Γ (.keep op [a, b] 0)
        [⟨Γ, a, .item (.measure ⟨F, U, o⟩)⟩, ⟨Γ, b, .item (.scalar k)⟩] none []
        (.item (.measure ⟨F, U, o⟩))
  | keepRight {Γ a b F U o k} : k.Numeric → o ≠ .several →
      Rule P S Γ (.keep .multiply [a, b] 1)
        [⟨Γ, a, .item (.scalar k)⟩, ⟨Γ, b, .item (.measure ⟨F, U, o⟩)⟩] none []
        (.item (.measure ⟨F, U, o⟩))
  | looseLeft {Γ op a b F U o k} : op ∈ [Operator.multiply, .divide] → k.Numeric →
      Rule P S Γ (.fresh op [a, b] F none)
        [⟨Γ, a, .item (.measure ⟨F, U, o⟩)⟩, ⟨Γ, b, .item (.scalar k)⟩] none []
        (.item (.measure ⟨F, U, .several⟩))
  | looseRight {Γ a b F U o k} : k.Numeric →
      Rule P S Γ (.fresh .multiply [a, b] F none)
        [⟨Γ, a, .item (.scalar k)⟩, ⟨Γ, b, .item (.measure ⟨F, U, o⟩)⟩] none []
        (.item (.measure ⟨F, U, .several⟩))
  | keepAbsolute {Γ a F U o} : o ≠ .several →
      Rule P S Γ (.keep .absolute [a] 0) [⟨Γ, a, .item (.measure ⟨F, U, o⟩)⟩] none []
        (.item (.measure ⟨F, U, o⟩))
  | looseAbsolute {Γ a F U o} :
      Rule P S Γ (.fresh .absolute [a] F none) [⟨Γ, a, .item (.measure ⟨F, U, o⟩)⟩] none []
        (.item (.measure ⟨F, U, .several⟩))
  | keepRound {Γ op a F U o} : op ∈ [Operator.round, .floor, .ceiling] → o ≠ .several →
      Rule P S Γ (.keep op [a] 0) [⟨Γ, a, .item (.measure ⟨F, U, o⟩)⟩] none []
        (.item (.measure ⟨F, U, o⟩))
  | keepStep {Γ op a b F U o o₂} : op ∈ [Operator.round, .floor, .ceiling] → o ≠ .several →
      (o₂ = o ∨ o₂ = .none) →
      Rule P S Γ (.keep op [a, b] 0)
        [⟨Γ, a, .item (.measure ⟨F, U, o⟩)⟩, ⟨Γ, b, .item (.measure ⟨F, U, o₂⟩)⟩] none []
        (.item (.measure ⟨F, U, o⟩))
  | looseRound {Γ op a F U o} : op ∈ [Operator.round, .floor, .ceiling] →
      Rule P S Γ (.fresh op [a] F none) [⟨Γ, a, .item (.measure ⟨F, U, o⟩)⟩] none []
        (.item (.measure ⟨F, U, .several⟩))
  | looseStep {Γ op a b F U o o₂} : op ∈ [Operator.round, .floor, .ceiling] →
      Rule P S Γ (.fresh op [a, b] F none)
        [⟨Γ, a, .item (.measure ⟨F, U, o⟩)⟩, ⟨Γ, b, .item (.measure ⟨F, U, o₂⟩)⟩] none []
        (.item (.measure ⟨F, U, .several⟩))
  | scaling {Γ op es Es} : Scaling op → es.length = Es.length → (∃ m, Base.measure m ∈ Es) →
      Table op (Es.map Base.plain) .number →
      Rule P S Γ (.primitive op es) (items Γ es Es) none [] (.item .number)
  | fresh {Γ op es Es G U ω o hs} : Scaling op → es.length = Es.length →
      Table op (Es.map Base.plain) .number → Owner Γ ω o hs →
      Rule P S Γ (.fresh op es G ω) (hs ++ items Γ es Es) none [] (.item (.measure ⟨G, U, o⟩))
  | shiftDuration {Γ a b F U o} : S.kind F = .duration →
      Rule P S Γ (.primitive .shiftDuration [a, b])
        [⟨Γ, a, .item .date⟩, ⟨Γ, b, .item (.measure ⟨F, U, o⟩)⟩] none [] (.item .date)
  | shiftCalendar {Γ a b F U o} : S.kind F = .calendar →
      Rule P S Γ (.primitive .shiftCalendar [a, b])
        [⟨Γ, a, .item .date⟩, ⟨Γ, b, .item (.measure ⟨F, U, o⟩)⟩] none [] (.item .date)
  | spanDuration {Γ a G U ω o hs} : S.kind G = .duration → Owner Γ ω o hs →
      Rule P S Γ (.fresh .spanDuration [a] G ω)
        (hs ++ [⟨Γ, a, .item (.range (.scalar .date))⟩]) none [] (.item (.measure ⟨G, U, o⟩))
  | spanCalendar {Γ a G U ω o hs} : S.kind G = .calendar → Owner Γ ω o hs →
      Rule P S Γ (.fresh .spanCalendar [a] G ω)
        (hs ++ [⟨Γ, a, .item (.range (.scalar .date))⟩]) none [] (.item (.measure ⟨G, U, o⟩))
  | magnitude {Γ e F u U o} : u ∈ U → (IsLiteralUnit P F u ∨ ∃ π ds, o = .one π ds) →
      Γ.UnitBelow P F u →
      Rule P S Γ (.magnitude e F u) [⟨Γ, e, .item (.measure ⟨F, U, o⟩)⟩] none [] (.item .number)
  | range {Γ a b R} :
      Rule P S Γ (.primitive .range [a, b])
        [⟨Γ, a, .item (EndType.base R)⟩, ⟨Γ, b, .item (EndType.base R)⟩] none [] (.item (.range R))
  | lower {Γ e R} : Rule P S Γ (.primitive .lower [e]) [⟨Γ, e, .item (.range R)⟩] none []
      (.item (EndType.base R))
  | upper {Γ e R} : Rule P S Γ (.primitive .upper [e]) [⟨Γ, e, .item (.range R)⟩] none []
      (.item (EndType.base R))
  | member {Γ a b k} : Rule P S Γ (.primitive .member [a, b])
      [⟨Γ, a, .item (.scalar k)⟩, ⟨Γ, b, .item (.range (.scalar k))⟩] none [] (.item .boolean)
  | memberMeasure {Γ a b F U o₁ o₂} : Rule P S Γ (.primitive .member [a, b])
      [⟨Γ, a, .item (.measure ⟨F, U, o₁⟩)⟩, ⟨Γ, b, .item (.range (.measure ⟨F, U, o₂⟩))⟩] none []
      (.item .boolean)
  | junction {Γ β es} :
      Rule P S Γ (.junction β es) (es.map fun e => ⟨Γ, e, .item .boolean⟩) none [] (.item .boolean)
  | choose {Γ d bs T} : Rule P S Γ (.choose d bs)
      (⟨Γ, d, T⟩ :: bs.flatMap fun b => [⟨Γ, b.1, .item .boolean⟩, ⟨Γ, b.2, T⟩]) none [] T
  | veto {Γ kind message T} : Rule P S Γ (.veto kind message) [] none [] T
  | isVeto {Γ e T} : Rule P S Γ (.isVeto e) [⟨Γ, e, T⟩] none [] (.item .boolean)
  | list {Γ es E} : Rule P S Γ (.list es) (es.map fun e => ⟨Γ, e, .item E⟩) none []
      (.list E es.length)
  | append {Γ a b E n₁ n₂} : Rule P S Γ (.primitive .append [a, b])
      [⟨Γ, a, .list E n₁⟩, ⟨Γ, b, .list E n₂⟩] none [] (.list E (n₁ + n₂))
  | top {Γ a b E n} : Rule P S Γ (.primitive .top [a, b])
      [⟨Γ, a, .list E n⟩, ⟨Γ, b, .item .number⟩] none [] (.list E n)
  | «end» {Γ last e E n} : Rule P S Γ (.end last e) [⟨Γ, e, .list E n⟩] none [] (.item E)
  | map {Γ e b E E' n} : Γ.definition ≠ none →
      Rule P S Γ (.each .map e b) [⟨Γ, e, .list E n⟩] (some ⟨Γ.bind E, b, .item E'⟩) []
        (.list (E'.mapOrigin (Origin.escape Γ.binders.length)) n)
  | filter {Γ e b E n} : Γ.definition ≠ none →
      Rule P S Γ (.each .filter e b) [⟨Γ, e, .list E n⟩] (some ⟨Γ.bind E, b, .item .boolean⟩) []
        (.list E n)
  | quantifier {Γ β e b E n} : Γ.definition ≠ none →
      Rule P S Γ (.each (.junction β) e b) [⟨Γ, e, .list E n⟩]
        (some ⟨Γ.bind E, b, .item .boolean⟩) [] (.item .boolean)
  | find {Γ e b E n} : Γ.definition ≠ none →
      Rule P S Γ (.each .find e b) [⟨Γ, e, .list E n⟩] (some ⟨Γ.bind E, b, .item .boolean⟩) []
        (.item E)
  | sort {Γ d e b E k n} : Γ.definition ≠ none → k.Ordered →
      Rule P S Γ (.each (.sort d) e b) [⟨Γ, e, .list E n⟩]
        (some ⟨Γ.bind E, b, .item (.scalar k)⟩) [] (.list E n)
  | sortMeasure {Γ d e b E m n} : Γ.definition ≠ none →
      Rule P S Γ (.each (.sort d) e b) [⟨Γ, e, .list E n⟩]
        (some ⟨Γ.bind E, b, .item (.measure m)⟩) [] (.list E n)
  | sum {Γ e b E n} {kind : Amount} : Γ.definition ≠ none →
      Rule P S Γ (.each (.sum kind) e b) [⟨Γ, e, .list E n⟩]
        (some ⟨Γ.bind E, b, .item (.scalar kind.kind)⟩) [] (.item (.scalar kind.kind))
  /-- The parts are the list, and then the owner. -/
  | total {Γ F ω e b E n U o hs} : Γ.definition ≠ none → Owner Γ ω o hs →
      Rule P S Γ (.total F ω e b) (⟨Γ, e, .list E n⟩ :: hs)
        (some ⟨Γ.bind E, b, .item (.measure ⟨F, U, o⟩)⟩) [] (.item (.measure ⟨F, U, o⟩))
  | looseTotal {Γ F e b E n U o} : Γ.definition ≠ none →
      Rule P S Γ (.total F none e b) [⟨Γ, e, .list E n⟩]
        (some ⟨Γ.bind E, b, .item (.measure ⟨F, U, o⟩)⟩) [] (.item (.measure ⟨F, U, .several⟩))
  | product {Γ e b E n} {kind : Amount} : Γ.definition ≠ none →
      Rule P S Γ (.each (.product kind) e b) [⟨Γ, e, .list E n⟩]
        (some ⟨Γ.bind E, b, .item (.scalar kind.kind)⟩) [] (.item (.scalar kind.kind))
  | unique {Γ e b E n ds parts} : Γ.definition ≠ none →
      Rule P S Γ (.each .unique e b) [⟨Γ, e, .list E n⟩]
        (some ⟨Γ.bind E, b, .item (.index ds parts 1)⟩) [] (.item .boolean)
  | index {Γ e b E n ds parts} : Γ.definition ≠ none →
      Rule P S Γ (.each .index e b) [⟨Γ, e, .list E n⟩]
        (some ⟨Γ.bind E, b, .item (.index ds parts 1)⟩) [] (.item (.index ds parts n))
  | entry {Γ e es ds Es parts} : es.length = Es.length → List.Forall₂ Base.IsPart Es parts →
      Rule P S Γ (.primitive .entry (e :: es)) (⟨Γ, e, .item (.inst ds)⟩ :: items Γ es Es) none []
        (.item (.index ds parts 1))
  | lookup {Γ e es ds Es parts n} : es.length = Es.length →
      List.Forall₂ Base.MatchesPart Es parts →
      Rule P S Γ (.primitive .lookup (e :: es)) (⟨Γ, e, .item (.index ds parts n)⟩ :: items Γ es Es)
        none [] (.item (.inst ds))

/-- A derivation: a rule with derivations of all that it asks. -/
inductive Deriv (P : Program) (S : Signature) : Hyp → Prop
  | mk {h : Hyp} {parts : List Hyp} {body : Option Hyp} {literals : List LiteralUse} {τ : Ty} :
      Rule P S h.scope h.term parts body literals τ → WellFormed P h.scope τ → τ.Fits h.ty →
      WellFormed P h.scope h.ty → (∀ x ∈ parts, Deriv P S x) → (∀ x, body = some x → Deriv P S x) →
      (∀ u ∈ literals, Deriv P S u.hyp) → Deriv P S h

variable {P : Program} {S : Signature}

namespace ValidRules

theorem mem_items {Γ : Scope} {es : List Term} {Es : List Base}
    (h : List.Forall₂ (fun e E => Deriv P S ⟨Γ, e, .item E⟩) es Es) :
    es.length = Es.length ∧ ∀ x ∈ items Γ es Es, Deriv P S x := by
  induction h with
  | nil => simp [items]
  | cons h _ ih =>
    refine ⟨by simp [ih.1], fun x hx => ?_⟩
    simp only [items, List.zipWith_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h
    · exact ih.2 x hx

theorem scope_of_items {Γ : Scope} {es : List Term} {Es : List Base} {x : Hyp} (h : x ∈ items Γ es Es) :
    x.scope = Γ := by
  unfold items at h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  simp

theorem scope_of_owner {Γ : Scope} {ω : Option Term} {o : Origin} {hs : List Hyp}
    (h : Owner Γ ω o hs) {x : Hyp} (hx : x ∈ hs) : x.scope = Γ := by
  cases h with
  | nobody => simp at hx
  | path _ => rw [List.mem_singleton.mp hx]

/-- A scope is itself at its own level. -/
theorem at_self (Γ : Scope) : ∃ L, Γ = Γ.at L := by
  obtain ⟨f, bs, b, r⟩ := Γ
  cases r with
  | none => exact ⟨⟨0, 0⟩, rfl⟩
  | some r => exact ⟨r.level, rfl⟩

theorem one {x : Hyp} (d : Deriv P S x) : ∀ z ∈ [x], Deriv P S z := by
  intro z hz
  rw [List.mem_singleton.mp hz]
  exact d

theorem two {x y : Hyp} (d : Deriv P S x) (e : Deriv P S y) : ∀ z ∈ [x, y], Deriv P S z := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact d
  · exact one e z hz

theorem body {x : Hyp} (d : Deriv P S x) : ∀ z, some x = some z → Deriv P S z := by
  rintro z ⟨rfl⟩
  exact d

end ValidRules

open ValidRules

/-- By induction over the derivation, a case for every rule: each is a rule here, with what its
premises say as what it asks. A veto argument is a boolean by the rule for vetoes. -/
theorem derives {Γ : Scope} {t : Term} {T : Ty} (h : HasType P S Γ t T) : Deriv P S ⟨Γ, t, T⟩ := by
  refine HasType.rec (motive_1 := fun Γ t τ _ => ∃ parts body lits, Rule P S Γ t parts body lits τ ∧
      (∀ x ∈ parts, Deriv P S x) ∧ (∀ x, body = some x → Deriv P S x) ∧ ∀ u ∈ lits, Deriv P S u.hyp)
    (motive_2 := fun Γ t T _ => Deriv P S ⟨Γ, t, T⟩)
    (motive_3 := fun Γ es Es _ => List.Forall₂ (fun e E => Deriv P S ⟨Γ, e, .item E⟩) es Es)
    (motive_4 := fun Γ ω o _ => ∃ hs, Owner Γ ω o hs ∧ ∀ x ∈ hs, Deriv P S x)
    ?boolean ?number ?ratio ?text ?date ?time ?instant ?quantity ?self ?parameter ?result ?binder
    ?implicit ?project ?projectRow ?apply ?plain ?keepSum ?looseSum ?comparison ?keepLeft
    ?keepRight ?looseLeft ?looseRight ?keepAbsolute ?looseAbsolute ?keepRound ?keepStep
    ?looseRound ?looseStep ?scaling ?fresh ?shiftDuration ?shiftCalendar ?spanDuration
    ?spanCalendar ?magnitude ?range ?lower ?upper ?member ?memberMeasure ?junction ?choose ?veto
    ?isVeto ?list ?append ?top ?fin ?map ?filter ?quantifier ?find ?sort ?sortMeasure ?sum ?total
    ?looseTotal ?product ?unique ?index ?entry ?lookup ?fits ?nil ?cons ?nobody ?path h
  case fits =>
    intro Γ t T T' hr h1 h2 h3 ih
    obtain ⟨parts, body, lits, hr, a, b, c⟩ := ih
    exact .mk hr h1 h2 h3 a b c
  case nil => intros; exact .nil
  case cons => intro _ _ _ _ _ _ _ a b; exact .cons a b
  case nobody => intros; exact ⟨_, .nobody, by simp⟩
  case path => intro _ _ _ _ h _ ih; exact ⟨_, .path h, by simpa using ih⟩
  case apply =>
    intro Γ f n args provs D l m h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ih1 ih2 ih3
    refine ⟨_, _, _, .apply l m h1 h2 h3 h4 h5 h6 h7 h9 h11 h12 h14, ?_, by simp, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨⟨y, b, u⟩, ha, rfl⟩ := List.mem_map.mp hx
        obtain ⟨ha, hb⟩ := List.mem_filter.mp ha
        have hb : b = false := by simpa using hb
        subst hb
        by_cases hv : Meaning.IsVeto u
        · simp only [argumentTy, ite_eq_left hv]
          obtain ⟨k, m, rfl⟩ := hv
          exact .mk .veto (by trivial) (.item .same) (by trivial) (by simp) (by simp) (by simp)
        · simp only [argumentTy, ite_eq_right hv]
          exact ih1 _ _ ha hv
      · obtain ⟨⟨g, u⟩, ha, rfl⟩ := List.mem_map.mp hx
        exact ih3 _ _ ha
    · intro u hu
      obtain ⟨⟨y, b, v⟩, ha, rfl⟩ := List.mem_map.mp hu
      obtain ⟨ha, hb⟩ := List.mem_filter.mp ha
      have hb : b = true := by simpa using hb
      subst hb
      exact ih2 _ _ ha
  case parameter => intro _ _ _ _ a b c d; exact ⟨_, _, _, .parameter a b c d, by simp, by simp, by simp⟩
  case project => intro _ _ _ _ _ _ b c d; exact ⟨_, _, _, .project b c, one d, by simp, by simp⟩
  case plain =>
    intro _ _ _ _ _ a _ c d
    obtain ⟨d1, d2⟩ := mem_items d
    exact ⟨_, _, _, .plain a d1 c, d2, by simp, by simp⟩
  case keepSum =>
    intro _ _ _ _ _ _ _ _ _ _ a _ _ d e f g h i
    exact ⟨_, _, _, .keepSum a d e f g, two h i, by simp, by simp⟩
  case quantity =>
    intro _ _ _ _ _ _ _ a b _ d e ⟨hs, ho, hd⟩
    exact ⟨_, _, _, .quantity a b ho d e, hd, by simp, by simp⟩
  case fresh =>
    intro _ _ _ _ _ _ _ _ a _ c _ d ⟨hs, ho, hd⟩
    obtain ⟨d1, d2⟩ := mem_items d
    refine ⟨_, _, _, .fresh a d1 c ho, fun x hx => ?_, by simp, by simp⟩
    rcases List.mem_append.mp hx with h | h
    exacts [hd x h, d2 x h]
  case total =>
    intro _ _ _ _ _ _ _ _ _ a _ _ _ d ⟨hs, ho, hd⟩ f
    exact ⟨_, _, _, .total a ho, by simpa using ⟨d, hd⟩, by simpa using f, by simp⟩
  case choose =>
    intro _ _ _ _ _ _ _ a b c
    refine ⟨_, _, _, .choose, ?_, by simp, by simp⟩
    intro x hx
    simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | ⟨y, hy, rfl | rfl⟩
    exacts [a, b y hy, c y hy]
  case entry =>
    intro _ _ _ _ _ _ _ _ a b c
    obtain ⟨d1, d2⟩ := mem_items c
    exact ⟨_, _, _, .entry d1 a, by simpa using ⟨b, d2⟩, by simp, by simp⟩
  case map => intro _ _ _ _ _ _ a _ _ d e; exact ⟨_, _, _, .map a, one d, body e, by simp⟩
  case boolean => intros; exact ⟨_, _, _, .boolean, by simp, by simp, by simp⟩
  case number => intro _ _ a; exact ⟨_, _, _, .number a, by simp, by simp, by simp⟩
  case ratio => intro _ _ a; exact ⟨_, _, _, .ratio a, by simp, by simp, by simp⟩
  case text => intro _ _ a; exact ⟨_, _, _, .text a, by simp, by simp, by simp⟩
  case date => intro _ _ _ a; exact ⟨_, _, _, .date a, by simp, by simp, by simp⟩
  case time => intro _ _ _ a; exact ⟨_, _, _, .time a, by simp, by simp, by simp⟩
  case instant => intro _ a; exact ⟨_, _, _, .instant a, by simp, by simp, by simp⟩
  case self => intro _ _ a; exact ⟨_, _, _, .self a, by simp, by simp, by simp⟩
  case result => intro _ _ _ _ a b c d; exact ⟨_, _, _, .result a b c d, by simp, by simp, by simp⟩
  case binder => intro _ _ _ a b; exact ⟨_, _, _, .binder a b, by simp, by simp, by simp⟩
  case implicit => intro _ _ a b; exact ⟨_, _, _, .implicit a b, by simp, by simp, by simp⟩
  case projectRow =>
    intro _ _ _ _ _ _ b c d
    exact ⟨_, _, _, .projectRow b c, one d, by simp, by simp⟩
  case looseSum =>
    intro _ _ _ _ _ _ _ _ a _ _ d e
    exact ⟨_, _, _, .looseSum a, two d e, by simp, by simp⟩
  case comparison =>
    intro _ _ _ _ _ _ _ _ a _ _ d e
    exact ⟨_, _, _, .comparison a, two d e, by simp, by simp⟩
  case keepLeft =>
    intro _ _ _ _ _ _ _ _ a _ _ b c d e
    exact ⟨_, _, _, .keepLeft a b c, two d e, by simp, by simp⟩
  case keepRight =>
    intro _ _ _ _ _ _ _ _ b _ c d e
    exact ⟨_, _, _, .keepRight b c, two d e, by simp, by simp⟩
  case looseLeft =>
    intro _ _ _ _ _ _ _ _ a _ _ b d e
    exact ⟨_, _, _, .looseLeft a b, two d e, by simp, by simp⟩
  case looseRight =>
    intro _ _ _ _ _ _ _ _ b _ d e
    exact ⟨_, _, _, .looseRight b, two d e, by simp, by simp⟩
  case keepAbsolute =>
    intro _ _ _ _ _ _ b d
    exact ⟨_, _, _, .keepAbsolute b, one d, by simp, by simp⟩
  case looseAbsolute =>
    intro _ _ _ _ _ _ d
    exact ⟨_, _, _, .looseAbsolute, one d, by simp, by simp⟩
  case keepRound =>
    intro _ _ _ _ _ _ a _ b d
    exact ⟨_, _, _, .keepRound a b, one d, by simp, by simp⟩
  case keepStep =>
    intro _ _ _ _ _ _ _ _ a _ _ b c d e
    exact ⟨_, _, _, .keepStep a b c, two d e, by simp, by simp⟩
  case looseRound =>
    intro _ _ _ _ _ _ a _ d
    exact ⟨_, _, _, .looseRound a, one d, by simp, by simp⟩
  case looseStep =>
    intro _ _ _ _ _ _ _ _ a _ _ d e
    exact ⟨_, _, _, .looseStep a, two d e, by simp, by simp⟩
  case scaling =>
    intro _ _ _ _ a _ b c d
    obtain ⟨d1, d2⟩ := mem_items d
    exact ⟨_, _, _, .scaling a d1 b c, d2, by simp, by simp⟩
  case shiftDuration =>
    intro _ _ _ _ _ _ _ _ a d e
    exact ⟨_, _, _, .shiftDuration a, two d e, by simp, by simp⟩
  case shiftCalendar =>
    intro _ _ _ _ _ _ _ _ a d e
    exact ⟨_, _, _, .shiftCalendar a, two d e, by simp, by simp⟩
  case spanDuration =>
    intro _ _ _ _ _ _ _ a _ d ⟨hs, ho, hd⟩
    exact ⟨_, _, _, .spanDuration a ho, by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hd x h
      · rw [List.mem_singleton.mp h]
        exact d, by simp, by simp⟩
  case spanCalendar =>
    intro _ _ _ _ _ _ _ a _ d ⟨hs, ho, hd⟩
    exact ⟨_, _, _, .spanCalendar a ho, by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hd x h
      · rw [List.mem_singleton.mp h]
        exact d, by simp, by simp⟩
  case magnitude =>
    intro _ _ _ _ _ _ _ a b c d
    exact ⟨_, _, _, .magnitude a b c, one d, by simp, by simp⟩
  case range =>
    intro _ _ _ _ _ _ d e
    exact ⟨_, _, _, .range, two d e, by simp, by simp⟩
  case lower => intro _ _ _ _ d; exact ⟨_, _, _, .lower, one d, by simp, by simp⟩
  case upper => intro _ _ _ _ d; exact ⟨_, _, _, .upper, one d, by simp, by simp⟩
  case member =>
    intro _ _ _ _ _ _ d e
    exact ⟨_, _, _, .member, two d e, by simp, by simp⟩
  case memberMeasure =>
    intro _ _ _ _ _ _ _ _ _ d e
    exact ⟨_, _, _, .memberMeasure, two d e, by simp, by simp⟩
  case junction =>
    intro _ _ _ _ d
    refine ⟨_, _, _, .junction, ?_, by simp, by simp⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact d y hy
  case veto => intros; exact ⟨_, _, _, .veto, by simp, by simp, by simp⟩
  case isVeto => intro _ _ _ _ d; exact ⟨_, _, _, .isVeto, one d, by simp, by simp⟩
  case list =>
    intro _ _ _ _ d
    refine ⟨_, _, _, .list, ?_, by simp, by simp⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact d y hy
  case append =>
    intro _ _ _ _ _ _ _ _ d e
    exact ⟨_, _, _, .append, two d e, by simp, by simp⟩
  case top =>
    intro _ _ _ _ _ _ _ d e
    exact ⟨_, _, _, .top, two d e, by simp, by simp⟩
  case fin => intro _ _ _ _ _ _ d; exact ⟨_, _, _, .end, one d, by simp, by simp⟩
  case filter =>
    intro _ _ _ _ _ a _ _ d e
    exact ⟨_, _, _, .filter a, one d, body e, by simp⟩
  case quantifier =>
    intro _ _ _ _ _ _ a _ _ d e
    exact ⟨_, _, _, .quantifier a, one d, body e, by simp⟩
  case find =>
    intro _ _ _ _ _ a _ _ d e
    exact ⟨_, _, _, .find a, one d, body e, by simp⟩
  case sort =>
    intro _ _ _ _ _ _ _ a _ _ b d e
    exact ⟨_, _, _, .sort a b, one d, body e, by simp⟩
  case sortMeasure =>
    intro _ _ _ _ _ _ _ a _ _ d e
    exact ⟨_, _, _, .sortMeasure a, one d, body e, by simp⟩
  case sum =>
    intro _ _ _ _ _ _ a _ _ d e
    exact ⟨_, _, _, .sum a, one d, body e, by simp⟩
  case looseTotal =>
    intro _ _ _ _ _ _ _ _ a _ _ d e
    exact ⟨_, _, _, .looseTotal a, one d, body e, by simp⟩
  case product =>
    intro _ _ _ _ _ _ a _ _ d e
    exact ⟨_, _, _, .product a, one d, body e, by simp⟩
  case unique =>
    intro _ _ _ _ _ _ _ a _ _ d e
    exact ⟨_, _, _, .unique a, one d, body e, by simp⟩
  case index =>
    intro _ _ _ _ _ _ _ a _ _ d e
    exact ⟨_, _, _, .index a, one d, body e, by simp⟩
  case lookup =>
    intro _ _ _ _ _ _ _ _ _ a b c
    obtain ⟨d1, d2⟩ := mem_items c
    exact ⟨_, _, _, .lookup d1 a, by simpa using ⟨b, d2⟩, by simp, by simp⟩

/-- A derivation has a well-formed type: it says so. -/
theorem deriv_formed {h : Hyp} (hd : Deriv P S h) : WellFormed P h.scope h.ty := by
  cases hd with
  | mk _ _ _ h => exact h

/-- What a rule asks of a body is an item in the scope of an element of the list, which is the first
part: by cases. -/
theorem rule_body {Γ : Scope} {t : Term} {parts : List Hyp} {h : Hyp} {literals : List LiteralUse}
    {τ : Ty} (hr : Rule P S Γ t parts (some h) literals τ) : ∃ e E E' n,
    parts.head? = some ⟨Γ, e, .list E n⟩ ∧ h.scope = Γ.bind E ∧ h.ty = .item E' := by
  cases hr <;> exact ⟨_, _, _, _, rfl, rfl, rfl⟩

/-- The parts of a term are asked to be terms of the same scope, at other levels only in an
application: by cases. -/
theorem rule_scopes {Γ : Scope} {t : Term} {parts : List Hyp} {body : Option Hyp}
    {literals : List LiteralUse} {τ : Ty} (hr : Rule P S Γ t parts body literals τ) :
    ∀ h ∈ parts, ∃ L, h.scope = Γ.at L ∧
      ((∀ f n arguments providers, t ≠ .apply f n arguments providers) → h.scope = Γ) := by
  have same : ∀ {h : Hyp}, h.scope = Γ → ∃ L, h.scope = Γ.at L ∧
      ((∀ f n arguments providers, t ≠ .apply f n arguments providers) → h.scope = Γ) := by
    intro h hh
    obtain ⟨L, hL⟩ := at_self Γ
    exact ⟨L, hh.trans hL, fun _ => hh⟩
  cases hr
  case apply =>
    intro h hh
    simp only [applyParts, List.mem_append, List.mem_map] at hh
    rcases hh with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ <;>
      exact ⟨_, rfl, fun h => absurd rfl (h _ _ _ _)⟩
  case choose =>
    intro h hh
    simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | ⟨y, _, rfl | rfl⟩ <;> exact same rfl
  all_goals
    intro h hh
    refine same ?_
    repeat (rcases List.mem_cons.mp hh with rfl | hh; · rfl)
    first
    | exact absurd hh List.not_mem_nil
    | (obtain ⟨y, _, rfl⟩ := List.mem_map.mp hh; rfl)
    | exact scope_of_items hh
    | exact scope_of_owner ‹Owner Γ _ _ _› hh
    | (rcases List.mem_append.mp hh with hh | hh
       · exact scope_of_owner ‹Owner Γ _ _ _› hh
       · first
         | exact scope_of_items hh
         | rw [List.mem_singleton.mp hh])

end Lemma.Proofs.Valid
