module
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Set.Basic

/-! What a Lemma program means (`CORE.md` 3, 5 and 7), in mathematics of its own.

Nothing here knows how a program is stored or evaluated. A program is a tree, a value is a value, and
the rules say which outcome a term has. They compute nothing.

So far: booleans, numbers, parameters with their predicates, results, primitives on numbers and
booleans, `and`, `or`, `choose`, vetoes and `is_veto`, in one definition. -/

@[expose] public section

namespace Lemma.Meaning

/-! ## Values and outcomes (3.1, 3.2) -/

/-- A part of a key (5.3). -/
inductive Segment where
  | label (l : Nat)
  | position (j : Nat)

/-- The key of a value that a request may give (5.3). -/
abbrev Key := List Segment

inductive Value where
  | boolean (b : Bool)
  | number (q : ℚ)

/-- What a computation vetoes with. -/
inductive Cause where
  | beyondExact
  | divisionByZero
  | program (message : Nat)

/-- Why a term has no value (3.2). -/
inductive Reason where
  | missing (keys : Set Key)
  | computation (cause : Cause)
  | invalidData (key : Key) (message : Nat)
  | user (message : Nat)

inductive Outcome where
  | value (v : Value)
  | veto (r : Reason)

/-- A reason other than `missing`. -/
def Reason.Hard : Reason → Prop
  | .missing _ => False
  | _ => True

/-! ## Programs (5) -/

inductive Operator where
  | add | subtract | multiply | divide
  | less | atMost | greater | atLeast | is
  | not

inductive VetoKind where
  | user
  | computation

/-- A term (5.2). -/
inductive Term where
  | boolean (b : Bool)
  | number (q : ℚ)
  /-- A read of a parameter. -/
  | parameter (x : Nat)
  /-- A read of a result. -/
  | result (r : Nat)
  /-- A read of a variable: what a predicate binds. -/
  | binder (k : Nat)
  | primitive (op : Operator) (operands : List Term)
  /-- `and` with `false` absorbing, `or` with `true`. -/
  | junction (absorbing : Bool) (operands : List Term)
  /-- The default, and the branches: a condition and a body each. -/
  | choose (default : Term) (branches : List (Term × Term))
  | veto (kind : VetoKind) (message : Nat)
  | isVeto (e : Term)

/-- A predicate of a parameter: a condition on its value, and a message (4.4). -/
structure Predicate where
  condition : Term
  message : Nat

structure Parameter where
  label : Nat
  default : Option Term
  predicates : List Predicate

structure Result where
  label : Nat
  body : Term

structure Definition where
  parameters : List Parameter
  results : List Result

/-- The values a request gives (7.2). -/
abbrev Request := Key → Option Value

/-! ## Primitives (8.2) -/

/-- The most bits of a numerator or a denominator. -/
def bits : Nat := 32768

def Fits (q : ℚ) : Prop := q.num.natAbs < 2 ^ bits ∧ q.den < 2 ^ bits

open Classical in
/-- A number within the limit, or the veto beyond it. -/
noncomputable def exact (q : ℚ) : Outcome :=
  if Fits q then .value (.number q) else .veto (.computation .beyondExact)

def holds (b : Prop) [Decidable b] : Outcome := .value (.boolean (decide b))

/-- A primitive applied to values; none where it has no meaning. -/
noncomputable def apply : Operator → List Value → Option Outcome
  | .add, [.number a, .number b] => some (exact (a + b))
  | .subtract, [.number a, .number b] => some (exact (a - b))
  | .multiply, [.number a, .number b] => some (exact (a * b))
  | .divide, [.number a, .number b] =>
    some (if b = 0 then .veto (.computation .divisionByZero) else exact (a / b))
  | .less, [.number a, .number b] => some (holds (a < b))
  | .atMost, [.number a, .number b] => some (holds (a ≤ b))
  | .greater, [.number a, .number b] => some (holds (b < a))
  | .atLeast, [.number a, .number b] => some (holds (b ≤ a))
  | .is, [.number a, .number b] => some (holds (a = b))
  | .is, [.boolean a, .boolean b] => some (holds (a = b))
  | .not, [.boolean b] => some (.value (.boolean !b))
  | _, _ => none

/-- The outcome of a strict operator, from the outcomes it demands (7.4). -/
inductive Strict (f : List Value → Option Outcome) : List Outcome → Outcome → Prop
  | stop {os r} : os.getLast? = some (.veto r) → r.Hard → Strict f os (.veto r)
  | missing {os} : (∀ r, .veto r ∈ os → ¬ r.Hard) → (∃ r, .veto r ∈ os) →
      Strict f os (.veto (.missing {k | ∃ K, .veto (.missing K) ∈ os ∧ k ∈ K}))
  | value {vs o} : f vs = some o → Strict f (vs.map .value) o

/-- The outcome of `and` or `or`, from the outcomes it demands (7.5). -/
inductive Junction (β : Bool) : List Outcome → Outcome → Prop
  | absorbed {os} : .value (.boolean β) ∈ os → Junction β os (.value (.boolean β))
  | veto {os r before after} : .value (.boolean β) ∉ os → os = before ++ .veto r :: after →
      (∀ o ∈ before, ∃ v, o = .value v) → Junction β os (.veto r)
  | all {os} : (∀ o ∈ os, o = .value (.boolean !β)) → Junction β os (.value (.boolean !β))

/-- The check of a predicate, from the outcome of its condition (7.8). -/
def check (refusal : Nat → Reason) (message : Nat) : Outcome → Outcome
  | .value (.boolean false) => .veto (refusal message)
  | o => o

/-- The reason of a predicate that a value of the request refuses. -/
def ofData (label : Nat) (message : Nat) : Reason := .invalidData [.label label] message

/-- The reason of a predicate that any other value refuses. -/
def ofComputation (message : Nat) : Reason := .computation (.program message)

/-! ## Evaluation (7) -/

variable (D : Definition) (σ : Request)

mutual

/-- The term has the outcome, where the variables have these values. -/
inductive Evaluates : List Value → Term → Outcome → Prop
  | boolean {ρ b} : Evaluates ρ (.boolean b) (.value (.boolean b))
  | number {ρ q} : Evaluates ρ (.number q) (.value (.number q))
  | binder {ρ k v} : ρ[k]? = some v → Evaluates ρ (.binder k) (.value v)
  /-- 7.8: the request gives the value. -/
  | given {ρ x p v os o} : D.parameters[x]? = some p → σ [.label p.label] = some v →
      Checks (ofData p.label) v p.predicates os → Strict (fun _ => some (.value v)) os o →
      Evaluates ρ (.parameter x) o
  /-- 7.8: it does not, and there is a default, with a value. -/
  | default {ρ x p t v os o} : D.parameters[x]? = some p → σ [.label p.label] = none →
      p.default = some t → Evaluates [] t (.value v) → Checks ofComputation v p.predicates os →
      Strict (fun _ => some (.value v)) os o → Evaluates ρ (.parameter x) o
  /-- 7.8: it does not, and there is a default, without a value. -/
  | noDefault {ρ x p t r} : D.parameters[x]? = some p → σ [.label p.label] = none →
      p.default = some t → Evaluates [] t (.veto r) → Evaluates ρ (.parameter x) (.veto r)
  /-- 7.8: there is no value. -/
  | missing {ρ x p} : D.parameters[x]? = some p → σ [.label p.label] = none → p.default = none →
      Evaluates ρ (.parameter x) (.veto (.missing {[.label p.label]}))
  | result {ρ r q o} : D.results[r]? = some q → Evaluates [] q.body o → Evaluates ρ (.result r) o
  | primitive {ρ op es os o} : Walks ρ es os → Strict (apply op) os o →
      Evaluates ρ (.primitive op es) o
  | junction {ρ β es os o} : Joins ρ β es os → Junction β os o → Evaluates ρ (.junction β es) o
  | choose {ρ d bs o} : Chooses ρ bs.reverse d o → Evaluates ρ (.choose d bs) o
  | user {ρ m} : Evaluates ρ (.veto .user m) (.veto (.user m))
  | computation {ρ m} : Evaluates ρ (.veto .computation m) (.veto (.computation (.program m)))
  | isValue {ρ e v} : Evaluates ρ e (.value v) → Evaluates ρ (.isVeto e) (.value (.boolean false))
  | isVeto {ρ e r} : Evaluates ρ e (.veto r) → Evaluates ρ (.isVeto e) (.value (.boolean true))

/-- 7.4: the outcomes that a strict operator demands, up to the first veto that is not for missing
data. -/
inductive Walks : List Value → List Term → List Outcome → Prop
  | done {ρ} : Walks ρ [] []
  | hard {ρ e es r} : Evaluates ρ e (.veto r) → r.Hard → Walks ρ (e :: es) [.veto r]
  | goes {ρ e es v os} : Evaluates ρ e (.value v) → Walks ρ es os →
      Walks ρ (e :: es) (.value v :: os)
  | lacks {ρ e es K os} : Evaluates ρ e (.veto (.missing K)) → Walks ρ es os →
      Walks ρ (e :: es) (.veto (.missing K) :: os)

/-- 7.8: the checks of a value that its predicates demand, as a strict operator demands them. -/
inductive Checks : (Nat → Reason) → Value → List Predicate → List Outcome → Prop
  | all {f v} : Checks f v [] []
  | fails {f v c cs o r} : Evaluates [v] c.condition o → check f c.message o = .veto r → r.Hard →
      Checks f v (c :: cs) [.veto r]
  | holds {f v c cs o w os} : Evaluates [v] c.condition o → check f c.message o = .value w →
      Checks f v cs os → Checks f v (c :: cs) (.value w :: os)
  | waits {f v c cs o K os} : Evaluates [v] c.condition o →
      check f c.message o = .veto (.missing K) → Checks f v cs os →
      Checks f v (c :: cs) (.veto (.missing K) :: os)

/-- 7.5: the outcomes that `and` or `or` demands, up to the first that absorbs. -/
inductive Joins : List Value → Bool → List Term → List Outcome → Prop
  | empty {ρ β} : Joins ρ β [] []
  | absorbs {ρ β e es} : Evaluates ρ e (.value (.boolean β)) →
      Joins ρ β (e :: es) [.value (.boolean β)]
  | passes {ρ β e es os} : Evaluates ρ e (.value (.boolean !β)) → Joins ρ β es os →
      Joins ρ β (e :: es) (.value (.boolean !β) :: os)
  | vetoed {ρ β e es r os} : Evaluates ρ e (.veto r) → Joins ρ β es os →
      Joins ρ β (e :: es) (.veto r :: os)

/-- 7.6: a choice among branches, the first of these that is true, or a default. -/
inductive Chooses : List Value → List (Term × Term) → Term → Outcome → Prop
  | otherwise {ρ d o} : Evaluates ρ d o → Chooses ρ [] d o
  | yes {ρ c b bs d o} : Evaluates ρ c (.value (.boolean true)) → Evaluates ρ b o →
      Chooses ρ ((c, b) :: bs) d o
  | no {ρ c b bs d o} : Evaluates ρ c (.value (.boolean false)) → Chooses ρ bs d o →
      Chooses ρ ((c, b) :: bs) d o
  | refused {ρ c b bs d r} : Evaluates ρ c (.veto r) → Chooses ρ ((c, b) :: bs) d (.veto r)

end

end Lemma.Meaning
