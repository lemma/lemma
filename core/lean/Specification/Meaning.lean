module
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Set.Basic

/-! What a Lemma program means (`CORE.md` 3, 5 and 7), in mathematics of its own.

Nothing here knows how a program is stored or evaluated. A program is a tree, a value is a value, and
the rules say which outcome a term has. They compute nothing.

So far: booleans, numbers, parameters without predicates, results, primitives on numbers and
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
  | primitive (op : Operator) (operands : List Term)
  /-- `and` with `false` absorbing, `or` with `true`. -/
  | junction (absorbing : Bool) (operands : List Term)
  /-- The default, and the branches: a condition and a body each. -/
  | choose (default : Term) (branches : List (Term × Term))
  | veto (kind : VetoKind) (message : Nat)
  | isVeto (e : Term)

structure Parameter where
  label : Nat
  default : Option Term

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

/-! ## Evaluation (7) -/

variable (D : Definition) (σ : Request)

mutual

/-- The term has the outcome. -/
inductive Evaluates : Term → Outcome → Prop
  | boolean {b} : Evaluates (.boolean b) (.value (.boolean b))
  | number {q} : Evaluates (.number q) (.value (.number q))
  /-- 7.8: the request gives the value. -/
  | given {x p v} : D.parameters[x]? = some p → σ [.label p.label] = some v →
      Evaluates (.parameter x) (.value v)
  /-- 7.8: it does not, and there is a default. -/
  | default {x p t o} : D.parameters[x]? = some p → σ [.label p.label] = none →
      p.default = some t → Evaluates t o → Evaluates (.parameter x) o
  /-- 7.8: there is no value. -/
  | missing {x p} : D.parameters[x]? = some p → σ [.label p.label] = none → p.default = none →
      Evaluates (.parameter x) (.veto (.missing {[.label p.label]}))
  | result {r q o} : D.results[r]? = some q → Evaluates q.body o → Evaluates (.result r) o
  | primitive {op es os o} : Walks es os → Strict (apply op) os o → Evaluates (.primitive op es) o
  | junction {β es os o} : Joins β es os → Junction β os o → Evaluates (.junction β es) o
  | choose {d bs o} : Chooses bs.reverse d o → Evaluates (.choose d bs) o
  | user {m} : Evaluates (.veto .user m) (.veto (.user m))
  | computation {m} : Evaluates (.veto .computation m) (.veto (.computation (.program m)))
  | isValue {e v} : Evaluates e (.value v) → Evaluates (.isVeto e) (.value (.boolean false))
  | isVeto {e r} : Evaluates e (.veto r) → Evaluates (.isVeto e) (.value (.boolean true))

/-- 7.4: the outcomes that a strict operator demands, up to the first veto that is not for missing
data. -/
inductive Walks : List Term → List Outcome → Prop
  | done : Walks [] []
  | hard {e es r} : Evaluates e (.veto r) → r.Hard → Walks (e :: es) [.veto r]
  | goes {e es v os} : Evaluates e (.value v) → Walks es os → Walks (e :: es) (.value v :: os)
  | lacks {e es K os} : Evaluates e (.veto (.missing K)) → Walks es os →
      Walks (e :: es) (.veto (.missing K) :: os)

/-- 7.5: the outcomes that `and` or `or` demands, up to the first that absorbs. -/
inductive Joins : Bool → List Term → List Outcome → Prop
  | empty {β} : Joins β [] []
  | absorbs {β e es} : Evaluates e (.value (.boolean β)) → Joins β (e :: es) [.value (.boolean β)]
  | passes {β e es os} : Evaluates e (.value (.boolean !β)) → Joins β es os →
      Joins β (e :: es) (.value (.boolean !β) :: os)
  | vetoed {β e es r os} : Evaluates e (.veto r) → Joins β es os → Joins β (e :: es) (.veto r :: os)

/-- 7.6: a choice among branches, the first of these that is true, or a default. -/
inductive Chooses : List (Term × Term) → Term → Outcome → Prop
  | otherwise {d o} : Evaluates d o → Chooses [] d o
  | yes {c b bs d o} : Evaluates c (.value (.boolean true)) → Evaluates b o →
      Chooses ((c, b) :: bs) d o
  | no {c b bs d o} : Evaluates c (.value (.boolean false)) → Chooses bs d o →
      Chooses ((c, b) :: bs) d o
  | refused {c b bs d r} : Evaluates c (.veto r) → Chooses ((c, b) :: bs) d (.veto r)

end

end Lemma.Meaning
