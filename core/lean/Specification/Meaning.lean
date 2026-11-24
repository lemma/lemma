module
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Set.Basic

/-! What a Lemma program means (`CORE.md` 3, 5 and 7), in mathematics of its own.

Nothing here knows how a program is stored or evaluated. A program is a tree, a value is a value, and
the rules say which outcome a term has. They compute nothing.

So far: booleans, numbers, ratios, parameters with their predicates, results, primitives on these, `and`, `or`, `choose`, vetoes and `is_veto`, applications, instances and projections,
implicit parameters and providers, lists and their operators, rows. -/

@[expose] public section

namespace Lemma.Meaning

/-! ## Values and outcomes (3.1, 3.2) -/

/-- A part of a key (5.3): the label of a parameter, the name of an application, or a position; or
that the application is in a root binding term. -/
inductive Segment where
  | root
  | label (l : Nat)
  | application (n : Nat)
  | position (j : Nat)

/-- The key of a value that a request may give (5.3). -/
abbrev Key := List Segment

/-- What a computation vetoes with. -/
inductive Cause where
  | beyondExact
  | divisionByZero
  | stepNotPositive
  | listEmpty
  | countNotWhole
  | noMatch
  | noOrdering
  | program (message : Nat)

/-- Why a term has no value (3.2). -/
inductive Reason where
  | missing (keys : Set Key)
  | computation (cause : Cause)
  | invalidData (key : Key) (message : Nat)
  | user (message : Nat)

/-- A reason other than `missing`. -/
def Reason.Hard : Reason → Prop
  | .missing _ => False
  | _ => True

/-! ## Programs (5) -/

/-- The kinds of amounts. -/
inductive Amount where
  | number | ratio

inductive Operator where
  | add | subtract | multiply | divide | modulo
  | absolute | round | floor | ceiling
  | toNumber | toRatio
  | less | atMost | greater | atLeast | is
  | not
  /-- Two lists, one after the other. -/
  | append
  /-- The first elements of a list. -/
  | top

/-- An operator on the elements of a list, with a body (5.2). -/
inductive ListOperator where
  | map
  | filter
  | sort (descending : Bool)
  | find
  /-- `any` with `true` absorbing, `all` with `false`. -/
  | junction (absorbing : Bool)
  | sum (kind : Amount)
  | product (kind : Amount)

inductive VetoKind where
  | user
  | computation

/-- A term (5.2). -/
inductive Term where
  | boolean (b : Bool)
  | number (q : ℚ)
  | ratio (q : ℚ)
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
  /-- The instance of the frame. -/
  | self
  /-- A field of an instance, by its label. -/
  | project (e : Term) (label : Nat)
  /-- An application of a definition, with its name, the terms that bind parameters, and those that
  bind implicit parameters. -/
  | apply (definition name : Nat) (arguments providers : List (Nat × Term))
  /-- A read of an implicit parameter. -/
  | implicit (g : Nat)
  | list (elements : List Term)
  /-- A list operator: its list, and its body, which has one variable more. -/
  | each (op : ListOperator) (list body : Term)
  /-- The last element of a list, or the first. -/
  | end (last : Bool) (list : Term)

/-- A predicate of a parameter: a condition on its value, and a message (4.4). -/
structure Predicate where
  condition : Term
  message : Nat

structure Parameter where
  label : Nat
  /-- Its type is of lists. -/
  list : Bool
  /-- The definition whose instances the rows of its request value are. -/
  rows : Option Nat
  default : Option Term
  predicates : List Predicate

structure Result where
  label : Nat
  body : Term

/-- A definition, with the terms that bind implicit parameters for its instances. -/
structure Definition where
  parameters : List Parameter
  results : List Result
  providers : List (Nat × Term)

/-- The term that reads the field with a label: a parameter, or else a result. -/
def Definition.field (D : Definition) (label : Nat) : Option Term :=
  match D.parameters.findIdx? (·.label = label) with
  | some x => some (.parameter x)
  | none => (D.results.findIdx? (·.label = label)).map .result

/-- A program, with the root binding of every implicit parameter. -/
structure Program where
  definitions : List Definition
  implicits : List Term
  root : Nat

/-! ## Values, instances and frames (3.1, 7.1) -/

mutual

inductive Value where
  | boolean (b : Bool)
  | number (q : ℚ)
  | ratio (q : ℚ)
  | instance (i : Instance)
  | list (elements : List Thunk)

/-- A value, or a term in a frame (7.1). -/
inductive Thunk where
  | ready (v : Value)
  | term (Φ : Frame) (t : Term)

/-- An instance, by how it is made: the root, by an application in a frame, or as a row of the request
value of a parameter of an instance. -/
inductive Instance where
  | root (definition : Nat)
  | applied (caller : Frame) (definition name : Nat) (arguments providers : List (Nat × Term))
  | row (owner : Instance) (label position definition : Nat)

/-- A frame: that of the root binding terms, one of an instance, or one of the providers of an
instance; with what its variables are bound to, the outermost first. -/
inductive Frame where
  | root
  | mk (inst : Instance) (bound : List Thunk)
  | provider (inst : Instance) (bound : List Thunk)

end

def Frame.inst : Frame → Option Instance
  | .root => none
  | .mk i _ => some i
  | .provider i _ => some i

def Frame.bound : Frame → List Thunk
  | .root => []
  | .mk _ ρ => ρ
  | .provider _ ρ => ρ

/-- The frame with a variable more: that of an element of a list (7.10). -/
def Frame.extend : Frame → Thunk → Frame
  | .root, _ => .root
  | .mk i ρ, ℓ => .mk i (ρ ++ [ℓ])
  | .provider i ρ, ℓ => .provider i (ρ ++ [ℓ])

def Instance.definition : Instance → Nat
  | .root f => f
  | .applied _ f _ _ _ => f
  | .row _ _ _ f => f

/-- The path of an instance (5.3). -/
def Instance.path : Instance → Key
  | .root _ => []
  | .applied .root _ n _ _ => [.root, .application n]
  | .applied (.mk i _) _ n _ _ => i.path ++ [.application n]
  | .applied (.provider i _) _ n _ _ => i.path ++ [.application n]
  | .row i l j _ => i.path ++ [.label l, .position j]

/-- The path that the applications of a frame add their names to. -/
def Frame.path : Frame → Key
  | .root => [.root]
  | .mk i _ => i.path
  | .provider i _ => i.path

/-- The term that binds a parameter of an instance, with its frame. -/
def Instance.argument : Instance → Nat → Option (Frame × Term)
  | .root _, _ => none
  | .applied caller _ _ arguments _, x =>
    (arguments.find? (·.1 = x)).map fun a => (caller, a.2)
  | .row _ _ _ _, _ => none

/-- The instance frame (7.1). -/
def Instance.frame (i : Instance) : Frame := .mk i []

/-- The definition of an instance. -/
def Program.definitionOf (P : Program) (i : Instance) : Option Definition :=
  P.definitions[i.definition]?

/-- The term by which the definition of an instance binds an implicit parameter. -/
def Program.provider (P : Program) (i : Instance) (g : Nat) : Option Term := do
  let D ← P.definitionOf i
  let b ← D.providers.find? (·.1 = g)
  b.2

/-- The binding of an implicit parameter that an instance receives: a term with its frame, or none
but the root binding (5.4). -/
def Instance.received (P : Program) : Instance → Nat → Option (Frame × Term)
  | .root _, _ => none
  | .applied caller _ _ _ providers, g =>
    match providers.find? (·.1 = g) with
    | some b => some (caller, b.2)
    | none =>
      match caller with
      | .root => none
      | .mk i _ =>
        match P.provider i g with
        | some e => some (.provider i [], e)
        | none => i.received P g
      | .provider i _ => i.received P g
  | .row i _ _ _, g =>
    match P.provider i g with
    | some e => some (.provider i [], e)
    | none => i.received P g

/-- The nearest binding of an implicit parameter in a frame (5.4, 7.1). -/
def Frame.binding (P : Program) : Frame → Nat → Option (Frame × Term)
  | .root, _ => none
  | .mk i _, g =>
    match P.provider i g with
    | some e => some (.provider i [], e)
    | none => i.received P g
  | .provider i _, g => i.received P g

inductive Outcome where
  | value (v : Value)
  | veto (r : Reason)

/-- What a request gives at a key (7.2): a value, or a number of rows. -/
inductive Given where
  | value (v : Value)
  | rows (n : Nat)

abbrev Request := Key → Option Given

/-- The rows of a parameter of an instance (7.8). Their positions start at one. -/
def Instance.rows (i : Instance) (label definition n : Nat) : List Thunk :=
  (List.range n).map fun j => .ready (.instance (.row i label (j + 1) definition))

/-! ## Primitives (8.2) -/

/-- The most bits of a numerator or a denominator. -/
def bits : Nat := 32768

def Fits (q : ℚ) : Prop := q.num.natAbs < 2 ^ bits ∧ q.den < 2 ^ bits

/-- An amount of a kind. -/
def amount : Amount → ℚ → Value
  | .number, q => .number q
  | .ratio, q => .ratio q

open Classical in
/-- An amount within the limit, or the veto beyond it. -/
noncomputable def exact (kind : Amount) (q : ℚ) : Outcome :=
  if Fits q then .value (amount kind q) else .veto (.computation .beyondExact)

/-- A quotient, or the veto of a zero divisor. -/
noncomputable def divided (kind : Amount) (q divisor : ℚ) : Outcome :=
  if divisor = 0 then .veto (.computation .divisionByZero) else exact kind q

/-- A whole multiple of a step, or the veto of a step that is not greater than zero. -/
noncomputable def stepped (kind : Amount) (round : ℚ → Int) (q step : ℚ) : Outcome :=
  if 0 < step then exact kind (round (q / step) * step) else .veto (.computation .stepNotPositive)

/-- The nearest integer, an exact half away from zero. -/
def nearest (q : ℚ) : Int := if 0 ≤ q then ⌊q + 1 / 2⌋ else ⌈q - 1 / 2⌉

def holds (b : Prop) [Decidable b] : Outcome := .value (.boolean (decide b))

open Classical in
/-- The first elements, so many as a whole number of at least zero says (7.10). -/
noncomputable def first (ls : List Thunk) (q : ℚ) : Outcome :=
  if ∃ n : ℕ, q = n then .value (.list (ls.take q.num.toNat))
  else .veto (.computation .countNotWhole)

/-- The operators on two amounts of one kind. -/
noncomputable def arithmetic (kind : Amount) : Operator → ℚ → ℚ → Option Outcome
  | .add, a, b => some (exact kind (a + b))
  | .subtract, a, b => some (exact kind (a - b))
  | .modulo, a, b => some (divided kind (a - b * ⌊a / b⌋) b)
  | .round, a, b => some (stepped kind nearest a b)
  | .floor, a, b => some (stepped kind Int.floor a b)
  | .ceiling, a, b => some (stepped kind Int.ceil a b)
  | .less, a, b => some (holds (a < b))
  | .atMost, a, b => some (holds (a ≤ b))
  | .greater, a, b => some (holds (b < a))
  | .atLeast, a, b => some (holds (b ≤ a))
  | .is, a, b => some (holds (a = b))
  | _, _, _ => none

/-- The operators on one amount. -/
noncomputable def single (kind : Amount) : Operator → ℚ → Option Outcome
  | .absolute, a => some (.value (amount kind |a|))
  | .round, a => some (stepped kind nearest a 1)
  | .floor, a => some (stepped kind Int.floor a 1)
  | .ceiling, a => some (stepped kind Int.ceil a 1)
  | _, _ => none

/-- A primitive applied to values; none where it has no meaning. A product keeps the kind of the
factor that is not a ratio, and a quotient that of its numerator. -/
noncomputable def apply : Operator → List Value → Option Outcome
  | .multiply, [.number a, .number b] => some (exact .number (a * b))
  | .multiply, [.number a, .ratio b] => some (exact .number (a * b))
  | .multiply, [.ratio a, .number b] => some (exact .number (a * b))
  | .multiply, [.ratio a, .ratio b] => some (exact .ratio (a * b))
  | .divide, [.number a, .number b] => some (divided .number (a / b) b)
  | .divide, [.number a, .ratio b] => some (divided .number (a / b) b)
  | .divide, [.ratio a, .number b] => some (divided .ratio (a / b) b)
  | .divide, [.ratio a, .ratio b] => some (divided .ratio (a / b) b)
  | .toNumber, [.ratio a] => some (.value (.number a))
  | .toRatio, [.number a] => some (.value (.ratio a))
  | .is, [.boolean a, .boolean b] => some (holds (a = b))
  | .not, [.boolean b] => some (.value (.boolean !b))
  | .append, [.list a, .list b] => some (.value (.list (a ++ b)))
  | .top, [.list ls, .number q] => some (first ls q)
  | op, [.number a, .number b] => arithmetic .number op a b
  | op, [.ratio a, .ratio b] => arithmetic .ratio op a b
  | op, [.number a] => single .number op a
  | op, [.ratio a] => single .ratio op a
  | _, _ => none

/-- The order of two keys of a sort, where they have one (8.1). -/
def order : Value → Value → Option Ordering
  | .number a, .number b => some (compare a b)
  | .ratio a, .ratio b => some (compare a b)
  | _, _ => none

/-- 7.10: an element among sorted ones, after those with an equal key. -/
def insert (descending : Bool) (x : Value × Thunk) : List (Value × Thunk) → List (Value × Thunk)
  | [] => [x]
  | y :: ys =>
    if order x.1 y.1 = some (if descending then .gt else .lt) then x :: y :: ys
    else y :: insert descending x ys

open Classical in
/-- 7.10: the elements sorted by their keys, those with equal keys in their order. -/
noncomputable def sorted (descending : Bool) (ls : List Thunk) (keys : List Value) : Outcome :=
  if ∃ a ∈ keys, ∃ b ∈ keys, order a b = none then .veto (.computation .noOrdering)
  else .value (.list (((keys.zip ls).foldl (fun s x => insert descending x s) []).map (·.2)))

/-- 7.10: the elements whose condition is true. -/
def kept (ls : List Thunk) : List Value → List Thunk
  | [] => []
  | .boolean true :: vs => ls.take 1 ++ kept (ls.drop 1) vs
  | _ :: vs => kept (ls.drop 1) vs

/-- 7.10: a left fold of a primitive. -/
noncomputable def fold (op : Operator) : Value → List Value → Option Outcome
  | a, [] => some (.value a)
  | a, v :: vs => match apply op [a, v] with
    | some (.value b) => fold op b vs
    | o => o

/-- 7.10: what an operator on lists is of the values of its bodies, when it is strict in them. -/
noncomputable def collect (op : ListOperator) (ls : List Thunk) (vs : List Value) :
    Option Outcome :=
  match op with
  | .filter => some (.value (.list (kept ls vs)))
  | .sort descending => some (sorted descending ls vs)
  | .sum kind => fold .add (amount kind 0) vs
  | .product kind => if vs = [] then some (.veto (.computation .listEmpty)) else
      fold .multiply (amount kind 1) vs
  | _ => none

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
def ofData (key : Key) (message : Nat) : Reason := .invalidData key message

/-- The reason of a predicate that any other value refuses. -/
def ofComputation (message : Nat) : Reason := .computation (.program message)

/-! ## Evaluation (7) -/

variable (P : Program) (σ : Request)

mutual

/-- In the frame, the term has the outcome. -/
inductive Evaluates : Frame → Term → Outcome → Prop
  | boolean {Φ b} : Evaluates Φ (.boolean b) (.value (.boolean b))
  | number {Φ q} : Evaluates Φ (.number q) (.value (.number q))
  | ratio {Φ q} : Evaluates Φ (.ratio q) (.value (.ratio q))
  | binder {Φ k ℓ o} : Φ.bound[k]? = some ℓ → Forces ℓ o → Evaluates Φ (.binder k) o
  /-- 7.8: a parameter has the outcome of what gives it, refined. -/
  | parameter {Φ i D x p refusal o o'} : Φ.inst = some i → P.definitionOf i = some D →
      D.parameters[x]? = some p → Gives i x p refusal o →
      Refines i refusal p.predicates o o' → Evaluates Φ (.parameter x) o'
  | result {Φ i D r q o} : Φ.inst = some i → P.definitionOf i = some D → D.results[r]? = some q →
      Evaluates i.frame q.body o → Evaluates Φ (.result r) o
  | primitive {Φ op es os o} : Walks (es.map fun e => (Φ, e)) os → Strict (apply op) os o →
      Evaluates Φ (.primitive op es) o
  | junction {Φ β es os o} : Joins β (es.map fun e => (Φ, e)) os → Junction β os o →
      Evaluates Φ (.junction β es) o
  | choose {Φ d bs o} : Chooses Φ bs.reverse d o → Evaluates Φ (.choose d bs) o
  | user {Φ m} : Evaluates Φ (.veto .user m) (.veto (.user m))
  | computation {Φ m} : Evaluates Φ (.veto .computation m) (.veto (.computation (.program m)))
  | isValue {Φ e v} : Evaluates Φ e (.value v) → Evaluates Φ (.isVeto e) (.value (.boolean false))
  | isVeto {Φ e r} : Evaluates Φ e (.veto r) → Evaluates Φ (.isVeto e) (.value (.boolean true))
  | self {Φ i} : Φ.inst = some i → Evaluates Φ .self (.value (.instance i))
  /-- 7.9: a field of an instance, in its instance frame. -/
  | project {Φ e label i D t o} : Evaluates Φ e (.value (.instance i)) →
      P.definitionOf i = some D → D.field label = some t → Evaluates i.frame t o →
      Evaluates Φ (.project e label) o
  | noInstance {Φ e label r} : Evaluates Φ e (.veto r) → Evaluates Φ (.project e label) (.veto r)
  /-- 7.9: an application is an instance, whatever its arguments are. -/
  | apply {Φ f n arguments providers} : Evaluates Φ (.apply f n arguments providers)
      (.value (.instance (.applied Φ f n arguments providers)))
  /-- 5.4: the nearest binding. -/
  | implicit {Φ Φ' g t o} : Φ.binding P g = some (Φ', t) → Evaluates Φ' t o →
      Evaluates Φ (.implicit g) o
  /-- 7.2: the root binding. -/
  | rootBinding {Φ g t o} : Φ.binding P g = none → P.implicits[g]? = some t →
      Evaluates .root t o → Evaluates Φ (.implicit g) o
  /-- 7.10: the elements are not evaluated. -/
  | list {Φ es} : Evaluates Φ (.list es) (.value (.list (es.map fun e => .term Φ e)))
  /-- 7.10: without its list, an operator has no value. -/
  | noList {Φ op e b r} : Evaluates Φ e (.veto r) → Evaluates Φ (.each op e b) (.veto r)
  /-- 7.10: no element is evaluated. -/
  | map {Φ e b ls} : Evaluates Φ e (.value (.list ls)) →
      Evaluates Φ (.each .map e b) (.value (.list (ls.map fun ℓ => .term (Φ.extend ℓ) b)))
  /-- 7.10: an operator that is strict in its bodies. -/
  | collect {Φ op e b ls os o} : op = .filter ∨ (∃ d, op = .sort d) ∨ (∃ k, op = .sum k) ∨
        (∃ k, op = .product k) →
      Evaluates Φ e (.value (.list ls)) → Walks (ls.map fun ℓ => (Φ.extend ℓ, b)) os →
      Strict (collect op ls) os o → Evaluates Φ (.each op e b) o
  | find {Φ e b ls o} : Evaluates Φ e (.value (.list ls)) →
      Finds (ls.map fun ℓ => (Φ.extend ℓ, b, ℓ)) o → Evaluates Φ (.each .find e b) o
  /-- 7.5: `any` and `all`. -/
  | quantifier {Φ β e b ls os o} : Evaluates Φ e (.value (.list ls)) →
      Joins β (ls.map fun ℓ => (Φ.extend ℓ, b)) os → Junction β os o →
      Evaluates Φ (.each (.junction β) e b) o
  | noEnd {Φ last e r} : Evaluates Φ e (.veto r) → Evaluates Φ (.end last e) (.veto r)
  | end {Φ last e ls ℓ o} : Evaluates Φ e (.value (.list ls)) →
      (if last then ls.getLast? else ls.head?) = some ℓ → Forces ℓ o → Evaluates Φ (.end last e) o
  | empty {Φ last e} : Evaluates Φ e (.value (.list [])) →
      Evaluates Φ (.end last e) (.veto (.computation .listEmpty))

/-- 7.1: a thunk has the outcome. -/
inductive Forces : Thunk → Outcome → Prop
  | ready {v} : Forces (.ready v) (.value v)
  | term {Φ t o} : Evaluates Φ t o → Forces (.term Φ t) o

/-- 7.10: the first element whose condition is true. -/
inductive Finds : List (Frame × Term × Thunk) → Outcome → Prop
  | nowhere : Finds [] (.veto (.computation .noMatch))
  | here {Φ c ℓ es o} : Evaluates Φ c (.value (.boolean true)) → Forces ℓ o →
      Finds ((Φ, c, ℓ) :: es) o
  | later {Φ c ℓ es o} : Evaluates Φ c (.value (.boolean false)) → Finds es o →
      Finds ((Φ, c, ℓ) :: es) o
  | stops {Φ c ℓ es r} : Evaluates Φ c (.veto r) → Finds ((Φ, c, ℓ) :: es) (.veto r)

/-- 7.8: what gives a parameter of an instance its outcome, before its predicates, and the reason of
a predicate that refuses it. -/
inductive Gives : Instance → Nat → Parameter → (Nat → Reason) → Outcome → Prop
  /-- An argument. -/
  | argument {i x p caller t o} : i.argument x = some (caller, t) → Evaluates caller t o →
      Gives i x p ofComputation o
  /-- The request. -/
  | request {i x p v} : i.argument x = none → σ (i.path ++ [.label p.label]) = some (.value v) →
      Gives i x p (ofData (i.path ++ [.label p.label])) (.value v)
  /-- The rows of the request. -/
  | rows {i x p n d} : i.argument x = none → σ (i.path ++ [.label p.label]) = some (.rows n) →
      p.rows = some d →
      Gives i x p (ofData (i.path ++ [.label p.label])) (.value (.list (i.rows p.label d n)))
  /-- The default. -/
  | default {i x p t o} : i.argument x = none → σ (i.path ++ [.label p.label]) = none →
      p.default = some t → Evaluates i.frame t o → Gives i x p ofComputation o
  /-- Nothing, for a list. -/
  | noElements {i x p} : i.argument x = none → σ (i.path ++ [.label p.label]) = none →
      p.default = none → p.list = true → Gives i x p ofComputation (.value (.list []))
  /-- Nothing. -/
  | nothing {i x p} : i.argument x = none → σ (i.path ++ [.label p.label]) = none →
      p.default = none → p.list = false →
      Gives i x p ofComputation (.veto (.missing {i.path ++ [.label p.label]}))

/-- 7.8: an outcome, refined by predicates. -/
inductive Refines : Instance → (Nat → Reason) → List Predicate → Outcome → Outcome → Prop
  | veto {i f cs r} : Refines i f cs (.veto r) (.veto r)
  | value {i f cs v os o} : Checks i f v cs os → Strict (fun _ => some (.value v)) os o →
      Refines i f cs (.value v) o

/-- 7.8: the checks of a value that its predicates demand, as a strict operator demands them. -/
inductive Checks : Instance → (Nat → Reason) → Value → List Predicate → List Outcome → Prop
  | all {i f v} : Checks i f v [] []
  | fails {i f v c cs o r} : Evaluates (.mk i [.ready v]) c.condition o →
      check f c.message o = .veto r → r.Hard → Checks i f v (c :: cs) [.veto r]
  | holds {i f v c cs o w os} : Evaluates (.mk i [.ready v]) c.condition o →
      check f c.message o = .value w → Checks i f v cs os →
      Checks i f v (c :: cs) (.value w :: os)
  | waits {i f v c cs o K os} : Evaluates (.mk i [.ready v]) c.condition o →
      check f c.message o = .veto (.missing K) → Checks i f v cs os →
      Checks i f v (c :: cs) (.veto (.missing K) :: os)

/-- 7.4: the outcomes that a strict operator demands of terms, each in its frame, up to the first
veto that is not for missing data. -/
inductive Walks : List (Frame × Term) → List Outcome → Prop
  | done : Walks [] []
  | hard {Φ e es r} : Evaluates Φ e (.veto r) → r.Hard → Walks ((Φ, e) :: es) [.veto r]
  | goes {Φ e es v os} : Evaluates Φ e (.value v) → Walks es os →
      Walks ((Φ, e) :: es) (.value v :: os)
  | lacks {Φ e es K os} : Evaluates Φ e (.veto (.missing K)) → Walks es os →
      Walks ((Φ, e) :: es) (.veto (.missing K) :: os)

/-- 7.5: the outcomes that `and` or `or` demands of terms, each in its frame, up to the first that
absorbs. -/
inductive Joins : Bool → List (Frame × Term) → List Outcome → Prop
  | ended {β} : Joins β [] []
  | absorbs {β Φ e es} : Evaluates Φ e (.value (.boolean β)) →
      Joins β ((Φ, e) :: es) [.value (.boolean β)]
  | passes {β Φ e es os} : Evaluates Φ e (.value (.boolean !β)) → Joins β es os →
      Joins β ((Φ, e) :: es) (.value (.boolean !β) :: os)
  | vetoed {β Φ e es r os} : Evaluates Φ e (.veto r) → Joins β es os →
      Joins β ((Φ, e) :: es) (.veto r :: os)

/-- 7.6: a choice among branches, the first of these that is true, or a default. -/
inductive Chooses : Frame → List (Term × Term) → Term → Outcome → Prop
  | otherwise {Φ d o} : Evaluates Φ d o → Chooses Φ [] d o
  | yes {Φ c b bs d o} : Evaluates Φ c (.value (.boolean true)) → Evaluates Φ b o →
      Chooses Φ ((c, b) :: bs) d o
  | no {Φ c b bs d o} : Evaluates Φ c (.value (.boolean false)) → Chooses Φ bs d o →
      Chooses Φ ((c, b) :: bs) d o
  | refused {Φ c b bs d r} : Evaluates Φ c (.veto r) → Chooses Φ ((c, b) :: bs) d (.veto r)

end

end Lemma.Meaning
