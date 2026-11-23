/-!
# Syntax and values of the core (`CORE.md` sections 3 and 5)

Terms mirror `core/src/term.rs`; values, thunks, instances and frames mirror
`core/src/value.rs` and `core/src/eval.rs`. A value never contains an analysis:
an instance or a list element is a thunk, a term with the frame that evaluates
it, so a value is the same object under a request and under any extension of it.

Scalars (numbers, ratios, text, dates, times, ranges) are an abstract type `S`:
the theorems hold for every implementation of the primitives (`CORE.md` 8).
Booleans are concrete, because conditions branch on them.

Measures (`CORE.md` 3.3) carry their owner: `Value.meas q F u w` is the base magnitude
`q`, family `F`, display unit `u` and the instance `w` whose scales size it. Scales are
read lazily, in the owner's frame (`measLit`, `conv`); measure arithmetic applies the
primitives to base magnitudes and describes its result (`mop`, `mfold`, `MRes`).

Ranges of numbers, ratios, dates and times are scalars of `S`, built and read by the
primitives. A range of measures is the value `Value.mrange lo hi`: its ends are measures,
each with its own unit and owner, as `Value::Range` of `core/src/value.rs`. Measure
operations build one (`MRes.range`), read an end (`MRes.bound`) or test membership
(`MRes.member`); its type is `Ty.mrange`.
-/

namespace LemmaCore

/-- A request key: the path of an open parameter (`CORE.md` 7.2), one segment per element. -/
abbrev Key := List String

/-- `Op` of `core/src/term.rs`, with rounding (`Term::Round`) as an operator over the
operand and its optional step. -/
inductive Op where
  | add | sub | mul | div | gt | lt | ge | le | is | isNot | not | pow | mod | abs
  | toRatio | rangeOf | inRange | lower | upper | toNumber
  | round | floor | ceil
  /-- The span of a date range as a base magnitude of a duration family (seconds) or a
  calendar family (months) (`CORE.md` 7.11). -/
  | spanDuration | spanCalendar
  deriving DecidableEq

inductive FoldKind where
  | sum | avg | product | min | max | count | any | all
  deriving DecidableEq

inductive Lit (S : Type) where
  | bool (b : Bool)
  | scalar (s : S)

/-- How a measure literal, or a product into a family, finds the instance whose scales
size it: none (a static family), the frame's instance, the instance a term evaluates to,
or the instance whose parameter the literal binds (`CORE.md` 6.3). -/
inductive OwnKind where
  | static | self | term | callee
  deriving DecidableEq

/-- What a measure operation returns (`CORE.md` 4.2, 7.10): not a measure (`plain`), the
family, unit and owner of operand `k` (`keep`), the operands' family without an owner in
literal unit `u` (`loose`, origin `several`), a fresh value of family `F` in unit `u`
sized by `own` (`fresh`, a product or power into a named family), a range of the two
operands (`range`), the lower or upper end of a range operand (`bound`), or whether the
first operand lies in the range operand (`member`). -/
inductive MRes where
  | plain
  | keep (k : Nat)
  | loose (u : Nat)
  | fresh (F u : Nat) (own : OwnKind)
  | range
  | bound (upper : Bool)
  | member
  deriving DecidableEq

inductive Term (S : Type) where
  | lit (l : Lit S)
  | veto (message : Option String)
  | param (def_ index : Nat)
  | result (def_ index : Nat)
  | bound (binder : Nat)
  | implicit (id : Nat)
  | project (record : Term S) (field : String)
  /-- Application; `name` is the path segment of the instance. `provides` binds implicit
  parameters for this instance and everything below it, evaluated in the caller's frame. -/
  | apply (def_ : Nat) (name : String) (args : List (Nat × Term S)) (provides : List (Nat × Term S))
  /-- `find(versions(n), key).version`: the candidate whose version starts last at or
  before `key`; `none` is the beginning of time. -/
  | select (key : Term S) (candidates : List (Option S × Term S))
  | rows (def_ index : Nat)
  | op (op : Op) (operands : List (Term S))
  | and (operands : List (Term S))
  | or (operands : List (Term S))
  /-- Default, then branches in source order; the last matching branch wins. -/
  | choose (default : Term S) (branches : List (Term S × Term S))
  | isVeto (operand : Term S)
  | listLit (elements : List (Term S))
  | emptyList
  | map (list : Term S) (binder : Nat) (body : Term S)
  /-- `zero` is the value of an empty `sum`, which the static semantics derives from the
  element type (`core/src/eval.rs` reads it from the term's type). -/
  | fold (kind : FoldKind) (list : Term S) (binder : Nat) (body : Term S) (zero : Option S)
  | filter (list : Term S) (binder : Nat) (body : Term S)
  | first (list : Term S)
  | last (list : Term S)
  | sort (list : Term S) (binder : Nat) (body : Term S) (descending : Bool)
  | top (list : Term S) (count : Term S)
  | find (list : Term S) (binder : Nat) (body : Term S)
  | append (left right : Term S)
  /-- The measure literal `n u` of family `F`, sized by its owner (`OwnKind`);
  `owner` is the owner's term for `OwnKind.term`. -/
  | measLit (n : S) (F u : Nat) (own : OwnKind) (owner : Option (Term S))
  /-- `e as u` of family `F`, or `e in u` when `toNum`. -/
  | conv (operand : Term S) (F u : Nat) (toNum : Bool)
  /-- A primitive on measure operands, applied to their base magnitudes; `owner` is the
  owner's term of a `fresh` result sized by a term. -/
  | mop (op : Op) (operands : List (Term S)) (res : MRes) (owner : Option (Term S))
  /-- A fold over measures: `sum`, `avg`, `min` or `max`; `zero` is the literal of an
  empty sum. -/
  | mfold (kind : FoldKind) (list : Term S) (binder : Nat) (body : Term S) (res : MRes)
      (zero : Option (Term S))

inductive Pred (S : Type) where
  | minimum (bound : Term S)
  | maximum (bound : Term S)
  | options (values : List (Term S))

/-- How an unprovided parameter without a default reads: a scalar is missing, a list is
empty, and a list of instances of `def_` reads its rows. -/
inductive ParamKind where
  | scalar
  | list
  | rows (def_ : Nat)

/-- Static types (`CORE.md` 4.1). `K` is an abstract type of scalar kinds (numbers,
ratios, text, dates, ...), as `S` is of scalars. `inst defs` is the type of an instance
of one of `defs`: an application of `d` has a type `inst ds` with `d ∈ ds`, and a
version selection the type `inst` of all its candidates' definitions. -/
inductive Ty (K : Type) where
  | bool
  | scalar (k : K)
  | list (t : Ty K)
  | inst (defs : List Nat)
  /-- A measure of family `F`; `sized` when every value has an owner or `F` is static. -/
  | measure (F : Nat) (sized : Bool)
  /-- A range of measures of family `F`; `sized` when both ends are. Ranges are not
  ordered and take no primitive (`isBase` is false). -/
  | mrange (F : Nat) (sized : Bool)

namespace Ty
variable {K : Type}

/-- The types primitive operators take and return. -/
def isBase : Ty K → Bool
  | .bool => true
  | .scalar _ => true
  | _ => false
end Ty

structure ParamDecl (S K : Type) where
  name : String
  kind : ParamKind
  ty : Ty K
  default : Option (Term S)
  preds : List (Pred S)
  /-- For a measure of a family another definition owns: the term of this definition's
  scope whose instance sizes a request value (`CORE.md` 6.3). -/
  origin : Option (Term S) := none

structure ResultDecl (S K : Type) where
  name : String
  ty : Ty K
  body : Term S

structure Def (S K : Type) where
  name : String
  params : List (ParamDecl S K)
  results : List (ResultDecl S K)
  providers : List (Nat × Term S)

inductive RootBinding (S : Type) where
  | now
  | effective
  | global (term : Term S)

/-- The scale of a unit: a literal, or a term of the family's owner definition. -/
inductive Scale (S : Type) where
  | lit (s : S)
  | term (t : Term S)

/-- A measure family: its owner definition and its units' scales. -/
structure Family (S : Type) where
  owner : Nat
  units : List (Scale S)

/-- `implicits` holds, per implicit parameter, its root binding and its type. -/
structure Program (S K : Type) where
  defs : List (Def S K)
  implicits : List (RootBinding S × Ty K)
  binders : List String
  families : List (Family S) := []

/-! ## Values -/

inductive Reason where
  | missing (keys : List Key)
  | computation
  | invalidData (key : Key)
  | user (message : Option String)
  /-- A request value whose shape does not fit its parameter's type. The Rust request
  layer rejects such a request before evaluation (`CORE.md` 7.2); the model reads it as
  this veto, so that type soundness covers every request. -/
  | badRequest (key : Key)
  /-- Evaluation ran out of fuel. Theorem 2 (termination) is that an accepted program
  needs only finitely much; type soundness holds for every fuel. -/
  | outOfFuel
  /-- An impossible state: `panic!("BUG: …")` in `core/src/eval.rs`. Type soundness
  states that an accepted program never reaches it. -/
  | bug

mutual
  inductive Value (S : Type) where
    | bool (b : Bool)
    | scalar (s : S)
    | list (elements : List (Lazy S))
    | inst (i : Inst S)
    /-- Base magnitude `q`, family `F`, display unit `u`, owner `w`. -/
    | meas (q : S) (F u : Nat) (w : Option (Inst S))
    /-- A range of measures: its ends, each a measure with its own unit and owner. -/
    | mrange (lo hi : Value S)

  inductive Outcome (S : Type) where
    | val (v : Value S)
    | veto (reason : Reason)

  /-- `Thunk` of `core/src/value.rs`: a list element or an implicit binding, evaluated by need. -/
  inductive Lazy (S : Type) where
    | ready (outcome : Outcome S)
    | eval (frame : Frame S) (term : Term S)
    /-- A global bound at the root (`RootBinding::Global`), evaluated in the root's
    provider frame. The root frame is rebuilt from the request rather than stored,
    because it contains this binding. -/
    | global (term : Term S)

  /-- An instance: its definition, its path, the arguments it was applied to (terms of
  the caller's frame) and the implicit bindings of its caller. -/
  inductive Inst (S : Type) where
    | mk (def_ : Nat) (path : Key) (args : List (Nat × Lazy S)) (outer : List (Nat × Lazy S))

  /-- A frame: the instance it belongs to, its implicit bindings, the list elements bound
  by enclosing list operators, and its path. -/
  inductive Frame (S : Type) where
    | mk (owner : Inst S) (env : List (Nat × Lazy S)) (binders : List (Nat × Lazy S)) (path : Key)
end

namespace Inst
variable {S : Type}
def def_ : Inst S → Nat | .mk d _ _ _ => d
def path : Inst S → Key | .mk _ p _ _ => p
def args : Inst S → List (Nat × Lazy S) | .mk _ _ a _ => a
def outer : Inst S → List (Nat × Lazy S) | .mk _ _ _ o => o
end Inst

namespace Frame
variable {S : Type}
def inst : Frame S → Inst S | .mk i _ _ _ => i
def env : Frame S → List (Nat × Lazy S) | .mk _ e _ _ => e
def binders : Frame S → List (Nat × Lazy S) | .mk _ _ b _ => b
def path : Frame S → Key | .mk _ _ _ p => p
end Frame

/-- A request value: a scalar or boolean for a parameter, or the number of rows of an
instance list (`RequestValue` of `core/src/eval.rs`). -/
inductive ReqVal (S : Type) where
  | value (v : Value S)
  | rows (count : Nat)
  /-- A measure: magnitude `n` in unit `u`, sized when its parameter is read. -/
  | measure (n : S) (u : Nat)
  /-- A range of measures: magnitude `nlo` in unit `ulo` to `nhi` in unit `uhi`, sized
  when its parameter is read. -/
  | mrange (nlo : S) (ulo : Nat) (nhi : S) (uhi : Nat)

/-- A request: the value of each provided key. -/
abbrev Request (S : Type) := Key → Option (ReqVal S)

/-- What a primitive returns. `bug` is a primitive applied outside its type, which the
static semantics excludes. -/
inductive PrimOut (S : Type) where
  | ok (v : Value S)
  | computation
  | bug

/-- The primitive interface (`CORE.md` 8). -/
structure Prim (S K : Type) where
  apply : Op → List (Value S) → PrimOut S
  /-- `none`: the values are not comparable. -/
  compare : Value S → Value S → Option Ordering
  equal : Value S → Value S → Option Bool
  /-- Places a date or time without a zone in a zone (offset in minutes); a date or
  time with a zone, and other scalars, unchanged. -/
  place : S → Int → S
  ofNat : Nat → S
  /-- A whole number of at least zero. -/
  toNat : S → Option Nat
  /-- Whether a scalar is of a kind: decides the scalar typing of values. -/
  fits : S → K → Bool
  /-- Arithmetic on base magnitudes and scales; `none` is a computation veto. -/
  addS : S → S → Option S
  mulS : S → S → Option S
  divS : S → S → Option S
  /-- A scale is usable: greater than zero. -/
  pos : S → Bool
  /-- A scalar is a number: a request magnitude must be. -/
  number : S → Bool

/-- A unit's scale is the literal 1 (`CORE.md` 7.10). -/
def Scale.isOne {S K : Type} (pr : Prim S K) : Scale S → Bool
  | .lit s => pr.equal (.scalar s) (.scalar (pr.ofNat 1)) == some true
  | .term _ => false

/-- A unit's scale is a literal. -/
def Scale.isLit {S : Type} : Scale S → Bool
  | .lit _ => true
  | .term _ => false

/-- The fallback unit of a family (`CORE.md` 7.10): the first unit whose scale is the literal
1, else the first unit with a literal scale, else the first unit. An empty sum of the
family's measures is its zero literal in this unit. -/
def Family.fallback {S K : Type} (pr : Prim S K) (fam : Family S) : Nat :=
  match fam.units.findIdx? (Scale.isOne pr) with
  | some u => u
  | none => match fam.units.findIdx? Scale.isLit with
    | some u => u
    | none => 0

/-- `compare` is a total preorder on the values it compares: `sort`, `min` and `max`
rely on it (`CORE.md` 3.4, 8). For dates, this holds because every date is compared
as an instant. -/
structure Prim.Ordered {S K : Type} (pr : Prim S K) : Prop where
  swap : ∀ a b, pr.compare b a = (pr.compare a b).map Ordering.swap
  trans : ∀ a b c, pr.compare a b ≠ some .gt → pr.compare b c ≠ some .gt →
    (pr.compare a c).isSome → pr.compare a c ≠ some .gt

/-- The request's fixed inputs besides its data. -/
structure Ctx (S : Type) where
  root : Nat
  /-- The zone of the effective date, UTC when it has none: every date written without
  a zone is placed in it (`CORE.md` 3.4). -/
  zone : Int
  now : S
  effective : S

/-! ## Analyses (`CORE.md` 10) -/

namespace Reason
def isMissing : Reason → Bool
  | .missing _ => true
  | _ => false

def keys : Reason → List Key
  | .missing keys => keys
  | _ => []
end Reason

namespace Outcome
variable {S : Type}

def isVal : Outcome S → Bool
  | .val _ => true
  | .veto _ => false

/-- A veto whose reason is not missing data. -/
def definitive : Outcome S → Bool
  | .veto r => !r.isMissing
  | .val _ => false

def isBool (b : Bool) : Outcome S → Bool
  | .val (.bool v) => v == b
  | _ => false

theorem not_isVal_of_definitive {o : Outcome S} (h : o.definitive = true) : o.isVal = false := by
  cases o <;> simp_all [definitive, isVal]

theorem isVal_of_isBool {b : Bool} {o : Outcome S} (h : o.isBool b = true) : o.isVal = true := by
  cases o with
  | val v => simp [isVal]
  | veto r => simp [isBool] at h

end Outcome

/-- The outcome of a term with its open keys, its asked keys, and `dflt`: the keys whose
absence evaluation read as a default. `dflt` is ghost state for theorem 7, which is
stated for extensions that leave defaulted keys unprovided; `core/src/eval.rs` has no
counterpart. -/
structure Analysis (S : Type) where
  outcome : Outcome S
  opn : List Key
  ask : List Key
  dflt : List Key

namespace Analysis
variable {S : Type}

def canYield (a : Analysis S) : Bool := a.outcome.isVal || !a.ask.isEmpty

def askOrOpen (a : Analysis S) : List Key := if a.outcome.isVal then a.opn else a.ask

def settledDefinitive (a : Analysis S) : Bool := a.outcome.definitive && a.opn.isEmpty

end Analysis

/-- `Analysis::new`: a value asks for nothing (`CORE.md` 10.3). -/
def mk {S : Type} (o : Outcome S) (opn ask dflt : List Key) : Analysis S :=
  { outcome := o, opn := opn, ask := if o.isVal then [] else ask, dflt := dflt }

def bugA {S : Type} : Analysis S := mk (.veto .bug) [] [] []

def settled {S : Type} (v : Value S) : Analysis S := mk (.val v) [] [] []

end LemmaCore
