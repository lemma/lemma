module
public import Specification.Ir.UnitScale
public import Specification.Ir.Plan

/-! The shape of request values and the pure parts of the rules. What a
place reads and gives is in `Steps.lean`. -/

@[expose] public section

namespace Lemma.Ir

/-! ## The shape of a request value -/

/-- The measure of the units of a request value, as a dimension. -/
noncomputable def Program.factorsDim (P : Program) (fs : List (Key × Nat × Nat × Int)) : Dimension :=
  (fs.map fun f => f.2.2.2 • P.dim f.2.1).sum

/-- The member `l` of the instance at a site is bound by the application that makes it. -/
def Evidence.Sealed (ev : Evidence) (p : Key) (l : Nat) : Prop :=
  ∃ q d n f args, p = q ++ [.application n] ∧ ev.site q = some d ∧
    (∃ o, ev.application d n = some (o, .apply f n args)) ∧ l ∈ args.map Prod.fst

/-- A path names only instances that the request makes: every row `j` it passes through is of a
list for which the request gives at least `j` rows, and `j` is a position, at least 1. -/
def Ctx.PathMade (c : Ctx) (q : Key) : Prop :=
  ∀ q' l j rest, q = q' ++ [.label l, .position j] ++ rest →
    ∃ n, c.req (q' ++ [.label l]) = some (.rows n) ∧ 1 ≤ j ∧ j ≤ n

/-- A path that passes through a row of a list that the request does not give, which may yet be
given: the first row it passes through, `j` of `L` in the instance at `q'`, is of a member with a
`given` and no fallback that no application binds, and the request has no key for it. Every
row before is one that the request makes. -/
def Ctx.PathPending (c : Ctx) (q : Key) : Prop :=
  ∃ q' l j rest d D m, q = q' ++ [.label l, .position j] ++ rest ∧ c.PathMade q' ∧
    c.req (q' ++ [.label l]) = none ∧ c.evidence.site q' = some d ∧
    c.prog.definitions[d]? = some D ∧ D.member l = some m ∧ m.expr = .given l none ∧
    ¬ c.evidence.Sealed q' l

/-- A request value has the shape of the type of the member `l` of the definition `d`. The
units it names are units of tables at instance sites, each of a rank lower than that of the `given`
of the member, so that a request cannot make a member read a unit that reads the member. Whether the
path of an instance is made by the request is not part of the shape of a value: it is read where the
value is, one amount at a time (`PathsReadW.wrong`), so that what a range or a list holds besides
the amount keeps its own outcome. -/
inductive Shape (c : Ctx) (d l : Nat) : Ty → ReqVal → Prop where
  | boolean {b : Bool} : Shape c d l (.elem .boolean) (.bool b)
  | number {q : ℚ} (h : Fits q) : Shape c d l (.elem .number) (.num q)
  | text {s : List Nat} (h : s.length < 2 ^ bits)
      (hs : ∀ x ∈ s, x < 0xD800 ∨ (0xDFFF < x ∧ x < 0x110000)) :
      Shape c d l (.elem .text) (.text s)
  /-- An amount of a dimension: every unit it names exists, ranks lower than the member, and is at
  a path of instances. The paths themselves are read in `ReadsSup`, where an amount that names a row
  that no request can make is the violation `shape` of the amount. -/
  | amount {n : ℚ} {fs : List (Key × Nat × Nat × Int)} {dim : Dimension} (h : Fits n)
      (hf : fs ≠ [])
      (hu : ∀ f ∈ fs, ∃ dd e, c.evidence.site f.1 = some dd ∧
        (c.prog.definitions[dd]?).bind (·.size f.2.1 f.2.2.1) = some e ∧
        c.evidence.unit dd f.2.1 f.2.2.1 < c.evidence.member d l)
      (hd : c.prog.factorsDim fs = dim) :
      Shape c d l (.elem (.measure (.dimension dim))) (.amount n fs)
  /-- A ratio is supplied as an amount of one of its units. -/
  | ratio {n : ℚ} {u : RatioUnit} (h : Fits n) :
      Shape c d l (.elem (.measure .ratio)) (.ratio n u)
  | range {r : RangeOf} {a b : ReqVal} (ha : Shape c d l (.elem r.elem) a)
      (hb : Shape c d l (.elem r.elem) b) : Shape c d l (.elem (.range r)) (.range a b)
  | list {e : Elem} {items : List ReqVal} (he : e.NoInstance)
      (hi : ∀ x ∈ items, Shape c d l (.elem e) x) : Shape c d l (.list e) (.list items)
  | rowsInst {dd : Nat} {n : Nat} : Shape c d l (.list (.inst {dd})) (.rows n)
  | rowsRow {dd : Nat} {n : Nat} : Shape c d l (.list (.row dd)) (.rows n)

/-! ## Pure parts of the rules -/

/-- What a primitive gives, as an outcome in a frame. -/
noncomputable def primOut (c : Ctx) (Φ : Frame) (op : Op) (vs : List Value) : Option Outcome :=
  (op.apply c.δ vs).map fun
    | .ok v => .val v
    | .error cause => c.raise Φ (cause.requirement op vs)

/-- A range of two values. -/
noncomputable def rangeOut : List Value → Option Outcome
  | [a, b] => some (.val (orderedRange a b))
  | _ => none

/-- The end of a range. -/
def endOut (upper : Bool) : List Value → Option Outcome
  | [.range lo hi] => some (.val (if upper then hi else lo))
  | _ => none

/-- Whether a value of an operand is in a range. -/
noncomputable def memberOut : List Value → Option Outcome
  | [x, .range lo hi] =>
    match opCmp lo x, opCmp x hi with
    | some a, some b => some (.val (.bool (a != .gt && b == .lt)))
    | _, _ => none
  | _ => none

/-- Two lists, one after the other. -/
def appendOut : List Value → Option Outcome
  | [a, b] =>
    (a.asList?).bind fun x => (b.asList?).map fun y => .val (.list (x ++ y))
  | _ => none

/-- A value is the `true` of a condition. -/
def Value.IsTrue : Value → Bool
  | .bool true => true
  | _ => false

/-- The elements whose condition is true. -/
def keep (ts : List Thunk) (vs : List Value) : List Thunk :=
  (ts.zip vs).filterMap fun p => if p.2.IsTrue then some p.1 else none

/-- An element placed in an ordered list, after every element that is not after it. -/
noncomputable def insertStable (descending : Bool) (x : Value × Thunk) : List (Value × Thunk) → List (Value × Thunk)
  | [] => [x]
  | y :: ys =>
    if (if descending then opCmp y.1 x.1 != some .lt else opCmp y.1 x.1 != some .gt) then
      y :: insertStable descending x ys
    else x :: y :: ys

/-- The elements ordered by the operand values of their keys, equal keys keeping their order. -/
noncomputable def sortThunks (descending : Bool) (ts : List Thunk) (ks : List Value) : List Thunk :=
  ((ks.zip ts).foldl (fun acc x => insertStable descending x acc) []).map (·.2)

/-- The number that a value is. -/
def numOf : Value → Option ℚ
  | .num q => some q
  | .amt q _ => some q
  | _ => none

/-- The zero of the type of a sum. -/
noncomputable def zeroOf : Elem → Option Value
  | .number => some (.num 0)
  | .measure .ratio => some (.amt 0 .ratio)
  | .measure (.dimension d) => some (.amt 0 (.dimension d))
  | _ => none

/-- A left fold of a primitive, the first failing step being the outcome. -/
noncomputable def foldOut (c : Ctx) (Φ : Frame) (op : Op) : Value → List Value → Option Outcome
  | acc, [] => some (.val acc)
  | acc, v :: vs =>
    match op.apply c.δ [acc, v] with
    | some (.ok r) => foldOut c Φ op r vs
    | some (.error cause) => some (c.raise Φ (cause.requirement op [acc, v]))
    | none => none

/-- A sum: the fold of `add` from the zero of its type. -/
noncomputable def sumOut (c : Ctx) (Φ : Frame) (ty : Elem) (vs : List Value) : Option Outcome :=
  (zeroOf ty).bind fun z => foldOut c Φ .add z vs

/-- A product: the fold of `mul`, a violation for an empty list. -/
noncomputable def productOut (c : Ctx) (Φ : Frame) : List Value → Option Outcome
  | [] => some (c.raise Φ .listNotEmpty)
  | v :: vs => foldOut c Φ .mul v vs

/-- The exact magnitude of a list count, independent of its numeric representation. -/
noncomputable def Value.countMagnitude : Value → Option ℝ
  | .num q => some q
  | .radical x _ => some x.value
  | _ => none

open Classical in
/-- Keep the requested prefix exactly when the count is a natural number. -/
noncomputable def topOut (c : Ctx) (Φ : Frame) : List Value → Option Outcome
  | [l, v] =>
    v.countMagnitude.bind fun q => l.asList?.map fun ts =>
      if h : ∃ n : ℕ, (n : ℝ) = q then .val (.list (ts.take h.choose))
      else c.raise Φ (.countWhole v)
  | _ => none

/-- The number of key parts of the rows of a definition; there is none for a number that names no
definition (the instances of a typed program name definitions). -/
def Program.keyLen (P : Program) (d : Nat) : Option Nat := (P.definitions[d]?).map (·.key.length)

/-- The rows that a flat list of values is: an instance, then the parts of its key. -/
def Program.parseRows (P : Program) : Nat → List Value → Option (List (Instance × List Value))
  | 0, [] => some []
  | 0, _ => none
  | _ + 1, [] => some []
  | fuel + 1, .inst j :: vs =>
    (P.keyLen j.definition).bind fun n =>
      if vs.length < n then none
      else (P.parseRows fuel (vs.drop n)).map fun rest => (j, vs.take n) :: rest
  | _ + 1, _ => none

open Classical in
/-- The keys of the rows whose key conflicts with the key of another row, one for each such row,
in the order of the rows. -/
noncomputable def conflictKeys (rows : List (Instance × List Value)) : List (List Value) :=
  rows.zipIdx.filterMap fun r =>
    if ∃ s ∈ rows.eraseIdx r.2, Conflict r.1.2 s.2 then some r.1.2 else none

open Classical in
/-- The ranges that contain no value among the key parts of rows, in order. -/
noncomputable def emptyParts (rows : List (Instance × List Value)) : List Value :=
  (rows.flatMap (·.2)).filter fun p => decide (EmptyPart p)

/-- The violation of a list of requirements raised in a frame, when there is one. -/
noncomputable def Ctx.raiseAll (c : Ctx) (Φ : Frame) (rs : List Requirement) : Option Outcome :=
  violationOf (Sources.dedup (rs.map fun r => ⟨c.subject Φ, r⟩))

open Classical in
/-- `unique` and `index`: every key part that is a range containing no value is a violation,
and for `index` every key that conflicts with the key of another row; otherwise the rows are
distinct or not. -/
noncomputable def keyedOut (c : Ctx) (Φ : Frame) (index : Bool) (vs : List Value) :
    Option Outcome :=
  (c.prog.parseRows vs.length vs).bind fun rows =>
    if emptyParts rows ≠ [] ∨ (index ∧ ¬ Distinct rows) then
      c.raiseAll Φ ((emptyParts rows).map .keyContainsValue ++
        (if index then (conflictKeys rows).map .keysDistinct else []))
    else if Distinct rows then some (if index then .val (.keyed rows) else .val (.bool true))
    else some (.val (.bool false))

open Classical in
/-- The instance of the row whose key matches the values. -/
noncomputable def lookupOut (c : Ctx) (Φ : Frame) : List Value → Option Outcome
  | .keyed rows :: vs =>
    (vs.mapM scOf).map fun ks =>
      if h : ∃ r, ∃ key, (r, key) ∈ rows ∧ List.Forall₂ partMatches key ks then .val (.inst h.choose)
      else c.raise Φ (.match_ vs)
  | _ => none

/-- The real number represented by a numeric value, irrespective of its dimension. -/
noncomputable def Value.magnitude : Value → Option ℝ
  | .amt q _ => some q
  | v => v.countMagnitude

/-- The comparison against zero uses the sign of the negated size. -/
def Radical.scaleComparable : Radical → Prop
  | .single _ x =>
    let diff := (Quadratic.rational 0).sub x
    diff.coefficientsFit ∧ diff.signFits
  | .pair .. => False

open Classical in
noncomputable def scaleFault (m u : Nat) (v : Value) : Option Requirement :=
  match v with
  | .radical x _ =>
    if x.scaleComparable then
      if x.value ≤ 0 then some (.exactScalePositive m u v) else none
    else some (.precisionEnough .gt [v])
  | _ => (numOf v).bind fun q => if q ≤ 0 then some (.scalePositive m u q) else none

/-- A positive, comparable size passes through unchanged. -/
noncomputable def sizeOut (c : Ctx) (Φ : Frame) (m u : Nat) : Outcome → Option Outcome
  | .violation S h => some (.violation S h)
  | .val v => v.magnitude.map fun _ =>
    match scaleFault m u v with
    | some r => c.raise Φ r
    | none => .val v

/-- The product of the sizes of units to their exponents, in an amount of the dimension. The
sizes are numbers greater than zero, one for each unit. -/
noncomputable def unitOut (c : Ctx) (Φ : Frame) (names : List (Nat × Nat)) (exps : List Int) (dim : Dimension)
    (vs : List Value) : Option Outcome :=
  match vs.mapM numOf with
  | none => if names.length = exps.length then symbolicAmount c Φ none exps dim vs else none
  | some qs =>
    if qs.length = names.length ∧ ∀ q ∈ qs, 0 < q then
      match unitProduct 1 (qs.zip exps) with
      | .ok p => some (.val (.amt p (.dimension dim)))
      | .error e => some (c.raise Φ (e.2.requirement e.1 vs))
    else none

/-- A supplied amount: the number times the product of the sizes. -/
noncomputable def suppliedOut (c : Ctx) (Φ : Frame) (names : List (Nat × Nat)) (n : ℚ) (exps : List Int)
    (dim : Dimension) (vs : List Value) : Option Outcome :=
  match vs.mapM numOf with
  | none => if names.length = exps.length then symbolicAmount c Φ (some n) exps dim vs else none
  | some qs =>
    if qs.length = names.length ∧ ∀ q ∈ qs, 0 < q then
      match suppliedProduct n (qs.zip exps) with
      | .ok p => some (.val (.amt p (if exps = [] then .ratio else .dimension dim)))
      | .error e => some (c.raise Φ (e.2.requirement e.1 vs))
    else none

/-- The instance of a value, if it is one. -/
def Outcome.inst? : Outcome → Option Instance
  | .val (.inst j) => some j
  | _ => none

/-- The places of the sizes of the units of factors, in the instances that are values among the
outcomes of the operands, in order. A size is read in every instance that is one, also when
another operand is a violation. -/
def sizePlaces (names : List (Nat × Nat)) (os : List Outcome) : List Place :=
  (names.zip os).filterMap fun p =>
    match p.2 with
    | .val (.inst j) => some ⟨j.sizeFrame, .sizeOf p.1.1 p.1.2⟩
    | _ => none

/-- The places of the members of the key of an instance. -/
def keyPlaces (P : Program) (j : Instance) : Option (List Place) :=
  (P.definitions[j.definition]?).bind fun D =>
    D.key.mapM fun l => (D.member l).map fun m => ⟨j.frame l, m.expr⟩

end Lemma.Ir
