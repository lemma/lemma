module
public import Specification.Ir.Rules

/-! What an expression means (`CORE.md` 7.3 to 7.12): the outcome of an expression in a frame.

`Eval c Φ e o` is the least relation that the rules below generate. A rule reads the outcomes of
other places: the operands of an expression, a member in an instance, an element in a frame of its
own. It never says what is read, for that is `Analysis.lean`. -/

@[expose] public section

namespace Lemma.Ir

/-! ## The shape of a request value (7.2) -/

/-- The type of an end of a range, as an element type. -/
def RangeOf.elem : RangeOf → Elem
  | .number => .number
  | .date => .date
  | .time => .time
  | .measure m => .measure m

/-- An element type that is no instance type. -/
def Elem.NoInstance : Elem → Prop
  | .inst _ => False
  | .row _ => False
  | _ => True

/-- The measure of the units of a request value, as a dimension (3.3). -/
noncomputable def Program.factorsDim (P : Program) (fs : List (Key × Nat × Nat × Int)) : Dimension :=
  (fs.map fun f => f.2.2.2 • P.dim f.2.1).sum

/-- A request value has the shape of the type of the member `l` of the definition `d` (7.2). The
units it names are units of tables at instance sites, each of a rank lower than that of the `given`
of the member (6.2), so that a request cannot make a member read a unit that reads the member. -/
inductive Shape (c : Ctx) (d l : Nat) : Ty → ReqVal → Prop where
  | boolean {b : Bool} : Shape c d l (.elem .boolean) (.bool b)
  | number {q : ℚ} (h : Fits q) : Shape c d l (.elem .number) (.num q)
  | text {s : List Nat} (h : s.length < 2 ^ bits)
      (hs : ∀ x ∈ s, x < 0xD800 ∨ (0xDFFF < x ∧ x < 0x110000)) :
      Shape c d l (.elem .text) (.text s)
  | date {n : Int} (h : Date.Valid n) : Shape c d l (.elem .date) (.date n)
  | time {n : Int} (h : Time.Valid n) : Shape c d l (.elem .time) (.time n)
  /-- An amount of a dimension: every unit it names exists, and ranks lower than the member. -/
  | amount {n : ℚ} {fs : List (Key × Nat × Nat × Int)} {dim : Dimension} (h : Fits n)
      (hf : fs ≠ [])
      (hu : ∀ f ∈ fs, ∃ dd e, c.evidence.site f.1 = some dd ∧
        (c.prog.definitions[dd]?).bind (·.size f.2.1 f.2.2.1) = some e ∧
        c.evidence.unit dd f.2.1 f.2.2.1 < c.evidence.member d l)
      (hd : c.prog.factorsDim fs = dim) :
      Shape c d l (.elem (.measure (.dimension dim))) (.amount n fs)
  /-- A ratio is supplied as an amount of one of its units (3.3). -/
  | ratio {n : ℚ} {u : RatioUnit} (h : Fits n) :
      Shape c d l (.elem (.measure .ratio)) (.ratio n u)
  | range {r : RangeOf} {a b : ReqVal} (ha : Shape c d l (.elem r.elem) a)
      (hb : Shape c d l (.elem r.elem) b) : Shape c d l (.elem (.range r)) (.range a b)
  | list {e : Elem} {items : List ReqVal} (he : e.NoInstance)
      (hi : ∀ x ∈ items, Shape c d l (.elem e) x) : Shape c d l (.list e) (.list items)
  | rowsInst {dd : Nat} {n : Nat} : Shape c d l (.list (.inst {dd})) (.rows n)
  | rowsRow {dd : Nat} {n : Nat} : Shape c d l (.list (.row dd)) (.rows n)

/-! ## Pure parts of the rules -/

/-- What a primitive gives, as an outcome with the place of the rule (7.3). -/
noncomputable def primOut (c : Ctx) (π : Place) (op : Op) (vs : List Value) : Option Outcome :=
  (op.apply c.δ vs).map fun
    | .ok v => .val v
    | .error cause => .veto cause π

/-- A range of two values (7.12). -/
def rangeOut : List Value → Option Outcome
  | [a, b] => some (.val (orderedRange a b))
  | _ => none

/-- The end of a range. -/
def endOut (upper : Bool) : List Value → Option Outcome
  | [.range lo hi] => some (.val (if upper then hi else lo))
  | _ => none

/-- Whether a value of an operand is in a range (7.12). -/
def withinOut : List Value → Option Outcome
  | [x, .range lo hi] =>
    match opCmp lo x, opCmp x hi with
    | some a, some b => some (.val (.bool (a != .gt && b == .lt)))
    | _, _ => none
  | _ => none

/-- Two lists, one after the other (7.10). -/
def appendOut : List Value → Option Outcome
  | [.list a, .list b] => some (.val (.list (a ++ b)))
  | _ => none

/-- A value is the `true` of a condition. -/
def Value.IsTrue : Value → Bool
  | .bool true => true
  | _ => false

/-- The elements whose condition is true (7.10). -/
def keep (ts : List Thunk) (vs : List Value) : List Thunk :=
  (ts.zip vs).filterMap fun p => if p.2.IsTrue then some p.1 else none

/-- An element placed in an ordered list, after every element that is not after it (7.10). -/
def insertStable (descending : Bool) (x : Value × Thunk) : List (Value × Thunk) → List (Value × Thunk)
  | [] => [x]
  | y :: ys =>
    if (if descending then opCmp y.1 x.1 != some .lt else opCmp y.1 x.1 != some .gt) then
      y :: insertStable descending x ys
    else x :: y :: ys

/-- The elements ordered by the operand values of their keys, equal keys keeping their order. -/
def sortThunks (descending : Bool) (ts : List Thunk) (ks : List Value) : List Thunk :=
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

/-- A left fold of a primitive, the first veto being the outcome. -/
noncomputable def foldOut (c : Ctx) (π : Place) (op : Op) : Value → List Value → Option Outcome
  | acc, [] => some (.val acc)
  | acc, v :: vs =>
    match op.apply c.δ [acc, v] with
    | some (.ok r) => foldOut c π op r vs
    | some (.error cause) => some (.veto cause π)
    | none => none

/-- A sum: the fold of `add` from the zero of its type (7.10). -/
noncomputable def sumOut (c : Ctx) (π : Place) (ty : Elem) (vs : List Value) : Option Outcome :=
  (zeroOf ty).bind fun z => foldOut c π .add z vs

/-- A product: the fold of `mul`, vetoing for an empty list (7.10). -/
noncomputable def productOut (c : Ctx) (π : Place) : List Value → Option Outcome
  | [] => some (.veto .listEmpty π)
  | v :: vs => foldOut c π .mul v vs

open Classical in
/-- The first elements, so many as a whole number of at least zero says (7.10). -/
noncomputable def topOut (π : Place) (ts : List Thunk) : List Value → Option Outcome
  | [.num q] =>
    if ∃ n : ℕ, (n : ℚ) = q then some (.val (.list (ts.take q.num.toNat)))
    else some (.veto .countNotWhole π)
  | _ => none

/-- The number of key parts of the rows of a definition. -/
def Program.keyLen (P : Program) (d : Nat) : Nat := ((P.definitions[d]?).map (·.key.length)).getD 0

/-- The rows that a flat list of values is: an instance, then the parts of its key. -/
def Program.parseRows (P : Program) : Nat → List Value → Option (List (Instance × List Value))
  | 0, [] => some []
  | 0, _ => none
  | _ + 1, [] => some []
  | fuel + 1, .inst j :: vs =>
    if vs.length < P.keyLen j.definition then none
    else (P.parseRows fuel (vs.drop (P.keyLen j.definition))).map fun rest =>
      (j, vs.take (P.keyLen j.definition)) :: rest
  | _ + 1, _ => none

open Classical in
/-- `unique` and `index` (7.10): a key part that is a range containing no value vetoes, and then the
rows are distinct or not. -/
noncomputable def keyedOut (c : Ctx) (π : Place) (index : Bool) (vs : List Value) :
    Option Outcome :=
  (c.prog.parseRows vs.length vs).map fun rows =>
    if ∃ r ∈ rows, ∃ p ∈ r.2, EmptyPart p then .veto .emptyKey π
    else if Distinct rows then (if index then .val (.keyed rows) else .val (.bool true))
    else if index then .veto .duplicateKey π else .val (.bool false)

open Classical in
/-- The instance of the row whose key matches the values (7.10). -/
noncomputable def lookupOut (π : Place) : List Value → Option Outcome
  | .keyed rows :: vs =>
    (vs.mapM scOf).map fun ks =>
      if h : ∃ r, ∃ key, (r, key) ∈ rows ∧ List.Forall₂ partMatches key ks then .val (.inst h.choose)
      else .veto .noMatch π
  | _ => none

/-- The constraints of a `given`, by their outcomes, as a strict operator: a false one vetoes with
its message and the place of the `given` (7.8). -/
noncomputable def checkOut (π : Place) (v : Value) (messages : List Nat) (os : List Outcome) :
    Option Outcome :=
  strict os fun vs =>
    match (vs.zip messages).find? (fun p => p.1.IsTrue == false) with
    | some p => some (.veto (.program p.2) π)
    | none => some (.val v)

/-- The size of a unit that is not greater than zero is a veto; otherwise the product of the sizes
to their exponents, in an amount of the dimension (7.11). -/
noncomputable def unitOut (π : Place) (exps : List Int) (dim : Dimension)
    (vs : List Value) : Option Outcome :=
  (vs.mapM numOf).map fun qs =>
    if qs.any (fun q => q ≤ 0) then .veto .scaleNotPositive π
    else
      match unitProduct 1 (qs.zip exps) with
      | .ok p => .val (.amt p (.dimension dim))
      | .error cause => .veto cause π

/-- A supplied amount: the number times the product of the sizes (7.8). -/
noncomputable def suppliedOut (π : Place) (n : ℚ) (exps : List Int) (dim : Dimension)
    (vs : List Value) : Option Outcome :=
  (vs.mapM numOf).map fun qs =>
    if qs.any (fun q => q ≤ 0) then .veto .scaleNotPositive π
    else
      match unitProduct n (qs.zip exps) with
      | .ok p => .val (.amt p (if exps = [] then .ratio else .dimension dim))
      | .error cause => .veto cause π

/-- The instance of a value, if it is one. -/
def Outcome.inst? : Outcome → Option Instance
  | .val (.inst j) => some j
  | _ => none

/-- The places of the sizes of the units of factors, in the instances they name (7.11). -/
def sizePlaces (P : Program) :
    List (Nat × Nat) → List Instance → Option (List (Frame × Expr))
  | [], [] => some []
  | (m, u) :: rest, j :: js =>
    match (P.definitions[j.definition]?).bind (·.size m u), sizePlaces P rest js with
    | some e, some more => some ((j.frame, e) :: more)
    | _, _ => none
  | _, _ => none

/-- The places of the members of the key of an instance (7.10). -/
def keyPlaces (P : Program) (j : Instance) : Option (List (Frame × Expr)) :=
  (P.definitions[j.definition]?).bind fun D =>
    D.key.mapM fun l => (D.member l).map fun m => (j.frame, m.expr)

/-! ## The rules -/

mutual

/-- The outcome of an expression in a frame (7.3). -/
inductive Eval (c : Ctx) : Frame → Expr → Outcome → Prop where
  | boolean {Φ : Frame} {b : Bool} : Eval c Φ (.boolean b) (.val (.bool b))
  | number {Φ : Frame} {q : ℚ} : Eval c Φ (.number q) (.val (.num q))
  | text {Φ : Frame} {s : List Nat} : Eval c Φ (.text s) (.val (.text s))
  | date {Φ : Frame} {n : Int} : Eval c Φ (.date n) (.val (.date n))
  | time {Φ : Frame} {n : Int} : Eval c Φ (.time n) (.val (.time n))
  | self {Φ : Frame} : Eval c Φ .self (.val (.inst Φ.instance))
  /-- A member of the instance of the frame: the outcome of the member's place (7.9). -/
  | member {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl} {o : Outcome}
      (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (h : Eval c Φ.instance.frame m.expr o) : Eval c Φ (.member l) o
  /-- A binder: force its thunk (7.9). -/
  | binder {Φ : Frame} {k : Nat} {t : Thunk} {o : Outcome} (ht : Φ.binders[k]? = some t)
      (h : Forces c t o) : Eval c Φ (.binder k) o
  | project {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance}
      {D : Definition} {m : MemberDecl} {o : Outcome} (he : Eval c Φ e (.val (.inst j)))
      (hD : c.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
      (h : Eval c j.frame m.expr o) : Eval c Φ (.project e l ds ty) o
  | projectNone {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {o : Outcome}
      (he : Eval c Φ e o) (hn : o.NoValue) : Eval c Φ (.project e l ds ty) o
  /-- An application is an instance at once; nothing is read (7.9). -/
  | apply {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)} :
      Eval c Φ (.apply f n args)
        (.val (.inst (.mk f (Φ.instance.path ++ [.application n])
          (args.map fun a => (a.1, Thunk.pending a.2 Φ)))))
  /-- The `given` of a member (7.8): an argument, a supplied value, a fallback or open; then its
  constraints. -/
  | givenBound {Φ : Frame} {l : Nat} {φ : List (Expr × Nat)} {fb : Option Expr} {t : Thunk}
      {o₀ o : Outcome} (hb : Φ.instance.argument l = some t) (h : Forces c t o₀)
      (hc : Checked c ⟨Φ, .given l φ fb⟩ Φ φ o₀ o) : Eval c Φ (.given l φ fb) o
  | givenSupplied {Φ : Frame} {l : Nat} {φ : List (Expr × Nat)} {fb : Option Expr} {D : Definition}
      {m : MemberDecl} {rv : ReqVal} {o₀ o : Outcome}
      (hb : Φ.instance.argument l = none)
      (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (hr : c.req (Φ.instance.path ++ [.label l]) = some rv)
      (h : Reads c ⟨Φ, .given l φ fb⟩ Φ.instance l m.ty rv o₀)
      (hc : Checked c ⟨Φ, .given l φ fb⟩ Φ φ o₀ o) : Eval c Φ (.given l φ fb) o
  | givenFallback {Φ : Frame} {l : Nat} {φ : List (Expr × Nat)} {e : Expr} {o₀ o : Outcome}
      (hb : Φ.instance.argument l = none) (hr : c.req (Φ.instance.path ++ [.label l]) = none)
      (h : Eval c Φ e o₀) (hc : Checked c ⟨Φ, .given l φ (some e)⟩ Φ φ o₀ o) :
      Eval c Φ (.given l φ (some e)) o
  | givenOpen {Φ : Frame} {l : Nat} {φ : List (Expr × Nat)}
      (hb : Φ.instance.argument l = none) (hr : c.req (Φ.instance.path ++ [.label l]) = none) :
      Eval c Φ (.given l φ none) (.open_ {Φ.instance.path ++ [.label l]})
  /-- One unit: its instances, then the sizes in them (7.11). -/
  | unitNone {Φ : Frame} {fs : List (Expr × Nat × Nat × Int)} {os : List Outcome}
      (h : Evals c (fs.map fun f => (Φ, f.1)) os) (hn : (os.mapM Outcome.inst?) = none) :
      Eval c Φ (.unit fs) (strictNoValue os)
  | unitSized {Φ : Frame} {fs : List (Expr × Nat × Nat × Int)} {os osS : List Outcome}
      {js : List Instance} {ps : List (Frame × Expr)} {o : Outcome}
      (h : Evals c (fs.map fun f => (Φ, f.1)) os) (hj : os.mapM Outcome.inst? = some js)
      (hp : sizePlaces c.prog (fs.map fun f => (f.2.1, f.2.2.1)) js = some ps)
      (hs : Evals c ps osS)
      (ho : strict (os ++ osS) (fun vs => unitOut ⟨Φ, .unit fs⟩ (fs.map fun f => f.2.2.2)
        (c.prog.factorsDim (fs.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2))) (vs.drop fs.length)) = some o) :
      Eval c Φ (.unit fs) o
  | prim {Φ : Frame} {op : Op} {es : List Expr} {os : List Outcome} {o : Outcome}
      (h : Evals c (es.map fun e => (Φ, e)) os)
      (ho : strict os (primOut c ⟨Φ, .prim op es⟩ op) = some o) : Eval c Φ (.prim op es) o
  | range {Φ : Frame} {lo hi : Expr} {os : List Outcome} {o : Outcome}
      (h : Evals c [(Φ, lo), (Φ, hi)] os) (ho : strict os rangeOut = some o) :
      Eval c Φ (.range lo hi) o
  | lower {Φ : Frame} {e : Expr} {os : List Outcome} {o : Outcome}
      (h : Evals c [(Φ, e)] os) (ho : strict os (endOut false) = some o) :
      Eval c Φ (.lower e) o
  | upper {Φ : Frame} {e : Expr} {os : List Outcome} {o : Outcome}
      (h : Evals c [(Φ, e)] os) (ho : strict os (endOut true) = some o) :
      Eval c Φ (.upper e) o
  | within {Φ : Frame} {x r : Expr} {os : List Outcome} {o : Outcome}
      (h : Evals c [(Φ, x), (Φ, r)] os) (ho : strict os withinOut = some o) :
      Eval c Φ (.within x r) o
  | and {Φ : Frame} {es : List Expr} {os : List Outcome}
      (h : Evals c (es.map fun e => (Φ, e)) os) : Eval c Φ (.and es) (junction false os)
  | or {Φ : Frame} {es : List Expr} {os : List Outcome}
      (h : Evals c (es.map fun e => (Φ, e)) os) : Eval c Φ (.or es) (junction true os)
  | choose {Φ : Frame} {d : Expr} {bs : List (Expr × Expr)} {ty : Ty} {o : Outcome}
      (h : Chooses c Φ bs.reverse d o) : Eval c Φ (.choose d bs ty) o
  | veto {Φ : Frame} {m : Nat} {ty : Ty} :
      Eval c Φ (.veto m ty) (.veto (.program m) ⟨Φ, .veto m ty⟩)
  | list {Φ : Frame} {es : List Expr} :
      Eval c Φ (.list es) (.val (.list (es.map fun e => Thunk.pending e Φ)))
  | append {Φ : Frame} {a b : Expr} {os : List Outcome} {o : Outcome}
      (h : Evals c [(Φ, a), (Φ, b)] os) (ho : strict os appendOut = some o) :
      Eval c Φ (.append a b) o
  | map {Φ : Frame} {l body : Expr} {ts : List Thunk}
      (hl : Eval c Φ l (.val (.list ts))) :
      Eval c Φ (.map l body)
        (.val (.list (ts.map fun t => Thunk.pending body (Φ.extend t))))
  | mapNone {Φ : Frame} {l body : Expr} {o : Outcome} (hl : Eval c Φ l o) (hn : o.NoValue) :
      Eval c Φ (.map l body) o
  | filter {Φ : Frame} {l cond : Expr} {ts : List Thunk} {os : List Outcome} {o : Outcome}
      (hl : Eval c Φ l (.val (.list ts)))
      (h : Evals c (ts.map fun t => (Φ.extend t, cond)) os)
      (ho : strict os (fun vs => some (.val (.list (keep ts vs)))) = some o) :
      Eval c Φ (.filter l cond) o
  | filterNone {Φ : Frame} {l cond : Expr} {o : Outcome} (hl : Eval c Φ l o) (hn : o.NoValue) :
      Eval c Φ (.filter l cond) o
  | sort {Φ : Frame} {l key : Expr} {dir : Direction} {ts : List Thunk} {os : List Outcome}
      {o : Outcome} (hl : Eval c Φ l (.val (.list ts)))
      (h : Evals c (ts.map fun t => (Φ.extend t, key)) os)
      (ho : strict os (fun vs => some (.val (.list (sortThunks (dir == .desc) ts vs)))) = some o) :
      Eval c Φ (.sort l key dir) o
  | sortNone {Φ : Frame} {l key : Expr} {dir : Direction} {o : Outcome} (hl : Eval c Φ l o)
      (hn : o.NoValue) : Eval c Φ (.sort l key dir) o
  | find {Φ : Frame} {l cond : Expr} {ts : List Thunk} {o : Outcome}
      (hl : Eval c Φ l (.val (.list ts))) (h : Finds c ⟨Φ, .find l cond⟩ Φ cond ts o) :
      Eval c Φ (.find l cond) o
  | findNone {Φ : Frame} {l cond : Expr} {o : Outcome} (hl : Eval c Φ l o) (hn : o.NoValue) :
      Eval c Φ (.find l cond) o
  | any {Φ : Frame} {l cond : Expr} {ts : List Thunk} {os : List Outcome}
      (hl : Eval c Φ l (.val (.list ts))) (h : Evals c (ts.map fun t => (Φ.extend t, cond)) os) :
      Eval c Φ (.any l cond) (junction true os)
  | anyNone {Φ : Frame} {l cond : Expr} {o : Outcome} (hl : Eval c Φ l o) (hn : o.NoValue) :
      Eval c Φ (.any l cond) o
  | all {Φ : Frame} {l cond : Expr} {ts : List Thunk} {os : List Outcome}
      (hl : Eval c Φ l (.val (.list ts))) (h : Evals c (ts.map fun t => (Φ.extend t, cond)) os) :
      Eval c Φ (.all l cond) (junction false os)
  | allNone {Φ : Frame} {l cond : Expr} {o : Outcome} (hl : Eval c Φ l o) (hn : o.NoValue) :
      Eval c Φ (.all l cond) o
  | sum {Φ : Frame} {l body : Expr} {ty : Elem} {ts : List Thunk} {os : List Outcome}
      {o : Outcome} (hl : Eval c Φ l (.val (.list ts)))
      (h : Evals c (ts.map fun t => (Φ.extend t, body)) os)
      (ho : strict os (sumOut c ⟨Φ, .sum l body ty⟩ ty) = some o) :
      Eval c Φ (.sum l body ty) o
  | sumNone {Φ : Frame} {l body : Expr} {ty : Elem} {o : Outcome} (hl : Eval c Φ l o)
      (hn : o.NoValue) : Eval c Φ (.sum l body ty) o
  | product {Φ : Frame} {l body : Expr} {ts : List Thunk} {os : List Outcome} {o : Outcome}
      (hl : Eval c Φ l (.val (.list ts)))
      (h : Evals c (ts.map fun t => (Φ.extend t, body)) os)
      (ho : strict os (productOut c ⟨Φ, .product l body⟩) = some o) :
      Eval c Φ (.product l body) o
  | productNone {Φ : Frame} {l body : Expr} {o : Outcome} (hl : Eval c Φ l o) (hn : o.NoValue) :
      Eval c Φ (.product l body) o
  | top {Φ : Frame} {l n : Expr} {ts : List Thunk} {o₁ o : Outcome}
      (hl : Eval c Φ l (.val (.list ts))) (hn : Eval c Φ n o₁)
      (ho : strict [Outcome.val (.list ts), o₁] (fun vs => topOut ⟨Φ, .top l n⟩ ts (vs.drop 1)) =
        some o) : Eval c Φ (.top l n) o
  | topNone {Φ : Frame} {l n : Expr} {o : Outcome} (hl : Eval c Φ l o) (hn : o.NoValue) :
      Eval c Φ (.top l n) o
  | first {Φ : Frame} {l : Expr} {t : Thunk} {ts : List Thunk} {o : Outcome}
      (hl : Eval c Φ l (.val (.list (t :: ts)))) (h : Forces c t o) : Eval c Φ (.first l) o
  | firstEmpty {Φ : Frame} {l : Expr} (hl : Eval c Φ l (.val (.list []))) :
      Eval c Φ (.first l) (.veto .listEmpty ⟨Φ, .first l⟩)
  | firstNone {Φ : Frame} {l : Expr} {o : Outcome} (hl : Eval c Φ l o) (hn : o.NoValue) :
      Eval c Φ (.first l) o
  | last {Φ : Frame} {l : Expr} {ts : List Thunk} {t : Thunk} {o : Outcome}
      (hl : Eval c Φ l (.val (.list ts))) (ht : ts.getLast? = some t) (h : Forces c t o) :
      Eval c Φ (.last l) o
  | lastEmpty {Φ : Frame} {l : Expr} (hl : Eval c Φ l (.val (.list []))) :
      Eval c Φ (.last l) (.veto .listEmpty ⟨Φ, .last l⟩)
  | lastNone {Φ : Frame} {l : Expr} {o : Outcome} (hl : Eval c Φ l o) (hn : o.NoValue) :
      Eval c Φ (.last l) o
  | unique {Φ : Frame} {l : Expr} {ts : List Thunk} {os : List Outcome} {o : Outcome}
      (hl : Eval c Φ l (.val (.list ts))) (h : Keys c ts os)
      (ho : strict os (keyedOut c ⟨Φ, .unique l⟩ false) = some o) : Eval c Φ (.unique l) o
  | uniqueNone {Φ : Frame} {l : Expr} {o : Outcome} (hl : Eval c Φ l o) (hn : o.NoValue) :
      Eval c Φ (.unique l) o
  | index {Φ : Frame} {l : Expr} {ts : List Thunk} {os : List Outcome} {o : Outcome}
      (hl : Eval c Φ l (.val (.list ts))) (h : Keys c ts os)
      (ho : strict os (keyedOut c ⟨Φ, .index l⟩ true) = some o) : Eval c Φ (.index l) o
  | indexNone {Φ : Frame} {l : Expr} {o : Outcome} (hl : Eval c Φ l o) (hn : o.NoValue) :
      Eval c Φ (.index l) o
  | lookup {Φ : Frame} {t : Expr} {ks : List Expr} {os : List Outcome} {o : Outcome}
      (h : Evals c ((Φ, t) :: ks.map fun e => (Φ, e)) os)
      (ho : strict os (lookupOut ⟨Φ, .lookup t ks⟩) = some o) : Eval c Φ (.lookup t ks) o

/-- Forcing a thunk (7.1). -/
inductive Forces (c : Ctx) : Thunk → Outcome → Prop where
  | ready {v : Value} : Forces c (.ready v) (.val v)
  | pending {e : Expr} {Φ : Frame} {o : Outcome} (h : Eval c Φ e o) : Forces c (.pending e Φ) o

/-- The outcomes of places, in order. -/
inductive Evals (c : Ctx) : List (Frame × Expr) → List Outcome → Prop where
  | nil : Evals c [] []
  | cons {Φ : Frame} {e : Expr} {rest : List (Frame × Expr)} {o : Outcome} {os : List Outcome}
      (h : Eval c Φ e o) (hr : Evals c rest os) : Evals c ((Φ, e) :: rest) (o :: os)

/-- The outcomes of thunks, in order. -/
inductive ForcesAll (c : Ctx) : List Thunk → List Outcome → Prop where
  | nil : ForcesAll c [] []
  | cons {t : Thunk} {rest : List Thunk} {o : Outcome} {os : List Outcome}
      (h : Forces c t o) (hr : ForcesAll c rest os) : ForcesAll c (t :: rest) (o :: os)

/-- The outcomes that `unique` and `index` read: for every element, in order, its instance and the
members of its key (7.10). -/
inductive Keys (c : Ctx) : List Thunk → List Outcome → Prop where
  | nil : Keys c [] []
  | cons {t : Thunk} {rest : List Thunk} {j : Instance} {ps : List (Frame × Expr)}
      {oks os : List Outcome} (h : Forces c t (.val (.inst j))) (hp : keyPlaces c.prog j = some ps)
      (hk : Evals c ps oks) (hr : Keys c rest os) :
      Keys c (t :: rest) (.val (.inst j) :: (oks ++ os))
  | stop {t : Thunk} {rest : List Thunk} {o : Outcome} (h : Forces c t o) (hn : o.NoValue) :
      Keys c (t :: rest) [o]

/-- `choose`: the conditions are read from the last down (7.6). The branches are given reversed. -/
inductive Chooses (c : Ctx) : Frame → List (Expr × Expr) → Expr → Outcome → Prop where
  | default {Φ : Frame} {d : Expr} {o : Outcome} (h : Eval c Φ d o) : Chooses c Φ [] d o
  | isTrue {Φ : Frame} {cond body : Expr} {rest : List (Expr × Expr)} {d : Expr} {o : Outcome}
      (hc : Eval c Φ cond (.val (.bool true))) (hb : Eval c Φ body o) :
      Chooses c Φ ((cond, body) :: rest) d o
  | isFalse {Φ : Frame} {cond body : Expr} {rest : List (Expr × Expr)} {d : Expr} {o : Outcome}
      (hc : Eval c Φ cond (.val (.bool false))) (hr : Chooses c Φ rest d o) :
      Chooses c Φ ((cond, body) :: rest) d o
  | other {Φ : Frame} {cond body : Expr} {rest : List (Expr × Expr)} {d : Expr} {o : Outcome}
      (hc : Eval c Φ cond o) (hn : o.NoValue) : Chooses c Φ ((cond, body) :: rest) d o

/-- `find`: the conditions are read in order; the first true one gives the element (7.10). -/
inductive Finds (c : Ctx) : Place → Frame → Expr → List Thunk → Outcome → Prop where
  | nil {π : Place} {Φ : Frame} {cond : Expr} : Finds c π Φ cond [] (.veto .noMatch π)
  | isTrue {π : Place} {Φ : Frame} {cond : Expr} {t : Thunk} {rest : List Thunk} {o : Outcome}
      (hc : Eval c (Φ.extend t) cond (.val (.bool true))) (h : Forces c t o) :
      Finds c π Φ cond (t :: rest) o
  | isFalse {π : Place} {Φ : Frame} {cond : Expr} {t : Thunk} {rest : List Thunk} {o : Outcome}
      (hc : Eval c (Φ.extend t) cond (.val (.bool false))) (hr : Finds c π Φ cond rest o) :
      Finds c π Φ cond (t :: rest) o
  | other {π : Place} {Φ : Frame} {cond : Expr} {t : Thunk} {rest : List Thunk} {o : Outcome}
      (hc : Eval c (Φ.extend t) cond o) (hn : o.NoValue) : Finds c π Φ cond (t :: rest) o

/-- The constraints of a `given` are checked when it has a value (7.8). -/
inductive Checked (c : Ctx) : Place → Frame → List (Expr × Nat) → Outcome → Outcome → Prop where
  | pass {π : Place} {Φ : Frame} {φ : List (Expr × Nat)} {o : Outcome} (hn : o.NoValue) :
      Checked c π Φ φ o o
  | check {π : Place} {Φ : Frame} {φ : List (Expr × Nat)} {v : Value} {os : List Outcome}
      {o : Outcome} (h : Evals c (φ.map fun p => (Φ.extend (.ready v), p.1)) os)
      (ho : checkOut π v (φ.map (·.2)) os = some o) : Checked c π Φ φ (.val v) o

/-- A supplied value is read (7.8): a value of the wrong shape is a veto with the place of the
`given`; a number, text, date or time is itself; an amount is its number times the units it names;
a range reads and orders its ends; a list reads its elements; a row count is the rows. -/
inductive Reads (c : Ctx) : Place → Instance → Nat → Ty → ReqVal → Outcome → Prop where
  | wrong {π : Place} {i : Instance} {l : Nat} {T : Ty} {rv : ReqVal}
      (h : ¬ Shape c i.definition l T rv) : Reads c π i l T rv (.veto .wrongShape π)
  | bool {π : Place} {i : Instance} {l : Nat} {b : Bool} :
      Reads c π i l (.elem .boolean) (.bool b) (.val (.bool b))
  | num {π : Place} {i : Instance} {l : Nat} {q : ℚ} (h : Fits q) :
      Reads c π i l (.elem .number) (.num q) (.val (.num q))
  | text {π : Place} {i : Instance} {l : Nat} {s : List Nat}
      (h : Shape c i.definition l (.elem .text) (.text s)) :
      Reads c π i l (.elem .text) (.text s) (.val (.text s))
  | date {π : Place} {i : Instance} {l : Nat} {n : Int} (h : Date.Valid n) :
      Reads c π i l (.elem .date) (.date n) (.val (.date n))
  | time {π : Place} {i : Instance} {l : Nat} {n : Int} (h : Time.Valid n) :
      Reads c π i l (.elem .time) (.time n) (.val (.time n))
  | amount {π : Place} {i : Instance} {l : Nat} {M : Meas} {n : ℚ}
      {fs : List (Key × Nat × Nat × Int)} {js : List Instance} {ps : List (Frame × Expr)}
      {osS : List Outcome} {o : Outcome}
      (hs : Shape c i.definition l (.elem (.measure M)) (.amount n fs))
      (hj : InstancesAt c (fs.map (·.1)) js)
      (hp : sizePlaces c.prog (fs.map fun f => (f.2.1, f.2.2.1)) js = some ps)
      (h : Evals c ps osS)
      (ho : strict osS (suppliedOut π n (fs.map fun f => f.2.2.2) (c.prog.factorsDim fs)) = some o) :
      Reads c π i l (.elem (.measure M)) (.amount n fs) o
  | ratio {π : Place} {i : Instance} {l : Nat} {n : ℚ} {u : RatioUnit} {o : Outcome}
      (hs : Shape c i.definition l (.elem (.measure .ratio)) (.ratio n u))
      (ho : (primOut c π .mul [.num n, .num u.size]).map (fun r => match r with
          | .val (.num q) => .val (.amt q .ratio) | other => other) = some o) :
      Reads c π i l (.elem (.measure .ratio)) (.ratio n u) o
  | range {π : Place} {i : Instance} {l : Nat} {r : RangeOf} {a b : ReqVal} {oa ob o : Outcome}
      (hs : Shape c i.definition l (.elem (.range r)) (.range a b))
      (ha : Reads c π i l (.elem r.elem) a oa) (hb : Reads c π i l (.elem r.elem) b ob)
      (ho : strict [oa, ob] rangeOut = some o) :
      Reads c π i l (.elem (.range r)) (.range a b) o
  | list {π : Place} {i : Instance} {l : Nat} {e : Elem} {items : List ReqVal}
      {os : List Outcome} {o : Outcome}
      (hs : Shape c i.definition l (.list e) (.list items))
      (h : ReadsAll c π i l e items os)
      (ho : strict os (fun vs => some (.val (.list (vs.map Thunk.ready)))) = some o) :
      Reads c π i l (.list e) (.list items) o
  | rowsInst {π : Place} {i : Instance} {l : Nat} {dd n : Nat} :
      Reads c π i l (.list (.inst {dd})) (.rows n)
        (.val (.list ((List.range n).map fun j =>
          Thunk.ready (.inst (.mk dd (i.path ++ [.label l, .position (j + 1)]) [])))))
  | rowsRow {π : Place} {i : Instance} {l : Nat} {dd n : Nat} :
      Reads c π i l (.list (.row dd)) (.rows n)
        (.val (.list ((List.range n).map fun j =>
          Thunk.ready (.inst (.mk dd (i.path ++ [.label l, .position (j + 1)]) [])))))

/-- The items of a supplied list, read in order. -/
inductive ReadsAll (c : Ctx) : Place → Instance → Nat → Elem → List ReqVal → List Outcome → Prop where
  | nil {π : Place} {i : Instance} {l : Nat} {e : Elem} : ReadsAll c π i l e [] []
  | cons {π : Place} {i : Instance} {l : Nat} {e : Elem} {x : ReqVal} {rest : List ReqVal}
      {o : Outcome} {os : List Outcome} (h : Reads c π i l (.elem e) x o)
      (hr : ReadsAll c π i l e rest os) : ReadsAll c π i l e (x :: rest) (o :: os)

/-- The instance at a path (7.2): the root, an application in an instance at a path, or a row of a
list that a member of such an instance has. -/
inductive InstanceAt (c : Ctx) : Key → Instance → Prop where
  | root : InstanceAt c [] (.mk c.prog.root [] [])
  | app {p : Key} {i j : Instance} {n : Nat} {e : Expr} (hi : InstanceAt c p i)
      (he : c.evidence.application i.definition n = some e)
      (h : Eval c i.frame e (.val (.inst j))) : InstanceAt c j.path j
  | row {p : Key} {i r : Instance} {l k : Nat} {ts : List Thunk} {t : Thunk}
      (hi : InstanceAt c p i) (hm : Eval c i.frame (.member l) (.val (.list ts)))
      (ht : ts[k]? = some t) (h : Forces c t (.val (.inst r))) : InstanceAt c r.path r

/-- The instances at paths, in order. -/
inductive InstancesAt (c : Ctx) : List Key → List Instance → Prop where
  | nil : InstancesAt c [] []
  | cons {p : Key} {rest : List Key} {j : Instance} {js : List Instance}
      (h : InstanceAt c p j) (hr : InstancesAt c rest js) : InstancesAt c (p :: rest) (j :: js)

end

end Lemma.Ir
