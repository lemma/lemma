module
public import Specification.Ir.Rules

/-! Types, subsumption, well-formed types and typing.

The judgment `Typed P Γ e T` is the typing of an expression in a scope. It evaluates nothing, and
it is a relation: where a rule needs an expression of a type `T`, one of a type `T' ≼ T` serves, and
no types are joined. The ranking and the lengths, which are evidence, are in `Evidence.lean`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Helpers on types -/

/-- The type of a number or an amount: a number when the dimension is empty. -/
noncomputable def Elem.ofDim (d : Dimension) : Elem :=
  if d = 0 then .number else .measure (.dimension d)

/-- What an arithmetic operand is: the ratio, or a number or an amount of a dimension (the
dimension of a number is empty). -/
inductive Kind where
  | ratio
  | dim (d : Dimension)

def Elem.kind? : Elem → Option Kind
  | .number => some (.dim 0)
  | .measure (.dimension d) => some (.dim d)
  | .measure .ratio => some .ratio
  | _ => none

/-- The part of a key that a type is, if it is one. -/
def RangeOf.part : RangeOf → Part
  | .number => .number
  | .measure m => .measure m

def Elem.part? : Elem → Option Part
  | .boolean => some .boolean
  | .number => some .number
  | .text => some .text
  | .measure m => some (.measure m)
  | _ => none

/-- The type of a part. -/
def Part.elem : Part → Elem
  | .boolean => .boolean
  | .number => .number
  | .text => .text
  | .measure m => .measure m

def KeyPart.elem : KeyPart → Elem
  | .plain h => h.elem
  | .range h => h.elem

/-- The part of a key that a member type is. -/
def Elem.keyPart? : Elem → Option KeyPart
  | .range r => some (.range r.part)
  | e => e.part?.map .plain

/-- The definitions an instance type is of: the type of an instance, or of a row. -/
def Elem.instDefs : Elem → Option (Finset Nat)
  | .inst s => some s
  | .row d => some {d}
  | _ => none

def Ty.instDefs : Ty → Option (Finset Nat)
  | .elem e => e.instDefs
  | _ => none

/-- How a type reads in a callee: `row(D)` is `inst([D])`. -/
def Ty.callee : Ty → Ty
  | .elem (.row d) => .elem (.inst {d})
  | .list (.row d) => .list (.inst {d})
  | t => t

/-- The ordered types. -/
def Elem.Ordered : Elem → Prop
  | .number => True
  | .measure _ => True
  | _ => False

/-! ## Subsumption -/

inductive Elem.Sub : Elem → Elem → Prop where
  | refl (e : Elem) : Elem.Sub e e
  | inst {a b : Finset Nat} (h : a ⊆ b) : Elem.Sub (.inst a) (.inst b)
  | row {d : Nat} {b : Finset Nat} (h : d ∈ b) : Elem.Sub (.row d) (.inst b)

inductive Ty.Sub : Ty → Ty → Prop where
  | refl (t : Ty) : Ty.Sub t t
  | elem {a b : Elem} (h : Elem.Sub a b) : Ty.Sub (.elem a) (.elem b)
  | list {a b : Elem} (h : Elem.Sub a b) : Ty.Sub (.list a) (.list b)
  | keyed {a b : Finset Nat} {ps : List KeyPart} (h : a ⊆ b) : Ty.Sub (.keyed a ps) (.keyed b ps)
  /-- A table with keys may be used where a list of its rows is expected. -/
  | keyedList {a : Finset Nat} {ps : List KeyPart} {e : Elem} (h : Elem.Sub (.inst a) e) :
      Ty.Sub (.keyed a ps) (.list e)

/-! ## Well-formed types -/

/-- The parts of the keys of some definitions: every one of them declares a key, and its parts have
these types. -/
def Definition.keyParts (D : Definition) : Option (List KeyPart) :=
  D.key.mapM fun l =>
    (D.member l).bind fun m =>
      match m.ty with
      | .elem e => e.keyPart?
      | _ => none

def KeyParts (P : Program) (s : Finset Nat) (ps : List KeyPart) : Prop :=
  s.Nonempty ∧ ∀ d ∈ s, ∃ D, P.definitions[d]? = some D ∧ D.key ≠ [] ∧ D.keyParts = some ps

/-- A measure is well formed: a dimension is not empty, of measures of the program with a dimension
of their own, with exponents from -1,024 to 1,024. -/
def Meas.WF (P : Program) : Meas → Prop
  | .ratio => True
  | .dimension d =>
    d ≠ 0 ∧ ∀ m ∈ d.support, P.measures[m]? = some .own ∧ -1024 ≤ d m ∧ d m ≤ 1024

def RangeOf.WF (P : Program) : RangeOf → Prop
  | .measure m => m.WF P
  | _ => True

def Part.WF (P : Program) : Part → Prop
  | .measure m => m.WF P
  | _ => True

/-- A part of a key is well formed; a range is of numbers or of amounts of a measure. -/
def KeyPart.WF (P : Program) : KeyPart → Prop
  | .plain h => h.WF P
  | .range .number => True
  | .range (.measure m) => m.WF P
  | .range _ => False

def KeyPart.IsRange : KeyPart → Prop
  | .range _ => True
  | _ => False

/-- An element type is well formed in a scope whose definition is `D`. -/
def Elem.WF (P : Program) (D : Nat) : Elem → Prop
  | .measure m => m.WF P
  | .range r => r.WF P
  | .inst s => s.Nonempty ∧ ∀ d ∈ s, d < P.definitions.length
  | .row d => d = D ∧ d < P.definitions.length
  | _ => True

/-- A type is well formed: a table with keys is of definitions that each declare a key whose parts
have its types; of the parts of a key only the last is a range, so that rows with one key but
for a range are in one order. -/
def Ty.WF (P : Program) (D : Nat) : Ty → Prop
  | .elem e => e.WF P D
  | .list e => e.WF P D
  | .keyed s ps =>
    KeyParts P s ps ∧ (∀ p ∈ ps, p.WF P) ∧ ∀ p ∈ ps.dropLast, ¬ p.IsRange

/-! ## The types of the primitives -/

/-- The type of the sum or the difference of two operands. A number plus or minus a ratio has no
type: it is ambiguous (`n * (100% + r)` or `n + n * r`). -/
noncomputable def addType : Elem → Elem → Option Elem
  | .measure .ratio, .measure .ratio => some (.measure .ratio)
  | a, b =>
    match a.kind?, b.kind? with
    | some (.dim d), some (.dim e) => if d = e then some (Elem.ofDim d) else none
    | _, _ => none

noncomputable def mulType (a b : Elem) : Option Elem :=
  match a.kind?, b.kind? with
  | some .ratio, some .ratio => some (.measure .ratio)
  | some .ratio, some (.dim d) => some (Elem.ofDim d)
  | some (.dim d), some .ratio => some (Elem.ofDim d)
  | some (.dim d), some (.dim e) => some (Elem.ofDim (d + e))
  | _, _ => none

/-- A ratio is not divided by a measure of a dimension. -/
noncomputable def divType (a b : Elem) : Option Elem :=
  match a.kind?, b.kind? with
  | some .ratio, some .ratio => some (.measure .ratio)
  | some (.dim d), some .ratio => some (Elem.ofDim d)
  | some .ratio, some (.dim e) => if e = 0 then some (.measure .ratio) else none
  | some (.dim d), some (.dim e) => some (Elem.ofDim (d - e))
  | _, _ => none

/-- A power: an amount of a dimension takes a literal whole exponent. -/
noncomputable def powType (a b : Elem) (lit : Option ℚ) : Option Elem :=
  match a.kind?, b.kind? with
  | some (.dim d), some (.dim e) =>
    if e ≠ 0 then none
    else if d = 0 then some .number
    else
      match lit with
      | some q => if q.den = 1 then some (Elem.ofDim (q.num • d)) else none
      | none => none
  | some (.dim d), some .ratio => if d = 0 then some .number else none
  | some .ratio, some (.dim e) => if e = 0 then some (.measure .ratio) else none
  | some .ratio, some .ratio => some (.measure .ratio)
  | _, _ => none

/-- The kind of the operands of a rounding, with or without a step. -/
noncomputable def roundType : List Elem → Option Elem
  | [a] =>
    match a.kind? with
    | some .ratio => some (.measure .ratio)
    | some (.dim d) => some (Elem.ofDim d)
    | none => none
  | [a, s] =>
    match a.kind?, s.kind? with
    | some .ratio, some .ratio => some (.measure .ratio)
    | some (.dim d), some (.dim e) => if d = e then some (Elem.ofDim d) else none
    | _, _ => none
  | _ => none

/-- The type of a primitive on operands of these types, with the value of an operand that is a
number literal. -/
noncomputable def opType (op : Op) (args : List (Elem × Option ℚ)) : Option Elem :=
  match op, args with
  | .add, [(a, _), (b, _)] => addType a b
  | .sub, [(a, _), (b, _)] => addType a b
  | .mod, [(.number, _), (.number, _)] => some .number
  | .mul, [(a, _), (b, _)] => mulType a b
  | .div, [(a, _), (b, _)] => divType a b
  | .pow, [(a, _), (b, l)] => powType a b l
  | .abs, [(a, _)] => roundType [a]
  | .round, _ => roundType (args.map (·.1))
  | .floor, _ => roundType (args.map (·.1))
  | .ceil, _ => roundType (args.map (·.1))
  | .sqrt, [(.number, _)] => some .number
  | .sin, [(.number, _)] => some .number
  | .cos, [(.number, _)] => some .number
  | .tan, [(.number, _)] => some .number
  | .asin, [(.number, _)] => some .number
  | .acos, [(.number, _)] => some .number
  | .atan, [(.number, _)] => some .number
  | .log, [(.number, _)] => some .number
  | .exp, [(.number, _)] => some .number
  | .lt, [(a, _), (b, _)] => if a = b ∧ a.Ordered then some .boolean else none
  | .le, [(a, _), (b, _)] => if a = b ∧ a.Ordered then some .boolean else none
  | .gt, [(a, _), (b, _)] => if a = b ∧ a.Ordered then some .boolean else none
  | .ge, [(a, _), (b, _)] => if a = b ∧ a.Ordered then some .boolean else none
  | .is, [(a, _), (b, _)] =>
    if a = b ∧ (a = .boolean ∨ a = .text ∨ a.Ordered) then some .boolean else none
  | .not, [(.boolean, _)] => some .boolean
  | .toNumber, [(.measure .ratio, _)] => some .number
  | .toRatio, [(.number, _)] => some (.measure .ratio)
  | .textLength, [(.text, _)] => some .number
  | _, _ => none

/-! ## Scopes and typing -/

/-- The element types of the arguments of a goal: booleans, numbers, texts, amounts and ranges. -/
def Elem.IsArgument : Elem → Prop
  | .inst _ => False
  | .row _ => False
  | _ => True

/-- A scope: the current definition and the types of the binders in scope, the nearest first. -/
structure Scope where
  definition : Nat
  binders : List Ty

def Scope.push (Γ : Scope) (t : Ty) : Scope := { Γ with binders := t :: Γ.binders }

/-- The declared type of a member of a definition. -/
def Program.memberTy (P : Program) (d l : Nat) : Option Ty :=
  ((P.definitions[d]?).bind (·.member l)).map (·.ty)

/-- The dimension of a combination of measures to exponents. -/
noncomputable def Program.combDim (P : Program) (fs : List (Nat × Int)) : Dimension :=
  (fs.map fun f => f.2 • P.dim f.1).sum

def Expr.lit? : Expr → Option ℚ
  | .number q => some q
  | _ => none

def Expr.IsGiven : Expr → Prop
  | .given .. => True
  | _ => False

/-- `Γ ⊢ e : T`. -/
inductive Typed (P : Program) : Scope → Expr → Ty → Prop where
  /-- Where a rule needs an expression of a type, one of a smaller type serves. -/
  | sub {Γ : Scope} {e : Expr} {T' T : Ty} (h : Typed P Γ e T') (hs : Ty.Sub T' T)
      (hw : Ty.WF P Γ.definition T) : Typed P Γ e T
  | boolean {Γ : Scope} {b : Bool} : Typed P Γ (.boolean b) (.elem .boolean)
  | number {Γ : Scope} {q : ℚ} (h : Fits q) : Typed P Γ (.number q) (.elem .number)
  | text {Γ : Scope} {s : List Nat} (h : s.length < 2 ^ bits)
      (hs : ∀ x ∈ s, x < 0xD800 ∨ (0xDFFF < x ∧ x < 0x110000)) :
      Typed P Γ (.text s) (.elem .text)
  /-- `given` has the declared type of the member it is the expression of, and so has its
  fallback. -/
  | given {Γ : Scope} {l : Nat} {fb : Option Expr} {T : Ty}
      (hT : P.memberTy Γ.definition l = some T) (hw : Ty.WF P Γ.definition T)
      (hf : ∀ f, fb = some f → Typed P Γ f T) :
      Typed P Γ (.given l fb) T
  | name {Γ : Scope} {l : Nat} {T : Ty} (h : P.memberTy Γ.definition l = some T)
      (hw : Ty.WF P Γ.definition T) : Typed P Γ (.name l) T
  | binder {Γ : Scope} {k : Nat} {T : Ty} (h : Γ.binders[k]? = some T) : Typed P Γ (.binder k) T
  | self {Γ : Scope} (hw : Ty.WF P Γ.definition (.elem (.inst {Γ.definition}))) :
      Typed P Γ .self (.elem (.inst {Γ.definition}))
  | project {Γ : Scope} {e : Expr} {l : Nat} {s : Finset Nat} {T : Ty}
      (he : Typed P Γ e (.elem (.inst s)))
      (hm : ∀ d ∈ s, ∃ T', P.memberTy d l = some T' ∧ Ty.Sub T'.callee T)
      (hw : Ty.WF P Γ.definition T) :
      Typed P Γ (.project e l s T) T
  | apply {Γ : Scope} {f n : Nat} {args : List (Nat × Expr)}
      (ha : ∀ a ∈ args, (∃ T, P.memberTy f a.1 = some T) ∧
        (((P.definitions[f]?).bind (·.member a.1)).any (·.expr.IsGiven)))
      (hb : ∀ a ∈ args, ∀ T, P.memberTy f a.1 = some T → Typed P Γ a.2 T)
      (hw : Ty.WF P Γ.definition (.elem (.inst {f}))) :
      Typed P Γ (.apply f n args) (.elem (.inst {f}))
  /-- A unit: each factor an instance with the unit in its table, the factors of one measure naming
  one instance, and a dimension that is not empty. -/
  | unit {Γ : Scope} {fs : List (Expr × Nat × Nat × Int)} {ss : List (Finset Nat)}
      (hne : fs ≠ [])
      (hf : ∀ f ∈ fs, f.2.1 < P.measures.length ∧ f.2.2.2 ≠ 0)
      (hss : ss.length = fs.length)
      (hi : ∀ p ∈ fs.zip ss, Typed P Γ p.1.1 (.elem (.inst p.2)))
      (ht : ∀ p ∈ fs.zip ss, ∀ d ∈ p.2, ((P.definitions[d]?).bind (·.size p.1.2.1 p.1.2.2.1)).isSome)
      (hone : ∀ f ∈ fs, ∀ g ∈ fs, f.2.1 = g.2.1 → f.1 = g.1)
      (hd : P.combDim (fs.map fun f => (f.2.1, f.2.2.2)) ≠ 0)
      (hw : Ty.WF P Γ.definition
        (.elem (.measure (.dimension (P.combDim (fs.map fun f => (f.2.1, f.2.2.2))))))) :
      Typed P Γ (.unit fs)
        (.elem (.measure (.dimension (P.combDim (fs.map fun f => (f.2.1, f.2.2.2))))))
  | prim {Γ : Scope} {op : Op} {es : List Expr} {ts : List Elem} {E : Elem}
      (hl : es.length = ts.length)
      (hts : ∀ p ∈ es.zip ts, Typed P Γ p.1 (.elem p.2))
      (ho : opType op (ts.zip (es.map Expr.lit?)) = some E)
      (hw : Ty.WF P Γ.definition (.elem E)) :
      Typed P Γ (.prim op es) (.elem E)
  | range {Γ : Scope} {lo hi : Expr} {r : RangeOf}
      (hlo : Typed P Γ lo (.elem r.elem)) (hhi : Typed P Γ hi (.elem r.elem)) :
      Typed P Γ (.range lo hi) (.elem (.range r))
  | lower {Γ : Scope} {e : Expr} {r : RangeOf} (h : Typed P Γ e (.elem (.range r))) :
      Typed P Γ (.lower e) (.elem r.elem)
  | upper {Γ : Scope} {e : Expr} {r : RangeOf} (h : Typed P Γ e (.elem (.range r))) :
      Typed P Γ (.upper e) (.elem r.elem)
  | member {Γ : Scope} {x e : Expr} {r : RangeOf} (hx : Typed P Γ x (.elem r.elem))
      (he : Typed P Γ e (.elem (.range r))) : Typed P Γ (.member x e) (.elem .boolean)
  | and {Γ : Scope} {es : List Expr} (h : ∀ e ∈ es, Typed P Γ e (.elem .boolean)) :
      Typed P Γ (.and es) (.elem .boolean)
  | or {Γ : Scope} {es : List Expr} (h : ∀ e ∈ es, Typed P Γ e (.elem .boolean)) :
      Typed P Γ (.or es) (.elem .boolean)
  | choose {Γ : Scope} {d : Expr} {bs : List (Expr × Expr)} {T : Ty}
      (hd : Typed P Γ d T)
      (hc : ∀ b ∈ bs, Typed P Γ b.1 (.elem .boolean))
      (hb : ∀ b ∈ bs, Typed P Γ b.2 T)
      (hw : Ty.WF P Γ.definition T) :
      Typed P Γ (.choose d bs T) T
  | violate {Γ : Scope} {g : Nat} {es : List Expr} {Es : List Elem} {T : Ty}
      (hl : Es.length = es.length) (h : ∀ p ∈ es.zip Es, Typed P Γ p.1 (.elem p.2))
      (ha : ∀ E ∈ Es, E.IsArgument) (hw : Ty.WF P Γ.definition T) :
      Typed P Γ (.violate g es T) T
  | list {Γ : Scope} {es : List Expr} {E : Elem}
      (h : ∀ e ∈ es, Typed P Γ e (.elem E))
      (hw : Ty.WF P Γ.definition (.list E)) :
      Typed P Γ (.list es E) (.list E)
  | append {Γ : Scope} {a b : Expr} {E : Elem}
      (ha : Typed P Γ a (.list E)) (hb : Typed P Γ b (.list E)) (hw : Ty.WF P Γ.definition (.list E)) :
      Typed P Γ (.append a b) (.list E)
  | map {Γ : Scope} {l b : Expr} {E E' : Elem}
      (hl : Typed P Γ l (.list E)) (hb : Typed P (Γ.push (.elem E)) b (.elem E')) :
      Typed P Γ (.map l b) (.list E')
  | filter {Γ : Scope} {l c : Expr} {E : Elem}
      (hl : Typed P Γ l (.list E)) (hc : Typed P (Γ.push (.elem E)) c (.elem .boolean)) :
      Typed P Γ (.filter l c) (.list E)
  | sort {Γ : Scope} {l k : Expr} {E K : Elem} {dir : Direction}
      (hl : Typed P Γ l (.list E)) (hk : Typed P (Γ.push (.elem E)) k (.elem K))
      (ho : K.Ordered) : Typed P Γ (.sort l k dir) (.list E)
  | find {Γ : Scope} {l c : Expr} {E : Elem}
      (hl : Typed P Γ l (.list E)) (hc : Typed P (Γ.push (.elem E)) c (.elem .boolean)) :
      Typed P Γ (.find l c) (.elem E)
  | any {Γ : Scope} {l c : Expr} {E : Elem}
      (hl : Typed P Γ l (.list E)) (hc : Typed P (Γ.push (.elem E)) c (.elem .boolean)) :
      Typed P Γ (.any l c) (.elem .boolean)
  | all {Γ : Scope} {l c : Expr} {E : Elem}
      (hl : Typed P Γ l (.list E)) (hc : Typed P (Γ.push (.elem E)) c (.elem .boolean)) :
      Typed P Γ (.all l c) (.elem .boolean)
  /-- A sum is of a number or of a measure, and is written so that the sum of an empty list is the
  zero of its kind. -/
  | sum {Γ : Scope} {l b : Expr} {E T : Elem}
      (hl : Typed P Γ l (.list E)) (hb : Typed P (Γ.push (.elem E)) b (.elem T))
      (hT : T = .number ∨ ∃ m, T = .measure m) (hw : Ty.WF P Γ.definition (.elem T)) :
      Typed P Γ (.sum l b T) (.elem T)
  | product {Γ : Scope} {l b : Expr} {E T : Elem}
      (hl : Typed P Γ l (.list E)) (hb : Typed P (Γ.push (.elem E)) b (.elem T))
      (hT : T = .number ∨ T = .measure .ratio) :
      Typed P Γ (.product l b) (.elem T)
  | top {Γ : Scope} {l c : Expr} {E : Elem}
      (hl : Typed P Γ l (.list E)) (hc : Typed P Γ c (.elem .number)) :
      Typed P Γ (.top l c) (.list E)
  | first {Γ : Scope} {l : Expr} {E : Elem} (hl : Typed P Γ l (.list E)) :
      Typed P Γ (.first l) (.elem E)
  | last {Γ : Scope} {l : Expr} {E : Elem} (hl : Typed P Γ l (.list E)) :
      Typed P Γ (.last l) (.elem E)
  | unique {Γ : Scope} {l : Expr} {E : Elem} {s : Finset Nat} {ps : List KeyPart}
      (hl : Typed P Γ l (.list E)) (hs : E.instDefs = some s) (hk : KeyParts P s ps) :
      Typed P Γ (.unique l) (.elem .boolean)
  | index {Γ : Scope} {l : Expr} {E : Elem} {s : Finset Nat} {ps : List KeyPart}
      (hl : Typed P Γ l (.list E)) (hs : E.instDefs = some s) (hk : KeyParts P s ps)
      (hw : Ty.WF P Γ.definition (.keyed s ps)) :
      Typed P Γ (.index l) (.keyed s ps)
  | lookup {Γ : Scope} {t : Expr} {ks : List Expr} {s : Finset Nat} {ps : List KeyPart}
      (ht : Typed P Γ t (.keyed s ps)) (hl : ks.length = ps.length)
      (hk : ∀ p ∈ ks.zip ps, Typed P Γ p.1 (.elem p.2.elem))
      (hw : Ty.WF P Γ.definition (.elem (.inst s))) :
      Typed P Γ (.lookup t ks) (.elem (.inst s))

  | isVeto {Γ : Scope} {e : Expr} {T : Ty} (h : Typed P Γ e T) :
      Typed P Γ (.isVeto e) (.elem .boolean)

/-- `T` is the least type of `e` in `Γ`: a typing of `e` that is below every typing of `e`.
An expression may have no least type. -/
def Typed.Least (P : Program) (Γ : Scope) (e : Expr) (T : Ty) : Prop :=
  Typed P Γ e T ∧ ∀ T', Typed P Γ e T' → Ty.Sub T T'

/-- `E0` is the least element type of the operand `l` in `Γ`: `l` is typed at `list E0`, and `E0` is
below every `E'` with `l` typed at `list E'`. The body of a list operator is typed in the scope with a
binder of this type, which serves in every scope with a binder of a type that `l` has. -/
def Typed.LeastElem (P : Program) (Γ : Scope) (l : Expr) (E0 : Elem) : Prop :=
  Typed P Γ l (.list E0) ∧ ∀ E', Typed P Γ l (.list E') → Elem.Sub E0 E'

end Lemma.Ir
