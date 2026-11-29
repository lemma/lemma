module
public import Specification.Ir.Theorems

/-! Types of values and the guarantees of types, of units and of primitives (`CORE.md` 7.13, 8.1 and
12, theorems 1, 6 and 8, and the lemma of the order of ranges). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Occurrences with their scope -/

/-- An expression of a program with its scope, the lengths of its binders and its evidence: the
expression of a member or the size of a unit in the scope of its definition, and its parts, in the
scope that each has (6.1). A binder that stands for an element has the length 0, and one that
stands for the value of a member the length of the `given` of the member (6.3). -/
inductive Occ (P : Program) (A : Annotations) : Nat → Scope → List Nat → Expr → Ann → Prop where
  | member {d : Nat} {D : Definition} {m : MemberDecl} (hD : P.definitions[d]? = some D)
      (hm : m ∈ D.members) : Occ P A d ⟨d, []⟩ [] m.expr (A.member d m.label)
  | size {d : Nat} {D : Definition} {t : Table} {r : UnitRow} (hD : P.definitions[d]? = some D)
      (ht : t ∈ D.tables) (hr : r ∈ t.rows) :
      Occ P A d ⟨d, []⟩ [] r.size (A.size d t.measure r.name)
  /-- The place of the size of a unit, in the size frame of an instance of the definition, which no
  program holds and no type has: it has no parts and no evidence (7.11). -/
  | sizeOf {d : Nat} {D : Definition} {t : Table} {r : UnitRow} (hD : P.definitions[d]? = some D)
      (ht : t ∈ D.tables) (hr : r ∈ t.rows) :
      Occ P A d ⟨d, []⟩ [] (.sizeOf t.measure r.name) (.node 0 0 0 0 [])
  /-- A part of an expression that holds no binder is in the same scope. -/
  | part {d : Nat} {Γ : Scope} {ns : List Nat} {e p : Expr} {a pa : Ann}
      (ho : Occ P A d Γ ns e a) (hp : (p, pa) ∈ e.parts.zip a.parts) (hn : e.bodyOp? = none)
      (hg : ¬ e.IsGiven) : Occ P A d Γ ns p pa
  /-- The list operand of an operator with a body. -/
  | operand {d : Nat} {Γ : Scope} {ns : List Nat} {e l b : Expr} {a al ab : Ann}
      (ho : Occ P A d Γ ns e a) (hb : e.bodyOp? = some (l, b)) (hp : a.parts = [al, ab]) :
      Occ P A d Γ ns l al
  /-- The body of an operator: a binder of the type of an element of the operand. -/
  | body {d : Nat} {Γ : Scope} {ns : List Nat} {e l b : Expr} {a al ab : Ann} {E : Elem}
      (ho : Occ P A d Γ ns e a) (hb : e.bodyOp? = some (l, b)) (hp : a.parts = [al, ab])
      (hT : Typed P Γ l (.list E)) {T₀ : Ty} (hb' : Typed P (Γ.push (.elem E)) b T₀) :
      Occ P A d (Γ.push (.elem E)) (0 :: ns) b ab
  /-- The fallback of a `given`. -/
  | fallback {d : Nat} {Γ : Scope} {ns : List Nat} {l : Nat} {fb : Option Expr} {a pa : Ann}
      {f : Expr} (ho : Occ P A d Γ ns (.given l fb) a)
      (hp : (f, pa) ∈ fb.toList.zip a.parts) : Occ P A d Γ ns f pa

/-! ## Typing of values (7.13) -/

/-- A scalar or a range has the type of an element (7.13): numbers within the limit of exact
arithmetic (8.2), texts as 7.2 says, and the ends of a range of one
kind and in order. -/
def Value.OfElem : Value → Elem → Prop
  | .bool _, .boolean => True
  | .num q, .number => Fits q
  | .amt q m, .measure m' => m = m' ∧ Fits q
  | .text s, .text => s.length < 2 ^ bits ∧ ∀ x ∈ s, x < 0xD800 ∨ (0xDFFF < x ∧ x < 0x110000)
  | .range lo hi, .range r =>
    lo.OfElem r.elem ∧ hi.OfElem r.elem ∧
      ∃ a b, scOf lo = some a ∧ scOf hi = some b ∧ (a.cmp b = some .lt ∨ a.cmp b = some .eq)
  | _, _ => False

/-- A part of a key has the type of its part: a plain part its type, a range part a range of it. -/
def KeyPartOk : Value → KeyPart → Prop
  | v, .plain h => v.OfElem h.elem
  | v, .range h =>
    match h with
    | .number => v.OfElem (.range .number)
    | .measure m => v.OfElem (.range (.measure m))
    | _ => False

/-- Keys have an ordering when, at every position both have, their parts do (7.13): two parts that
are no ranges when both are of one kind, two ranges when their lower ends are ordered, a range and
a part that is none when the lower end is ordered with it. -/
def KeyOrdered (a b : List Value) : Prop :=
  List.Forall₂ (fun x y =>
    match x, y with
    | .range lo _, .range lo' _ => (opCmp lo lo').isSome
    | .range lo _, y => (opCmp lo y).isSome
    | x, .range lo _ => (opCmp x lo).isSome
    | x, y => (opCmp x y).isSome) a b

/-- The row of an instance: exactly the instance of the row definition that a row member of the
instance of the frame makes at a position (5.5, 7.2): the definition, the path of the instance, the
label of the member and the position, and no arguments. -/
def RowOf (P : Program) (Φ : Frame) (i : Instance) : Prop :=
  ∃ (D : Definition) (m : MemberDecl) (j : Nat),
    P.definitions[Φ.instance.definition]? = some D ∧ m ∈ D.members ∧
    m.ty = .list (.row Φ.instance.definition) ∧ 1 ≤ j ∧
    i = .mk Φ.instance.definition (Φ.instance.path ++ [.label m.label, .position j]) []

/-- A type at a frame transports to another: it is smaller, and `row(D)` moves only between frames of
one instance (7.13). -/
def Transports (Φ' Φ : Frame) (T' T : Ty) : Prop :=
  Ty.Sub T' T ∧ ((∃ D, T = .elem (.row D) ∨ T = .list (.row D)) → Φ'.instance = Φ.instance)

mutual

/-- `Φ ⊨ v : T` within `n` (7.13). -/
inductive ValTy (P : Program) (A : Annotations) :
    Frame → Value → Ty → Nat → Prop where
  | scalar {Φ : Frame} {v : Value} {E : Elem} {n : Nat} (h : v.OfElem E) :
      ValTy P A Φ v (.elem E) n
  | list {Φ : Frame} {ts : List Thunk} {E : Elem} {n : Nat} (hl : ts.length ≤ n)
      (h : ∀ t ∈ ts, ThunkTy P A Φ t (.elem E) 0) : ValTy P A Φ (.list ts) (.list E) n
  | keyed {Φ : Frame} {rows : List (Instance × List Value)} {S : Finset Nat} {ps : List KeyPart}
      {n : Nat} (hl : rows.length ≤ n) (hd : Distinct rows)
      (ho : ∀ a ∈ rows, ∀ b ∈ rows, KeyOrdered a.2 b.2)
      (hi : ∀ r ∈ rows, InstTy P A r.1) (hs : ∀ r ∈ rows, r.1.definition ∈ S)
      (hk : ∀ r ∈ rows, List.Forall₂ KeyPartOk r.2 ps) :
      ValTy P A Φ (.keyed rows) (.keyed S ps) n
  /-- A table with keys has the type of the list of its rows (4.2): the rows are the elements. -/
  | keyedList {Φ : Frame} {rows : List (Instance × List Value)} {S : Finset Nat} {n : Nat}
      (hl : rows.length ≤ n) (hi : ∀ r ∈ rows, InstTy P A r.1)
      (hs : ∀ r ∈ rows, r.1.definition ∈ S) : ValTy P A Φ (.keyed rows) (.list (.inst S)) n
  | inst {Φ : Frame} {i : Instance} {S : Finset Nat} {n : Nat} (hi : InstTy P A i)
      (hs : i.definition ∈ S) : ValTy P A Φ (.inst i) (.elem (.inst S)) n
  | row {Φ : Frame} {i : Instance} {D n : Nat} (hi : InstTy P A i) (hd : i.definition = D)
      (hr : RowOf P Φ i) : ValTy P A Φ (.inst i) (.elem (.row D)) n

/-- A thunk has a type at a frame, within `n` (7.13). -/
inductive ThunkTy (P : Program) (A : Annotations) :
    Frame → Thunk → Ty → Nat → Prop where
  | ready {Φ : Frame} {v : Value} {T : Ty} {n : Nat} (h : ValTy P A Φ v T n) :
      ThunkTy P A Φ (.ready v) T n
  | pending {Φ Φ' : Frame} {Γ' : Scope} {ns : List Nat} {d : Nat} {a : Ann} {e : Expr}
      {T' T : Ty} {n : Nat} (hf : FrameTy P A Φ' Γ' ns) (ho : Occ P A d Γ' ns e a)
      (ht : Typed P Γ' e T') (hl : T'.IsSeq → a.length ≤ n) (htr : Transports Φ' Φ T' T) :
      ThunkTy P A Φ (.pending e Φ') T n

/-- An instance is well typed: every argument binds a member with a `given` and has its type within
its length (7.13). -/
inductive InstTy (P : Program) (A : Annotations) : Instance → Prop where
  | mk {d : Nat} {p : Key} {args : List (Nat × Thunk)}
      (hb : ∀ a ∈ args, ∃ (D : Definition) (m : MemberDecl),
        P.definitions[d]? = some D ∧ D.member a.1 = some m ∧ m.expr.IsGiven)
      (hs : ∀ a ∈ args, ∀ (D : Definition) (m : MemberDecl), P.definitions[d]? = some D →
        D.member a.1 = some m → ThunkTy P A ((Instance.mk d p args).frame a.1) a.2 m.ty
          (A.member d a.1).length) :
      InstTy P A (.mk d p args)

/-- A frame is well typed for a scope: the types of the binders are well formed, its instance is a
well-typed instance of the definition of the scope, and it binds each binder to a thunk of its type
within its number (7.13). -/
inductive FrameTy (P : Program) (A : Annotations) :
    Frame → Scope → List Nat → Prop where
  | mk {Φ : Frame} {Γ : Scope} {ns : List Nat}
      (hw : ∀ T ∈ Γ.binders, T.WF P Γ.definition) (hi : InstTy P A Φ.instance)
      (hd : Φ.instance.definition = Γ.definition) (hl : Φ.binders.length = Γ.binders.length)
      (hn : ns.length = Γ.binders.length)
      (hb : ∀ p ∈ Φ.binders.zip (Γ.binders.zip ns), ThunkTy P A Φ p.1 p.2.1 p.2.2) :
      FrameTy P A Φ Γ ns

end

/-- An outcome has type `T` at a frame, within `n`: a value of that type, or any violation (7.13). -/
def OutcomeTy (P : Program) (A : Annotations) (Φ : Frame) (T : Ty) (n : Nat) :
    Outcome → Prop
  | .val v => ValTy P A Φ v T n
  | .violation .. => True

/-! ## Theorem 1: type soundness -/

/-- Every place of an answer that a plan and an accepted request make has a frame well typed for a
scope in which its expression is typed, and its outcome has every type that the expression has, within
its length (12, theorem 1). -/
def TypeSoundness (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) : Prop :=
  Setup c A L → SweepLaw c (c.prog.bound A L.rows) es → ∀ e ∈ es,
    ∃ (d : Nat) (Γ : Scope) (a : Ann) (ns : List Nat),
      Occ c.prog A d Γ ns e.place.expr a ∧
      FrameTy c.prog A e.place.frame Γ ns ∧
      ∀ T, Typed c.prog Γ e.place.expr T →
        OutcomeTy c.prog A e.place.frame T a.length e.outcome

/-! ## Theorem 6: units -/

/-- The amounts that `add`, `sub`, the comparisons and `is` combine or compare are of one measure. -/
def AmountsOfOneMeasure (δ : Precision) : Prop :=
  ∀ op a b m m', (op = .add ∨ op = .sub ∨ op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge ∨ op = .is) →
    (Op.apply δ op [.amt a m, .amt b m']).isSome → m = m'

/-- `round`, `floor` and `ceil` with a step round an amount to a whole multiple of the step of one
measure with it. -/
def StepsOfOneMeasure (δ : Precision) : Prop :=
  ∀ op a s m m', (op = .round ∨ op = .floor ∨ op = .ceil) →
    (Op.apply δ op [.amt a m, .amt s m']).isSome → m = m'

/-- A `mul`, `div` or `pow` with an amount of a dimension gives a number when the computed dimension
is empty, and otherwise an amount of that dimension, whose number is the exact product, quotient or
power of the numbers. -/
def DimensionsAdd (δ : Precision) : Prop :=
  (∀ a b d e, ∀ r, Op.apply δ .mul [make (.num a) d, make (.num b) e] = some r →
    r = .error .beyondExact ∨ r = .ok (make (.num (a * b)) (d + e))) ∧
  (∀ a b d e, b ≠ 0 → ∀ r, Op.apply δ .div [make (.num a) d, make (.num b) e] = some r →
    r = .error .beyondExact ∨ r = .ok (make (.num (a / b)) (d - e))) ∧
  (∀ a (n : Int) d, d ≠ 0 → ∀ r, Op.apply δ .pow [make (.num a) d, .num n] = some r →
    r = .error .beyondExact ∨ r = .error .divisionByZero ∨
      r = .ok (make (.num (a ^ n)) (n • d)))

/-- A product of sizes to their exponents is positive when no size is, and a unit of a size that is
not greater than zero is a violation: of every outcome of `unitOut` that is a value, every size is
greater than zero and the value is the product. -/
def UnitProducts : Prop :=
  ∀ c Φ names exps dim vs qs v, vs.mapM numOf = some qs → unitOut c Φ names exps dim vs = some (.val v) →
    (∀ q ∈ qs, 0 < q) ∧ ∃ p, unitProduct 1 (qs.zip exps) = .ok p ∧ v = .amt p (.dimension dim)

/-- A supplied amount is the number times the product of the sizes, and no size is not greater than
zero. -/
def SuppliedProducts : Prop :=
  ∀ c Φ names n exps dim vs qs v, vs.mapM numOf = some qs →
    suppliedOut c Φ names n exps dim vs = some (.val v) →
    (∀ q ∈ qs, 0 < q) ∧ ∃ p, suppliedProduct n (qs.zip exps) = .ok p ∧
      v = .amt p (if exps = [] then .ratio else .dimension dim)

/-- An amount written as `n` of a unit, divided by that unit, is `n`. -/
def AmountOverUnit (δ : Precision) : Prop :=
  ∀ n q d, Fits n → Fits q → Fits (n * q) → 0 < q →
    Op.apply δ .div [make (.num (n * q)) d, make (.num q) d] = some (.ok (.num n))

/-- Every size that evaluation uses is that of the unit the expression names, read in the instance it
names, is greater than zero, and for a combination is the product of such sizes to their
exponents. -/
def UnitSizes (c : Ctx) (es : List Entry) : Prop :=
  ∀ e ∈ es, ∀ Φ fs q m, e.place = ⟨Φ, .unit fs⟩ → e.outcome = .val (.amt q m) →
    ∃ qs : List ℚ, qs.length = fs.length ∧ (∀ s ∈ qs, 0 < s) ∧
      (∀ p ∈ fs.zip qs, ∃ (j : Instance) (D : Definition) (sz : Expr) (v : Value),
        Memo.ofEntries es ⟨Φ, p.1.1⟩ = some (.val (.inst j)) ∧
        c.prog.definitions[j.definition]? = some D ∧ D.size p.1.2.1 p.1.2.2.1 = some sz ∧
        Memo.ofEntries es ⟨j.sizeFrame, sz⟩ = some (.val v) ∧ numOf v = some p.2) ∧
      unitProduct 1 (qs.zip (fs.map fun f => f.2.2.2)) = .ok q

/-- The units of the program: the tables of every measure of a dimension of its own are linked by
units of one name and one constant size. -/
def TablesLinked (P : Program) (A : Annotations) : Prop :=
  WellTyped P A → ∀ m, P.measures[m]? = some .own → P.Linked m

/-! ## Theorem 8: the primitive contract (8.1) -/

/-- The operands of a primitive are values of the types of its operator, with the literal that each
is, if it is one. -/
def Operands (vs : List Value) (ts : List Elem) (ls : List (Option ℚ)) : Prop :=
  vs.length = ts.length ∧ ts.length = ls.length ∧ (∀ p ∈ vs.zip ts, p.1.OfElem p.2) ∧
    ∀ p ∈ vs.zip ls, ∀ q, p.2 = some q → p.1 = .num q

/-- **Soundness**: a primitive applied to operands of the types the operator table admits returns a
value of the type that the table gives, or a violation. -/
def PrimitiveSound (δ : Precision) : Prop :=
  ∀ op vs ts ls E, Operands vs ts ls → opType op (ts.zip ls) = some E →
    ∃ r, Op.apply δ op vs = some r ∧ ∀ v, r = .ok v → v.OfElem E

/-- **Definition**, for the rational arithmetic: exact in ℚ, with the violation beyond the limit and the
violation of a division by zero (8.2). -/
def ExactArithmetic (δ : Precision) : Prop :=
  (∀ a b, Op.apply δ .add [.num a, .num b] = some (exact .num 0 (a + b))) ∧
  (∀ a b, Op.apply δ .sub [.num a, .num b] = some (exact .num 0 (a - b))) ∧
  (∀ a b, Op.apply δ .mul [.num a, .num b] = some (exact .num 0 (a * b))) ∧
  (∀ a b, Op.apply δ .div [.num a, .num b] = some (divided .num 0 (a / b) b)) ∧
  (∀ a b, Op.apply δ .mod [.num a, .num b] = some (divided .num 0 (a - b * ⌊a / b⌋) b))

/-- **Definition**, for an approximate function: the result of 8.3. -/
def ApproximateIsDefined (δ : Precision) : Prop :=
  ∀ op a, (op = .sqrt ∨ op = .sin ∨ op = .cos ∨ op = .tan ∨ op = .asin ∨ op = .acos ∨ op = .atan ∨
    op = .log ∨ op = .exp) → Op.apply δ op [.num a] = some (approximate δ .num op a 0)

/-- A flat value, which holds no thunk: a boolean, a number, a text, an amount, or a range of two
flat values (8.1). -/
def Value.Flat : Value → Prop
  | .bool _ => True
  | .num _ => True
  | .amt _ _ => True
  | .text _ => True
  | .range lo hi => lo.Flat ∧ hi.Flat
  | _ => False

/-- **Flatness**: a primitive returns a flat value, and a typed value when its operands are typed
values (8.1). -/
def PrimitiveFlat (δ : Precision) : Prop :=
  (∀ op vs v, Op.apply δ op vs = some (.ok v) → v.Flat) ∧
  ∀ op vs v, (∀ x ∈ vs, ∃ E, x.OfElem E) → Op.apply δ op vs = some (.ok v) → ∃ E, v.OfElem E

/-! ## The order of ranges -/

/-- Every range value that a reachable place yields or stores has `operand(lo) ≤ operand(hi)`. -/
def RangeOrder (es : List Entry) : Prop :=
  ∀ e ∈ es, ∀ v, e.outcome = .val v → (∀ lo hi, v = .range lo hi → ∃ a b, scOf lo = some a ∧
    scOf hi = some b ∧ (a.cmp b = some .lt ∨ a.cmp b = some .eq)) ∧
    (∀ ts t lo hi, v = .list ts → t ∈ ts → t = .ready (.range lo hi) →
      ∃ a b, scOf lo = some a ∧ scOf hi = some b ∧ (a.cmp b = some .lt ∨ a.cmp b = some .eq))

end Lemma.Ir
