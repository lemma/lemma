module
public import Specification.Ir.Theorems

/-! Types of values and the guarantees of types, of units and of primitives (theorems 1,
6 and 8, and the lemma of the order of ranges). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Occurrences with their scope -/

/-- An expression of a program with its scope, the lengths of its binders and its evidence: the
expression of a member or the size of a unit in the scope of its definition, and its parts, in the
scope that each has. A binder that stands for an element has the length 0, and one that
stands for the value of a member the length of the `given` of the member. -/
inductive Occ (P : Program) (A : Annotations) : Nat → Scope → List Nat → Expr → Ann → Prop where
  | member {d : Nat} {D : Definition} {m : MemberDecl} (hD : P.definitions[d]? = some D)
      (hm : m ∈ D.members) : Occ P A d ⟨d, []⟩ [] m.expr (A.member d m.label)
  | size {d : Nat} {D : Definition} {t : Table} {r : UnitRow} (hD : P.definitions[d]? = some D)
      (ht : t ∈ D.tables) (hr : r ∈ t.rows) :
      Occ P A d ⟨d, []⟩ [] r.size (A.size d t.measure r.name)
  /-- The place of the size of a unit, in the size frame of an instance of the definition, which no
  program holds and no type has: it has no parts and no evidence. -/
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

/-! ## Typing of values -/

/-- A scalar or a range has the type of an element: numbers within the limit of exact
arithmetic, texts as `Shape` says, and the ends of a range of one
kind and in order. -/
def Value.OfElem : Value → Elem → Prop
  | .bool _, .boolean => True
  | .num q, .number => Fits q
  | .radical x d, .number => d = 0 ∧ x.within
  | .radical x d, .measure (.dimension e) => d = e ∧ x.within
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

/-- Keys have an ordering when, at every position both have, their parts do: two parts that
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
instance of the frame makes at a position: the definition, the path of the instance, the
label of the member and the position, and no arguments. -/
def RowOf (P : Program) (Φ : Frame) (i : Instance) : Prop :=
  ∃ (D : Definition) (m : MemberDecl) (j : Nat),
    P.definitions[Φ.instance.definition]? = some D ∧ m ∈ D.members ∧
    m.ty = .list (.row Φ.instance.definition) ∧ 1 ≤ j ∧
    i = .mk Φ.instance.definition (Φ.instance.path ++ [.label m.label, .position j]) []

/-- A type at a frame transports to another: it is smaller, and `row(D)` moves only between frames of
one instance. -/
def Transports (Φ' Φ : Frame) (T' T : Ty) : Prop :=
  Ty.Sub T' T ∧ ((∃ D, T = .elem (.row D) ∨ T = .list (.row D)) → Φ'.instance = Φ.instance)

/-- A structural derivation checks element types at every depth. A bounded
derivation also checks each sequence against its annotated length. -/
inductive LengthMode where
  | bounded
  | structural

abbrev LengthMode.fits : LengthMode → Nat → Nat → Prop
  | .bounded => (· ≤ ·)
  | .structural => fun _ _ => True

mutual

/-- `Φ ⊨ v : T` within `n`. -/
inductive ValTyFor (mode : LengthMode) (P : Program) (A : Annotations) :
    Frame → Value → Ty → Nat → Prop where
  | scalar {Φ : Frame} {v : Value} {E : Elem} {n : Nat} (h : v.OfElem E) :
      ValTyFor mode P A Φ v (.elem E) n
  | list {Φ : Frame} {ts : List Thunk} {E : Elem} {n : Nat} (hl : mode.fits ts.length n)
      (h : ∀ t ∈ ts, ThunkTyFor mode P A Φ t (.elem E) 0) : ValTyFor mode P A Φ (.list ts) (.list E) n
  | keyed {Φ : Frame} {rows : List (Instance × List Value)} {S : Finset Nat} {ps : List KeyPart}
      {n : Nat} (hl : mode.fits rows.length n) (hd : Distinct rows)
      (ho : ∀ a ∈ rows, ∀ b ∈ rows, KeyOrdered a.2 b.2)
      (hi : ∀ r ∈ rows, InstTyFor mode P A r.1) (hs : ∀ r ∈ rows, r.1.definition ∈ S)
      (hk : ∀ r ∈ rows, List.Forall₂ KeyPartOk r.2 ps) :
      ValTyFor mode P A Φ (.keyed rows) (.keyed S ps) n
  /-- A table with keys has the type of the list of its rows: the rows are the elements. -/
  | keyedList {Φ : Frame} {rows : List (Instance × List Value)} {S : Finset Nat} {n : Nat}
      (hl : mode.fits rows.length n) (hi : ∀ r ∈ rows, InstTyFor mode P A r.1)
      (hs : ∀ r ∈ rows, r.1.definition ∈ S) : ValTyFor mode P A Φ (.keyed rows) (.list (.inst S)) n
  | inst {Φ : Frame} {i : Instance} {S : Finset Nat} {n : Nat} (hi : InstTyFor mode P A i)
      (hs : i.definition ∈ S) : ValTyFor mode P A Φ (.inst i) (.elem (.inst S)) n
  | row {Φ : Frame} {i : Instance} {D n : Nat} (hi : InstTyFor mode P A i) (hd : i.definition = D)
      (hr : RowOf P Φ i) : ValTyFor mode P A Φ (.inst i) (.elem (.row D)) n

/-- A thunk has a type at a frame, within `n`. -/
inductive ThunkTyFor (mode : LengthMode) (P : Program) (A : Annotations) :
    Frame → Thunk → Ty → Nat → Prop where
  | ready {Φ : Frame} {v : Value} {T : Ty} {n : Nat} (h : ValTyFor mode P A Φ v T n) :
      ThunkTyFor mode P A Φ (.ready v) T n
  | pending {Φ Φ' : Frame} {Γ' : Scope} {ns : List Nat} {d : Nat} {a : Ann} {e : Expr}
      {T' T : Ty} {n : Nat} (hf : FrameTyFor mode P A Φ' Γ' ns) (ho : Occ P A d Γ' ns e a)
      (ht : Typed P Γ' e T') (hl : T'.IsSeq → mode.fits a.length n) (htr : Transports Φ' Φ T' T) :
      ThunkTyFor mode P A Φ (.pending e Φ') T n

/-- An instance is well typed: every argument binds a member with a `given` and has its type within
its length. -/
inductive InstTyFor (mode : LengthMode) (P : Program) (A : Annotations) : Instance → Prop where
  | mk {d : Nat} {p : Key} {args : List (Nat × Thunk)}
      (hb : ∀ a ∈ args, ∃ (D : Definition) (m : MemberDecl),
        P.definitions[d]? = some D ∧ D.member a.1 = some m ∧ m.expr.IsGiven)
      (hs : ∀ a ∈ args, ∀ (D : Definition) (m : MemberDecl), P.definitions[d]? = some D →
        D.member a.1 = some m → ThunkTyFor mode P A ((Instance.mk d p args).frame a.1) a.2 m.ty
          (A.member d a.1).length) :
      InstTyFor mode P A (.mk d p args)

/-- A frame is well typed for a scope: the types of the binders are well formed, its instance is a
well-typed instance of the definition of the scope, and it binds each binder to a thunk of its type
within its number. -/
inductive FrameTyFor (mode : LengthMode) (P : Program) (A : Annotations) :
    Frame → Scope → List Nat → Prop where
  | mk {Φ : Frame} {Γ : Scope} {ns : List Nat}
      (hw : ∀ T ∈ Γ.binders, T.WF P Γ.definition) (hi : InstTyFor mode P A Φ.instance)
      (hd : Φ.instance.definition = Γ.definition) (hl : Φ.binders.length = Γ.binders.length)
      (hn : ns.length = Γ.binders.length)
      (hb : ∀ p ∈ Φ.binders.zip (Γ.binders.zip ns), ThunkTyFor mode P A Φ p.1 p.2.1 p.2.2) :
      FrameTyFor mode P A Φ Γ ns

end

/-- An outcome has type `T` at a frame, within `n`: a value of that type, or any violation. -/
def OutcomeTyFor (mode : LengthMode) (P : Program) (A : Annotations) (Φ : Frame) (T : Ty) (n : Nat) :
    Outcome → Prop
  | .val v => ValTyFor mode P A Φ v T n
  | .violation .. => True

abbrev ValTy := ValTyFor .bounded
namespace ValTy
export ValTyFor (scalar list keyed keyedList inst row)
end ValTy

abbrev ThunkTy := ThunkTyFor .bounded
namespace ThunkTy
export ThunkTyFor (ready pending)
end ThunkTy

abbrev InstTy := InstTyFor .bounded
namespace InstTy
export InstTyFor (mk)
end InstTy

abbrev FrameTy := FrameTyFor .bounded
namespace FrameTy
export FrameTyFor (mk)
end FrameTy

abbrev OutcomeTy := OutcomeTyFor .bounded

/-! ## Theorem 1: type soundness -/

/-- Every place of an answer that a plan and an accepted request make has a frame well typed for a
scope in which its expression is an occurrence, and its outcome has every type that the expression
has, within its length. Its expression is typed, unless it is the size of a unit (`sizeOf`), which is
no part of a program and has no type (theorem 1). -/
def TypeSoundness (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) : Prop :=
  Setup c A L → SweepLaw c (c.prog.bound A L.rows) es → ∀ e ∈ es,
    ∃ (d : Nat) (Γ : Scope) (a : Ann) (ns : List Nat),
      Occ c.prog A d Γ ns e.place.expr a ∧
      FrameTy c.prog A e.place.frame Γ ns ∧
      (∀ T, Typed c.prog Γ e.place.expr T →
        OutcomeTy c.prog A e.place.frame T a.length e.outcome) ∧
      ((∀ m u, e.place.expr ≠ .sizeOf m u) → ∃ T, Typed c.prog Γ e.place.expr T)

/-- The length holds for every well-typed frame, reachable or not: in an answer that a plan and an
accepted request make, swept or not, a place whose frame is well typed for a scope, whose expression
is an occurrence in it and is typed `T`, has an outcome of type `T` within its length (12, theorem 1). -/
def LengthSoundness (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) : Prop :=
  Setup c A L → IsAnswer c es → ∀ e ∈ es,
    ∀ (d : Nat) (Γ : Scope) (a : Ann) (ns : List Nat),
      Occ c.prog A d Γ ns e.place.expr a →
      FrameTy c.prog A e.place.frame Γ ns →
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

/-- An amount written as `n` of a unit is the expression `n` times the unit (`mul [number n, unit fs]`),
and divided by that unit it is `n`: when the places of `n`, of the unit and of the product
are values in a memo, `n` fits, and the steps of the unit, of the product and of the quotient hold in
it, the quotient is the number `n`. -/
def AmountOverUnit : Prop :=
  ∀ (c : Ctx) (M : Memo) (Φ : Frame) (n : ℚ) (fs : List (Expr × Nat × Nat × Int)) (u a : Value)
    (o : Outcome) (ru rm rd : List Place), Fits n →
    M ⟨Φ, .number n⟩ = some (.val (.num n)) →
    M ⟨Φ, .unit fs⟩ = some (.val u) → Step c M ⟨Φ, .unit fs⟩ ru (.val u) →
    M ⟨Φ, .prim .mul [.number n, .unit fs]⟩ = some (.val a) →
    Step c M ⟨Φ, .prim .mul [.number n, .unit fs]⟩ rm (.val a) →
    Step c M ⟨Φ, .prim .div [.prim .mul [.number n, .unit fs], .unit fs]⟩ rd o →
    o = .val (.num n)

/-- Each factor uses the exact positive size from the named row of its own instance.
The resulting magnitude is the product, including for irrational sizes. -/
def UnitSizes (c : Ctx) (es : List Entry) : Prop :=
  ∀ e ∈ es, ∀ Φ fs result, e.place = ⟨Φ, .unit fs⟩ → e.outcome = .val result →
    ∃ qs : List ℝ, qs.length = fs.length ∧ (∀ s ∈ qs, 0 < s) ∧
      (∀ p ∈ fs.zip qs, ∃ (j : Instance) (D : Definition) (sz : Expr) (v : Value),
        Memo.ofEntries es ⟨Φ, p.1.1⟩ = some (.val (.inst j)) ∧
        c.prog.definitions[j.definition]? = some D ∧ D.size p.1.2.1 p.1.2.2.1 = some sz ∧
        Memo.ofEntries es ⟨j.sizeFrame, sz⟩ = some (.val v) ∧ v.magnitude = some p.2) ∧
      result.magnitude = some ((qs.zip (fs.map fun f => f.2.2.2)).map fun p => p.1 ^ p.2).prod

/-- The units of the program: the tables of every measure of a dimension of its own are linked by
units of one name and one constant size. -/
def TablesLinked (P : Program) (A : Annotations) : Prop :=
  WellTyped P A → ∀ m, P.measures[m]? = some .own → P.Linked m

/-- The units of the program: the tables of every derived measure are linked by the units of its
factors, in which the size of each of its rows is written: the size of every row of a table of
a derived measure is of the form `Program.FactorSize` over the factors of the measure. -/
def DerivedTablesLinked (P : Program) (A : Annotations) : Prop :=
  WellTyped P A → ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D →
    ∀ t ∈ D.tables, ∀ fs, P.measures[t.measure]? = some (.derived fs) →
      ∀ r ∈ t.rows, Program.FactorSize fs r.size

/-! ### Theorem 6, bullet 1: an amount of an expression of type `measure(M)` is of `M` -/

/-- A value that an expression of type `measure(M)` gives is an amount of `M` (a corollary of
`TypeSoundness`: `ValTy.scalar` and `Value.OfElem`). -/
def AmountsOfTheirMeasure (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) : Prop :=
  Setup c A L → SweepLaw c (c.prog.bound A L.rows) es → ∀ e ∈ es,
    ∃ (d : Nat) (Γ : Scope) (a : Ann) (ns : List Nat),
      Occ c.prog A d Γ ns e.place.expr a ∧ FrameTy c.prog A e.place.frame Γ ns ∧
      ∀ M, Typed c.prog Γ e.place.expr (.elem (.measure M)) →
        ∀ v, e.outcome = .val v →
          (∃ q, v = .amt q M ∧ Fits q) ∨
          ∃ x d, M = .dimension d ∧ v = .radical x d ∧ x.within

/-! ### Theorem 6, bullet 2: the amounts that a range, `member`, `sum`, `sort` and the keyed operations combine -/

/-- A radical carries its dimension even when that dimension is zero. -/
def Value.scalarMeasures : Value → List Meas
  | .amt _ m => [m]
  | .radical _ d => [.dimension d]
  | _ => []

/-- Collect the measures of both endpoints independently, including mixed representations. -/
def Value.measures : Value → List Meas
  | .range lo hi => lo.scalarMeasures ++ hi.scalarMeasures
  | v => v.scalarMeasures

/-- The measures of the amounts that an outcome is: none for a violation. -/
def Outcome.measures : Outcome → List Meas
  | .val v => v.measures
  | .violation .. => []

/-- The amounts among the outcomes of some places of an answer are of one measure. -/
def ReadsOfOneMeasure (es : List Entry) (ps : List Place) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ ps, ∀ o o', Memo.ofEntries es p = some o → Memo.ofEntries es q = some o' →
    ∀ m ∈ o.measures, ∀ m' ∈ o'.measures, m = m'

/-- The ends of a range are amounts of one measure (the places `lo` and `hi` an entry reads). -/
def RangesOfOneMeasure (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) : Prop :=
  Setup c A L → SweepLaw c (c.prog.bound A L.rows) es → ∀ e ∈ es, ∀ lo hi,
    e.place.expr = .range lo hi → ReadsOfOneMeasure es e.reads

/-- The amount that `member` tests and the ends of its range are of one measure (the places `x` and
`r` an entry reads; the measures of the value of `r` are those of its ends). -/
def MembersOfOneMeasure (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) : Prop :=
  Setup c A L → SweepLaw c (c.prog.bound A L.rows) es → ∀ e ∈ es, ∀ x r,
    e.place.expr = .member x r → ReadsOfOneMeasure es e.reads

/-- The amounts that a sum adds, of the body of every element, are of one measure, and of the
measure of its type when that is one. -/
def SumsOfOneMeasure (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) : Prop :=
  Setup c A L → SweepLaw c (c.prog.bound A L.rows) es → ∀ e ∈ es, ∀ l b ty,
    e.place.expr = .sum l b ty → ReadsOfOneMeasure es e.reads ∧
      ∀ m, ty = .measure m → ∀ p ∈ e.reads, ∀ o, Memo.ofEntries es p = some o →
        ∀ m' ∈ o.measures, m' = m

/-- The keys by which a sort orders are amounts of one measure (the places of the key of every
element an entry reads). -/
def SortsOfOneMeasure (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) : Prop :=
  Setup c A L → SweepLaw c (c.prog.bound A L.rows) es → ∀ e ∈ es, ∀ l k dir,
    e.place.expr = .sort l k dir → ReadsOfOneMeasure es e.reads

/-- The parts of the keys that `unique` and `index` compare, at one position of the keys of two
elements of the list, are amounts of one measure. -/
def KeyedOfOneMeasure (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) : Prop :=
  Setup c A L → SweepLaw c (c.prog.bound A L.rows) es → ∀ e ∈ es, ∀ l,
    (e.place.expr = .unique l ∨ e.place.expr = .index l) →
    ∀ v ts, Memo.ofEntries es ⟨e.place.frame, l⟩ = some (.val v) → v.asList? = some ts →
    ∀ t ∈ ts, ∀ t' ∈ ts, ∀ rt rt' j j' ps ps',
      Forces (Memo.ofEntries es) t rt (.val (.inst j)) →
      Forces (Memo.ofEntries es) t' rt' (.val (.inst j')) →
      keyPlaces c.prog j = some ps → keyPlaces c.prog j' = some ps' →
      ∀ (i : Nat) (p q : Place), ps[i]? = some p → ps'[i]? = some q → ReadsOfOneMeasure es [p, q]

/-- The values that `lookup` matches are amounts of the measure of the part of the key they are
matched with, in every row of the table. -/
def LookupsOfOneMeasure (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) : Prop :=
  Setup c A L → SweepLaw c (c.prog.bound A L.rows) es → ∀ e ∈ es, ∀ t ks,
    e.place.expr = .lookup t ks →
    ∀ rows, Memo.ofEntries es ⟨e.place.frame, t⟩ = some (.val (.keyed rows)) →
      ∀ r ∈ rows, ∀ (i : Nat) (part : Value) (k : Expr), r.2[i]? = some part → ks[i]? = some k →
        ∀ o, Memo.ofEntries es ⟨e.place.frame, k⟩ = some o →
          ∀ m ∈ part.measures, ∀ m' ∈ o.measures, m = m'

/-! ### Theorem 6, bullet 4: the sizes of a supplied amount -/

/-- The amounts that a supplied value holds: itself, the ends of a range, the items of a list. -/
inductive ReqVal.HasAmount : ReqVal → ℚ → List (Key × Nat × Nat × Int) → Prop where
  | here {n : ℚ} {fs : List (Key × Nat × Nat × Int)} : ReqVal.HasAmount (.amount n fs) n fs
  | low {a b : ReqVal} {n : ℚ} {fs : List (Key × Nat × Nat × Int)} (h : a.HasAmount n fs) :
      (ReqVal.range a b).HasAmount n fs
  | high {a b : ReqVal} {n : ℚ} {fs : List (Key × Nat × Nat × Int)} (h : b.HasAmount n fs) :
      (ReqVal.range a b).HasAmount n fs
  | item {xs : List ReqVal} {x : ReqVal} {n : ℚ} {fs : List (Key × Nat × Nat × Int)}
      (hx : x ∈ xs) (h : x.HasAmount n fs) : (ReqVal.list xs).HasAmount n fs

/-- Each size is the exact value of the named row in the instance selected by its path. -/
def SuppliedSizesRead (c : Ctx) (es : List Entry) (fs : List (Key × Nat × Nat × Int))
    (vs : List Value) : Prop :=
  vs.length = fs.length ∧
    ∀ p ∈ fs.zip vs, ∃ (j : Instance) (rs : List Place) (D : Definition) (sz : Expr),
      InstanceAt c (Memo.ofEntries es) p.1.1 j rs ∧
      c.prog.definitions[j.definition]? = some D ∧ D.size p.1.2.1 p.1.2.2.1 = some sz ∧
      Memo.ofEntries es ⟨j.sizeFrame, sz⟩ = some (.val p.2)

/-- The supplied number is scaled by the product of the positive sizes, with their
declared exponents. The exact input values also determine the arithmetic result. -/
def SuppliedAmountAt (c : Ctx) (es : List Entry) (Φ : Frame) (n : ℚ)
    (fs : List (Key × Nat × Nat × Int)) (v : Value) : Prop :=
  ∃ vs qs, SuppliedSizesRead c es fs vs ∧ vs.mapM Value.magnitude = some qs ∧
    qs.length = fs.length ∧ (∀ r ∈ qs, 0 < r) ∧
    suppliedOut c Φ (fs.map fun f => (f.2.1, f.2.2.1)) n
      (fs.map fun f => f.2.2.2) (c.prog.factorsDim fs) vs = some (.val v) ∧
    v.magnitude = some ((n : ℝ) * ((qs.zip (fs.map fun f => f.2.2.2)).map fun p => p.1 ^ p.2).prod) ∧
    v.OfElem (.measure (if fs = [] then .ratio else .dimension (c.prog.factorsDim fs)))

/-- Every supplied amount read as a value has its declared measure and exact magnitude. -/
def SuppliedAmounts (c : Ctx) (es : List Entry) : Prop :=
  ∀ e ∈ es, ∀ Φ l fb n fs v, e.place = ⟨Φ, .given l fb⟩ → Φ.instance.argument l = none →
    c.req (Φ.instance.path ++ [.label l]) = some (.amount n fs) → e.outcome = .val v →
    SuppliedAmountAt c es Φ n fs v

/-- This includes the amounts in supplied lists and ranges that are read as values. -/
def SuppliedSizes (c : Ctx) (es : List Entry) : Prop :=
  ∀ e ∈ es, ∀ Φ l fb rv v, e.place = ⟨Φ, .given l fb⟩ → Φ.instance.argument l = none →
    c.req (Φ.instance.path ++ [.label l]) = some rv → e.outcome = .val v →
    ∀ n fs, rv.HasAmount n fs → ∃ w, SuppliedAmountAt c es Φ n fs w

/-! ## Theorem 8: the primitive contract -/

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
violation of a division by zero. -/
def ExactArithmetic (δ : Precision) : Prop :=
  (∀ a b, Op.apply δ .add [.num a, .num b] = some (exact .num 0 (a + b))) ∧
  (∀ a b, Op.apply δ .sub [.num a, .num b] = some (exact .num 0 (a - b))) ∧
  (∀ a b, Op.apply δ .mul [.num a, .num b] = some (exact .num 0 (a * b))) ∧
  (∀ a b, Op.apply δ .div [.num a, .num b] = some (divided .num 0 (a / b) b)) ∧
  (∀ a b, Op.apply δ .mod [.num a, .num b] = some (divided .num 0 (a - b * ⌊a / b⌋) b))

/-- **Definition**, for unary functions, including exact square roots. -/
def ApproximateIsDefined (δ : Precision) : Prop :=
  ∀ op a, (op = .sqrt ∨ op = .sin ∨ op = .cos ∨ op = .tan ∨ op = .asin ∨ op = .acos ∨ op = .atan ∨
    op = .log ∨ op = .exp) → Op.apply δ op [.num a] =
      some (if op = .sqrt then squareRoot a else approximate δ .num op a 0)

/-- A flat value, which holds no thunk: a boolean, a number, a text, an amount, or a range of two
flat values. -/
def Value.Flat : Value → Prop
  | .bool _ => True
  | .num _ => True
  | .radical _ _ => True
  | .amt _ _ => True
  | .text _ => True
  | .range lo hi => lo.Flat ∧ hi.Flat
  | _ => False

/-- **Flatness**: a primitive returns a flat value, and a typed value when its operands are typed
values. -/
def PrimitiveFlat (δ : Precision) : Prop :=
  (∀ op vs v, Op.apply δ op vs = some (.ok v) → v.Flat) ∧
  ∀ op vs v, (∀ x ∈ vs, ∃ E, x.OfElem E) → Op.apply δ op vs = some (.ok v) → ∃ E, v.OfElem E

/-- **Soundness**, the violations: a primitive never gives `present`, `stated` or `shape`, whatever its
cause, operator and operands. -/
def PrimitiveRequirements : Prop :=
  ∀ (cause : Cause) op vs, cause.requirement op vs ≠ .present ∧
    (∀ T, cause.requirement op vs ≠ .shape T) ∧ ∀ g xs, cause.requirement op vs ≠ .stated g xs

/-- **Soundness**, the ranges: every range a primitive returns has both ends of one kind in order,
`operand(lo) ≤ operand(hi)`. -/
def PrimitiveRanges (δ : Precision) : Prop :=
  ∀ op vs v, Op.apply δ op vs = some (.ok v) → ∀ lo hi, v = .range lo hi →
    ∃ a b, scOf lo = some a ∧ scOf hi = some b ∧ (a.cmp b = some .lt ∨ a.cmp b = some .eq)

/-- **Soundness**, whatever `Op.apply` accepts: every value it returns is flat; when its
operands are values of some types (the premise is needed: `abs` of a number beyond the limit is a
number beyond the limit), it is a value of some type; and every range it returns is a value of a
range type, both ends of that one kind and `operand(lo) ≤ operand(hi)`. There is no premise that
the operands are typed by the operator (`opType`): `mod` and `sqrt` to `exp` of an amount, `div`
of a ratio by an amount, `pow` of an amount by a ratio. -/
def PrimitiveSoundAll (δ : Precision) : Prop :=
  (∀ op vs v, Op.apply δ op vs = some (.ok v) → v.Flat) ∧
  (∀ op vs v, (∀ x ∈ vs, ∃ E, x.OfElem E) → Op.apply δ op vs = some (.ok v) → ∃ E, v.OfElem E) ∧
  ∀ op vs lo hi, Op.apply δ op vs = some (.ok (.range lo hi)) → ∃ r, (Value.range lo hi).OfElem (.range r)

/-- The value of a type that is ordered, or a boolean or a text, the kinds that have an ordering
or a key order. -/
def Elem.HasOrder (E : Elem) : Prop := E.Ordered ∨ E = .boolean ∨ E = .text

/-- **Soundness**, the ordering: on each kind that has one, `compare(a, a)` is `eq`, `compare(b, a)`
is the reverse of `compare(a, b)` and is there for two values of the kind (a total order), and
`a ≤ b` and `b ≤ c` give `a ≤ c`, where `≤` means `lt` or `eq`. -/
def OrderingIsTotalPreorder : Prop :=
  ∀ E : Elem, E.HasOrder →
    (∀ a, a.OfElem E → opCmp a a = some .eq) ∧
    (∀ a b, a.OfElem E → b.OfElem E → ∃ o, opCmp a b = some o ∧ opCmp b a = some o.swap) ∧
    ∀ a b c, a.OfElem E → b.OfElem E → c.OfElem E →
      (opCmp a b = some .lt ∨ opCmp a b = some .eq) →
      (opCmp b c = some .lt ∨ opCmp b c = some .eq) →
      (opCmp a c = some .lt ∨ opCmp a c = some .eq)

/-- A result of exact arithmetic: the number or ratio `k q` of dimension `d` when `q` is within
the limit, and otherwise the violation `withinExactLimit`. -/
def ExactResult (k : ℚ → Sc) (d : Dimension) (q : ℚ) (r : Res) : Prop :=
  (Fits q → r = .ok (make (k q) d)) ∧ (¬ Fits q → r = .error .beyondExact)

/-- A result of a division: the violation `divisorNotZero` for a zero divisor, and otherwise
exact arithmetic. -/
def DividedResult (k : ℚ → Sc) (d : Dimension) (q divisor : ℚ) (r : Res) : Prop :=
  (divisor = 0 → r = .error .divisionByZero) ∧ (divisor ≠ 0 → ExactResult k d q r)

/-- **Definition**, the rational arithmetic, for every row of the operator table: `add` and
`sub` of two numbers (of one dimension) or two ratios, `mul` of the four kinds with the dimensions
added, `div` of the four kinds (the dimensions subtracted), `mod` (floored), and `pow` with an
integer exponent (`x ^ 0` is `1`, a zero base with a negative exponent is `divisorNotZero`), each
exact in ℚ or `withinExactLimit`; every other exponent is the approximate power. -/
def ArithmeticDefined (δ : Precision) : Prop :=
  (∀ a b d, ∃ r, Op.apply δ .add [make (.num a) d, make (.num b) d] = some r ∧
      ExactResult .num d (a + b) r) ∧
  (∀ a b d, ∃ r, Op.apply δ .sub [make (.num a) d, make (.num b) d] = some r ∧
      ExactResult .num d (a - b) r) ∧
  (∀ a b, ∃ r, Op.apply δ .add [.amt a .ratio, .amt b .ratio] = some r ∧
      ExactResult .ratio 0 (a + b) r) ∧
  (∀ a b, ∃ r, Op.apply δ .sub [.amt a .ratio, .amt b .ratio] = some r ∧
      ExactResult .ratio 0 (a - b) r) ∧
  (∀ a b d e, ∃ r, Op.apply δ .mul [make (.num a) d, make (.num b) e] = some r ∧
      ExactResult .num (d + e) (a * b) r) ∧
  (∀ a b d, ∃ r, Op.apply δ .mul [make (.num a) d, .amt b .ratio] = some r ∧
      ExactResult .num d (a * b) r) ∧
  (∀ a b d, ∃ r, Op.apply δ .mul [.amt a .ratio, make (.num b) d] = some r ∧
      ExactResult .num d (a * b) r) ∧
  (∀ a b, ∃ r, Op.apply δ .mul [.amt a .ratio, .amt b .ratio] = some r ∧
      ExactResult .ratio 0 (a * b) r) ∧
  (∀ a b d e, ∃ r, Op.apply δ .div [make (.num a) d, make (.num b) e] = some r ∧
      DividedResult .num (d - e) (a / b) b r) ∧
  (∀ a b d, ∃ r, Op.apply δ .div [make (.num a) d, .amt b .ratio] = some r ∧
      DividedResult .num d (a / b) b r) ∧
  (∀ a b, ∃ r, Op.apply δ .div [.amt a .ratio, .num b] = some r ∧
      DividedResult .ratio 0 (a / b) b r) ∧
  (∀ a b, ∃ r, Op.apply δ .div [.amt a .ratio, .amt b .ratio] = some r ∧
      DividedResult .ratio 0 (a / b) b r) ∧
  (∀ a b, ∃ r, Op.apply δ .mod [.num a, .num b] = some r ∧
      DividedResult .num 0 (a - b * ⌊a / b⌋) b r) ∧
  (∀ (a : ℚ) (n : ℚ) d, n.den = 1 → ∃ r, Op.apply δ .pow [make (.num a) d, .num n] = some r ∧
      (a = 0 ∧ n < 0 → r = .error .divisionByZero) ∧
      (¬ (a = 0 ∧ n < 0) → ExactResult .num (n.num • d) (a ^ n.num) r)) ∧
  (∀ (a n : ℚ), n.den = 1 → ∃ r, Op.apply δ .pow [.num a, .amt n .ratio] = some r ∧
      (a = 0 ∧ n < 0 → r = .error .divisionByZero) ∧
      (¬ (a = 0 ∧ n < 0) → ExactResult .num 0 (a ^ n.num) r)) ∧
  (∀ (a n : ℚ), n.den = 1 → ∃ r, Op.apply δ .pow [.amt a .ratio, .num n] = some r ∧
      (a = 0 ∧ n < 0 → r = .error .divisionByZero) ∧
      (¬ (a = 0 ∧ n < 0) → ExactResult .ratio 0 (a ^ n.num) r)) ∧
  (∀ (a n : ℚ), n.den = 1 → ∃ r, Op.apply δ .pow [.amt a .ratio, .amt n .ratio] = some r ∧
      (a = 0 ∧ n < 0 → r = .error .divisionByZero) ∧
      (¬ (a = 0 ∧ n < 0) → ExactResult .ratio 0 (a ^ n.num) r)) ∧
  (∀ a n, Op.apply δ .pow [.num a, .num n] = some (approximate δ .num .pow a n)) ∧
  (∀ a n, Op.apply δ .pow [.num a, .amt n .ratio] = some (approximate δ .num .pow a n)) ∧
  (∀ a n, Op.apply δ .pow [.amt a .ratio, .num n] = some (approximate δ .ratio .pow a n)) ∧
  (∀ a n, Op.apply δ .pow [.amt a .ratio, .amt n .ratio] = some (approximate δ .ratio .pow a n))

/-- The integers that a rounding of `x` is: `floor` the greatest not above `x`, `ceil` the least
not below, and `round` the nearest, an exact half away from zero. -/
def Op.RoundsTo : Op → ℚ → ℤ → Prop
  | .floor, x, n => (n : ℚ) ≤ x ∧ x < n + 1
  | .ceil, x, n => x ≤ n ∧ (n : ℚ) < x + 1
  | .round, x, n => |x - n| < 1 / 2 ∨ (|x - n| = 1 / 2 ∧ |x| < |(n : ℚ)|)
  | _, _, _ => False

/-- **Definition**, the rounding: `round`, `floor` and `ceil` round to the one integer that
`RoundsTo` says, or with a step `s > 0` to that integer times `s` of the quotient, exact in ℚ with
the limit on the result, of numbers of one dimension and of ratios; a step not greater than zero is the
violation `stepPositive(s)`, with the step as the operand. -/
def RoundingDefined (δ : Precision) : Prop :=
  ∀ op, (op = .round ∨ op = .floor ∨ op = .ceil) →
    (∀ x, ∃! n, op.RoundsTo x n) ∧
    (∀ a d (n : ℤ), op.RoundsTo a n → ∃ r, Op.apply δ op [make (.num a) d] = some r ∧
      ExactResult .num d n r) ∧
    (∀ a (n : ℤ), op.RoundsTo a n → ∃ r, Op.apply δ op [.amt a .ratio] = some r ∧
      ExactResult .ratio 0 n r) ∧
    (∀ a s d (n : ℤ), 0 < s → op.RoundsTo (a / s) n →
      ∃ r, Op.apply δ op [make (.num a) d, make (.num s) d] = some r ∧ ExactResult .num d (n * s) r) ∧
    (∀ a s (n : ℤ), 0 < s → op.RoundsTo (a / s) n →
      ∃ r, Op.apply δ op [.amt a .ratio, .amt s .ratio] = some r ∧ ExactResult .ratio 0 (n * s) r) ∧
    (∀ a s d, s ≤ 0 → Op.apply δ op [make (.num a) d, make (.num s) d] =
      some (.error (.stepNotPositive (make (.num s) d)))) ∧
    (∀ a s, s ≤ 0 → Op.apply δ op [.amt a .ratio, .amt s .ratio] =
      some (.error (.stepNotPositive (.amt s .ratio))))

/-- **Definition**, the comparisons and the equality: of two values of one ordered kind,
`lt`, `le`, `gt` and `ge` follow the ordering (`lt`, `lt` or `eq`, `gt`, `gt` or `eq`), and of two
values of the same kind, `is` agrees with equality in that order. Numeric values
compare by their exact magnitudes, booleans and text by their contents. -/
def ComparisonsDefined (δ : Precision) : Prop :=
  ∀ (E : Elem) x y, x.OfElem E → y.OfElem E →
    (E.Ordered →
      Op.apply δ .lt [x, y] = some (.ok (.bool (decide (opCmp x y = some .lt)))) ∧
      Op.apply δ .le [x, y] =
        some (.ok (.bool (decide (opCmp x y = some .lt ∨ opCmp x y = some .eq)))) ∧
      Op.apply δ .gt [x, y] = some (.ok (.bool (decide (opCmp x y = some .gt)))) ∧
      Op.apply δ .ge [x, y] =
        some (.ok (.bool (decide (opCmp x y = some .gt ∨ opCmp x y = some .eq))))) ∧
    (E.HasOrder → Op.apply δ .is [x, y] = some (.ok (.bool (decide (opCmp x y = some .eq)))))

/-- **Definition**, the rest of the table: `abs`, `not`, `to_number`, `to_ratio` and
`text_length`, the last being the number of code points of its text. -/
def SimpleOperatorsDefined (δ : Precision) : Prop :=
  (∀ a d, Op.apply δ .abs [make (.num a) d] = some (.ok (make (.num |a|) d))) ∧
  (∀ a, Op.apply δ .abs [.amt a .ratio] = some (.ok (.amt |a| .ratio))) ∧
  (∀ b, Op.apply δ .not [.bool b] = some (.ok (.bool (!b)))) ∧
  (∀ q, Op.apply δ .toNumber [.amt q .ratio] = some (.ok (.num q))) ∧
  (∀ q, Op.apply δ .toRatio [.num q] = some (.ok (.amt q .ratio))) ∧
  (∀ s : List Nat, Op.apply δ .textLength [.text s] = some (.ok (.num s.length)))

/-- **Definition**, the approximate functions, for `sqrt` to `exp` and the power with an
exponent that is not whole, on a number `x` and an exponent `y` (`realOf` is the exact real value `f(x)`,
`rounded` the integer nearest to `f(x) · 10^28` over `10^28`): `0 ^ y` with `y < 0` is
`divisorNotZero`; an operand outside the domain is `insideDomain`; in the domain, the result is `f(x)`
itself when it is rational, and otherwise the rounded value when the working precision decides it,
and the violation `precisionEnough` when it does not; each within the limit or `withinExactLimit`. -/
def ApproximateDefined (δ : Precision) : Prop :=
  ∀ (k : ℚ → Sc) op x y,
    (op = .pow ∧ x = 0 ∧ y < 0 → approximate δ k op x y = .error .divisionByZero) ∧
    (¬ (op = .pow ∧ x = 0 ∧ y < 0) → ¬ InDomain op x y →
      approximate δ k op x y = .error .outsideDomain) ∧
    (¬ (op = .pow ∧ x = 0 ∧ y < 0) → InDomain op x y →
      (∀ q : ℚ, (q : ℝ) = realOf op x y → ExactResult k 0 q (approximate δ k op x y)) ∧
      ((¬ ∃ q : ℚ, (q : ℝ) = realOf op x y) →
        (δ op x y → ExactResult k 0 (rounded (realOf op x y)) (approximate δ k op x y)) ∧
        (¬ δ op x y → approximate δ k op x y = .error .precisionNotEnough)))

/-- The rounding of a real number (`rounded`): `N / 10^28` with `N` an integer nearest to the real times
`10^28`; so every number an approximate function gives is a rational, within `1/2 · 10^-28` of the real
value when that is not rational. -/
def RoundedIsNearest : Prop :=
  ∀ f : ℝ, ∃ N : ℤ, rounded f = N / 10 ^ 28 ∧ |f * 10 ^ 28 - N| ≤ 1 / 2

/-- **Definition**, the precision: where the working precision is faithful, the violation
`precisionEnough` is given only when `f(x) · 10^28` is within `10^-100` of a half, or for `tan` where
`cos(x)` is closer to zero than `10^-76`. -/
def PrecisionFailsOnlyNearHalves (δ : Precision) : Prop :=
  Faithful δ → ∀ (k : ℚ → Sc) op x y, approximate δ k op x y = .error .precisionNotEnough →
    (∃ m : ℤ, |realOf op x y * 10 ^ 28 - (m + 1 / 2)| < 1 / 10 ^ 100) ∨
      (op = .tan ∧ |Real.cos x| < 1 / 10 ^ 76)

/-! ## The order of ranges -/

/-- Every range value that a reachable place yields or stores has `operand(lo) ≤ operand(hi)`. -/
def RangeOrder (es : List Entry) : Prop :=
  ∀ e ∈ es, ∀ v, e.outcome = .val v → (∀ lo hi, v = .range lo hi → ∃ a b, scOf lo = some a ∧
    scOf hi = some b ∧ (a.cmp b = some .lt ∨ a.cmp b = some .eq)) ∧
    (∀ ts t lo hi, v = .list ts → t ∈ ts → t = .ready (.range lo hi) →
      ∃ a b, scOf lo = some a ∧ scOf hi = some b ∧ (a.cmp b = some .lt ∨ a.cmp b = some .eq))

end Lemma.Ir
