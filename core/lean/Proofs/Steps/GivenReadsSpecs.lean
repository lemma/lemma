module
public import Proofs.Steps.GivenSpecs
public import Specification.Link.Reads

/-! Package F2: the statements about the reading of a supplied value that the proofs of this package
prove, in the form that is true.

`ReadsSupAt` of `Specification/Link/Steps.lean` says that a reading adds at most
`15 + 4 * max rs'.dedup.length o'.listLen` cells when it ends, and at most 15 when it needs a place.
Both are false for a supplied list (see the report of the package): the elements of a list are read
one after the other, each interns its value before the next is read, so that

* a `Need` of the place of the last element comes after the cells of all the elements before it, and
* a list whose last element is an amount that exceeds the limit of exact arithmetic is a violation
  (`listLen = 0`) after the cells of all the amounts before it.

`ReadsSupAtF` is `ReadsSupAt` with the growth of the heap bounded by the number of cells that the
value of the request is worth (`ReqVal.cost`), which is what `Heap::push` needs (the room) and what
`Ctx.RequestRepresentable` bounds (`rv.cost + 64 ≤ 2^32`). Everything else is as in `ReadsSupAt`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-! The member of the `given` exists in the definition of the instance (the rule of `given` has
found it): the ranks that the evidence has at the spots outside the program are not those of the
Rust (`AnnRep` is for the spots of the program), and a unit is compared with the rank of the member. -/

/-- `reads_amount`, for a measure that is a named one (`Meas.Named`: a dimension of an `i64`).
`Shape.amount` gives `factorsDim fs = dim` for any `dim` (`Dimension` is `Nat →₀ Int`);
`factors_dimension_narrow` fails when an exponent of the dimension of the factors does not fit an
`i64`. The measure of the element type of the member has a dimension that is a `Vec` of
`(Usize, I64)` (`MeasRep`), which `gvr_measRep_named` turns into `Named`. -/
def Helper.readsAmountNamed : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (s : eval.given.Sup) (n : math.rationals.Rational)
    (fs : Slice eval.request.ReqFactor) (Φ : Frame) (I : Instance) (l : Nat) (Tm : Ty) (M' : Meas)
    (nq : ℚ) (fl : List (Key × Nat × Nat × Int)),
    StepEnvCore ctx heap c L memo es → SizeNodes ctx c →
    (∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m) →
    SupRep ctx.program.exprs.nodes.val heap.cells.val s Φ I l Tm →
    Rational.Valid n → Rational.toQ n = nq →
    List.Forall₂ (ReqFactorRep heap.cells.val) fs.val fl →
    Shape c I.definition l (.elem (.measure M')) (.amount nq fl) →
    M'.Named →
    (ReqVal.amount nq fl).cost + 64 ≤ 2 ^ 32 →
    heap.cells.val.length + (ReqVal.amount nq fl).cost + 8 < Usize.max → CellsSmall heap →
    ReadsSupAtF ctx heap c es Φ I l Tm (.elem (.measure M')) (.amount nq fl)
      (eval.given.reads_amount ctx heap memo s n fs)

/-! ## `Shape` -/

/-- `shape_leaf` decides `Shape` for an element type that is no range. -/
def GvShapeLeaf : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (s : eval.given.Sup) (e : ir.syntax.Elem)
    (id : Usize) (rvR : eval.request.ReqVal) (Φ : Frame) (I : Instance) (l : Nat) (Tm : Ty)
    (E : Elem) (rv : ReqVal),
    StepEnvCore ctx heap c L memo es →
    (∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m) →
    SupRep ctx.program.exprs.nodes.val heap.cells.val s Φ I l Tm → ElemRep e E → (∀ r, E ≠ .range r) →
    ctx.request.values.val[id.val]? = some rvR →
    ReqValRep ctx.request.values.val heap.cells.val id.val rv → rv.cost + 64 ≤ 2 ^ 32 →
    ∃ b, eval.given.shape_leaf ctx heap s e rvR = .ok b ∧
      (b = true ↔ Shape c I.definition l (.elem E) rv)

/-- `shape_elem` decides `Shape` for an element type, a range included. -/
def GvShapeElem : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (s : eval.given.Sup) (e : ir.syntax.Elem)
    (id : Usize) (rvR : eval.request.ReqVal) (Φ : Frame) (I : Instance) (l : Nat) (Tm : Ty)
    (E : Elem) (rv : ReqVal),
    StepEnvCore ctx heap c L memo es →
    (∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m) →
    SupRep ctx.program.exprs.nodes.val heap.cells.val s Φ I l Tm → ElemRep e E →
    ctx.request.values.val[id.val]? = some rvR →
    ReqValRep ctx.request.values.val heap.cells.val id.val rv → rv.cost + 64 ≤ 2 ^ 32 →
    ∃ b, eval.given.shape_elem ctx heap s e rvR = .ok b ∧
      (b = true ↔ Shape c I.definition l (.elem E) rv)

/-- `shape_top` decides `Shape` for the type of the member. -/
def GvShapeTop : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (s : eval.given.Sup)
    (id : Usize) (rvR : eval.request.ReqVal) (Φ : Frame) (I : Instance) (l : Nat) (T : Ty)
    (rv : ReqVal),
    StepEnvCore ctx heap c L memo es →
    (∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m) →
    SupRep ctx.program.exprs.nodes.val heap.cells.val s Φ I l T →
    ctx.request.values.val[id.val]? = some rvR →
    ReqValRep ctx.request.values.val heap.cells.val id.val rv → rv.cost + 64 ≤ 2 ^ 32 →
    ∃ b, eval.given.shape_top ctx heap s rvR = .ok b ∧ (b = true ↔ Shape c I.definition l T rv)

end Lemma.Link
