module
public import Specification.Link.Steps

/-! The reading of a supplied value of a `given` (`eval.given.reads_top`, `reads_elem`,
`reads_leaf`) as refinements of the Lean `ReadsSup`, in the form that is true (package F2-C3).

A reading adds at most the cells that the value of the request is worth (`ReqVal.cost`): the
elements of a list are read one after the other and each interns its value before the next is read.
The exponents of the element type are within `2^40` (`GvDimTy`), and the cost of the value within
`2^32`. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir
open Classical

/-- The exponents of a measure are within `2^40`. -/
def GvDimMeas : Meas → Prop
  | .dimension d => ∀ m, (d m).natAbs ≤ 2 ^ 40
  | .ratio => True

/-- The exponents of an element type (the ends of a range included) are within `2^40`. -/
def GvDimElem : Elem → Prop
  | .measure m => GvDimMeas m
  | .range (.measure m) => GvDimMeas m
  | _ => True

/-- The exponents of the element type of a type are within `2^40`. -/
def GvDimTy : Ty → Prop
  | .elem e => GvDimElem e
  | .list e => GvDimElem e
  | _ => True

/-- `ReadsSupAt` with the growth bounded by `rv.cost`. -/
def ReadsSupAtF (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (es : List Entry)
    (Φ : Frame) (I : Instance) (l : Nat) (Tm T : Ty) (rv : ReqVal)
    (run : Result (eval.outcome.Stepped × eval.heap.Heap)) : Prop :=
  (∀ st heap', run = .ok (st, heap') →
    HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
    CellsSmall heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + rv.cost ∧
    match st with
    | .Done rs o =>
      (∃ rs' o', DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o') ∧
        ∀ rs' o', DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o' →
          ReadsSup c (Memo.ofEntries es) Φ I l Tm T rv rs' o'
    | .Need q _ =>
      ∃ πq, PlaceRep ctx.program.exprs.nodes.val heap' q πq) ∧
  ∀ (M' : Memo) rs' o', (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
    ReadsSup c M' Φ I l Tm T rv rs' o' → o'.DimBounded →
    ((∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
      ∃ rs o heap', run = .ok (.Done rs o, heap') ∧
        DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o') ∧
    ((¬ ∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
      ∃ q k heap' πq, run = .ok (.Need q k, heap') ∧
        PlaceRep ctx.program.exprs.nodes.val heap' q πq ∧
        ∃ pre post, rs' = pre ++ πq :: post ∧ Memo.ofEntries es πq = none ∧
          ∀ r ∈ pre, Memo.ofEntries es r ≠ none)

/-- Every table row of every definition has its `sizeOf` expression in the table of the program
(`Prepared::new` adds them). `WfCtx` does not say it, and the places of the sizes of units
(`PlaceRep` of `sizeOf`) need it. -/
def SizeNodes (ctx : eval.context.Ctx) (c : Ctx) : Prop :=
  ∀ (dd : Nat) (D : Definition) (m u : Nat) (e : Expr), c.prog.definitions[dd]? = some D →
    D.size m u = some e → ∃ (i : Nat) (mU uU : Usize),
      ctx.program.exprs.nodes.val[i]? = some (ir.program.Node.SizeOf mU uU) ∧ NatRep mU m ∧
        NatRep uU u

/-- `reads_top` with the bound on the exponents of the type of the member and the cost of the value
within `2^32` (the lists and tables of the heap stay within `2^30`, `CellsSmall`), of a value whose
texts are below `nameLimit` (`ReqVal.Named`, a value of a representable request). -/
def Helper.readsTop : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (s : eval.given.Sup) (id : Usize) (Φ : Frame)
    (I : Instance) (l : Nat) (T : Ty) (rv : ReqVal),
    StepEnvCore ctx heap c L memo es → PendingOk c (Memo.ofEntries es) → SizeNodes ctx c →
    (∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m) →
    SupRep ctx.program.exprs.nodes.val heap s Φ I l T →
    ReqValRep ctx.request.values.val heap id.val rv → GvDimTy T →
    rv.cost + 64 ≤ 2 ^ 32 → rv.Named →
    heap.cells.val.length + rv.cost + 8 < Usize.max → CellsSmall heap →
    ReadsSupAtF ctx heap c es Φ I l T T rv (eval.given.reads_top ctx heap memo s id 0#usize)

/-- `reads_elem` with the bound on the exponents of the element type: the ends of a range of amounts
have outcomes whose exponents are bounded only by those of the type, which the outcome of the range
(a range) does not say. The cost of the supplied value is below 2^32: the factors of an amount are
fewer than `nameLimit`, which `factors_dimension` needs. -/
def Helper.readsElem : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (s : eval.given.Sup) (e : ir.syntax.Elem)
    (id : Usize) (Φ : Frame) (I : Instance) (l : Nat) (Tm : Ty) (E : Elem) (rv : ReqVal),
    StepEnvCore ctx heap c L memo es → PendingOk c (Memo.ofEntries es) → SizeNodes ctx c →
    (∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m) →
    SupRep ctx.program.exprs.nodes.val heap s Φ I l Tm → ElemRep e E →
    ReqValRep ctx.request.values.val heap id.val rv → GvDimElem E →
    rv.cost + 64 ≤ 2 ^ 32 → rv.Named →
    heap.cells.val.length + rv.cost + 8 < Usize.max → CellsSmall heap →
    ReadsSupAtF ctx heap c es Φ I l Tm (.elem E) rv (eval.given.reads_elem ctx heap memo s e id)

/-- `reads_leaf`: a supplied value of an element type that is no range. -/
def Helper.readsLeaf : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (s : eval.given.Sup) (e : ir.syntax.Elem)
    (id : Usize) (Φ : Frame) (I : Instance) (l : Nat) (Tm : Ty) (E : Elem) (rv : ReqVal),
    StepEnvCore ctx heap c L memo es → PendingOk c (Memo.ofEntries es) → SizeNodes ctx c →
    (∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m) →
    SupRep ctx.program.exprs.nodes.val heap s Φ I l Tm → ElemRep e E →
    (∀ r, E ≠ .range r) →
    ReqValRep ctx.request.values.val heap id.val rv → rv.cost + 64 ≤ 2 ^ 32 → rv.Named →
    heap.cells.val.length + rv.cost + 8 < Usize.max → CellsSmall heap →
    ReadsSupAtF ctx heap c es Φ I l Tm (.elem E) rv (eval.given.reads_leaf ctx heap memo s e id)

end Lemma.Link
