module
public import Specification.Link.Steps

/-! The reading of a supplied value of a `given` (`eval.given.reads_top`, `reads_elem`,
`reads_leaf`) as refinements of the Lean `ReadsSup`, in the form that is true.

A reading adds at most the cells of the value that it reads (`topCells`, `elemCells`, `leafCells`),
and has room for them (`ReadRoom`): the elements of a list are read one after the other and each
interns its value before the next is read. The exponents of the element type are within `2^40`
(`GvDimTy`). -/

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

/-- `ReadsSupAt` with the growth bounded by `cells` and the places read by `reads`. -/
def ReadsSupAtF (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (es : List Entry)
    (Φ : Frame) (I : Instance) (l : Nat) (Tm T : Ty) (rv : ReqVal) (cells reads : Nat)
    (run : Result (eval.outcome.Stepped × eval.heap.Heap)) : Prop :=
  (∀ st heap', run = .ok (st, heap') →
    HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
    CellsSmall heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + cells ∧
    match st with
    | .Done rs o =>
      rs.val.length ≤ reads ∧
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

/-- `reads_top` with the bound on the exponents of the type of the member, of a value that one step
can read (`ReqStepRoom`) and whose names are named (`ReqVal.Named`, a value of a
representable request), with what the caller knows of the paths that it names (`KnownRep`) and
the room for the places read on them (`KnownReadsRoom`). -/
def Helper.readsTop : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (known : eval.given.KnownPaths)
    (s : eval.given.Sup) (id : Usize) (Φ : Frame)
    (I : Instance) (l : Nat) (T : Ty) (rv : ReqVal) (ns : List Nat),
    StepEnvCore ctx heap c memo es → PendingOk c (Memo.ofEntries es) → SizeNodes ctx c →
    (∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m) →
    SupRep ctx.program.exprs.nodes.val heap s Φ I l T →
    ReqValRep ctx.request.values.val heap id.val rv → GvDimTy T →
    ReqStepRoom rv → rv.Named →
    KnownRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) (Shape c I.definition l T rv)
      known rv →
    List.Forall₂ (KnownReads heap known) rv.pathsRead ns → ns.sum ≤ pathsRoom →
    ReadRoom heap (readCells c.prog I l rv) → CellsSmall heap →
    ReadsSupAtF ctx heap c es Φ I l T T rv (readCells c.prog I l rv) (ns.sum + ns.length) (eval.given.reads_top ctx heap memo known s id 0#usize)

/-- `reads_elem` with the bound on the exponents of the element type: the ends of a range of amounts
have outcomes whose exponents are bounded only by those of the type, which the outcome of the range
(a range) does not say. One step can read the supplied value (`ReqStepRoom`). -/
def Helper.readsElem : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (known : eval.given.KnownPaths)
    (s : eval.given.Sup) (e : ir.syntax.Elem)
    (id : Usize) (Φ : Frame) (I : Instance) (l : Nat) (Tm : Ty) (E : Elem) (rv : ReqVal)
    (ns : List Nat),
    StepEnvCore ctx heap c memo es → PendingOk c (Memo.ofEntries es) → SizeNodes ctx c →
    (∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m) →
    SupRep ctx.program.exprs.nodes.val heap s Φ I l Tm → ElemRep e E →
    ReqValRep ctx.request.values.val heap id.val rv → GvDimElem E →
    ReqStepRoom rv → rv.Named →
    KnownRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es)
      (Shape c I.definition l (.elem E) rv) known rv →
    List.Forall₂ (KnownReads heap known) rv.pathsRead ns → ns.sum ≤ pathsRoom →
    ReadRoom heap (elemCells rv) → CellsSmall heap →
    ReadsSupAtF ctx heap c es Φ I l Tm (.elem E) rv (elemCells rv) (ns.sum + ns.length) (eval.given.reads_elem ctx heap memo known s e id)

/-- A request leaf borrows only the measure of its declaration. Row,
instance and range types have no direct leaf representation. -/
def leafKind : ir.syntax.Elem → eval.given.Leaf
  | .Boolean => .Boolean
  | .Number => .Number
  | .Text => .Text
  | .Measure m => .Measure m
  | .Range _ | .Inst _ | .Row _ => .Other

/-- `reads_leaf`: a supplied value of an element type that is no range. -/
def Helper.readsLeaf : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (known : eval.given.KnownPaths)
    (s : eval.given.Sup) (e : ir.syntax.Elem)
    (id : Usize) (Φ : Frame) (I : Instance) (l : Nat) (Tm : Ty) (E : Elem) (rv : ReqVal)
    (ns : List Nat),
    StepEnvCore ctx heap c memo es → PendingOk c (Memo.ofEntries es) → SizeNodes ctx c →
    (∃ (D : Definition) (m : MemberDecl), c.prog.definitions[I.definition]? = some D ∧
      D.member l = some m) →
    SupRep ctx.program.exprs.nodes.val heap s Φ I l Tm → ElemRep e E →
    (∀ r, E ≠ .range r) →
    ReqValRep ctx.request.values.val heap id.val rv → ReqStepRoom rv → rv.Named →
    KnownRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es)
      (Shape c I.definition l (.elem E) rv) known rv →
    List.Forall₂ (KnownReads heap known) rv.pathsRead ns → ns.sum ≤ pathsRoom →
    ReadRoom heap (leafCells rv) → CellsSmall heap →
    ReadsSupAtF ctx heap c es Φ I l Tm (.elem E) rv (leafCells rv) (ns.sum + ns.length) (eval.given.reads_leaf ctx heap memo known s (leafKind e) id)

end Lemma.Link
