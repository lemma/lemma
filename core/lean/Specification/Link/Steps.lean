module
public import Specification.Link.Answering
public import Specification.Ir.Soundness

/-! The rule of a place, and the pure functions it uses, as refinements of the Lean.

`eval.steps.step ctx heap memo place` is the Rust rule of a place. It gives `Done rs o`, the places
it reads and the outcome from them, or `Need q`, the first place it reads that the memo has no
outcome of. It adds cells to the heap, and never changes one (`HeapExtends`).

`StepAt fam` is the refinement of the rule for the places whose expression is of the form `fam`:

* sound: what `Done` says is `Step c M π rs o` of the Lean, for the memo `M` of the entries so far;
* complete: whatever `Step c M π rs o` says for some `rs` and `o`, the Rust gives, never a panic
  and never `Need` (`Step` is a function of the outcomes of the places it reads: `Proofs.Explains`);
* need: `Need q` is a place that `M` has no outcome of, which a `Step` of an extension of `M` reads,
  and the places it reads before `q` are in `M`.

Where no `Step` exists for any extension of the memo the Rust may panic: nothing is stated.

`StepRefines.<family>` is `StepAt` for one family of the constructors of `Step`, and `StepRefines`
is their conjunction. `Pure.<name>` is the refinement of one pure function of the Rust against its
Lean definition. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir
open Classical

/-! ## Extending the heap -/

/-- The heap `h'` extends `h`: every id of `h` keeps its cell. -/
def HeapExtends (h h' : eval.heap.Heap) : Prop := h.cells.val <+: h'.cells.val

/-- What the rule of a place reads and gives, in the Rust and in the Lean. -/
def DoneRep (nodes : List ir.program.Node) (cells : List eval.heap.Cell)
    (rs : alloc.vec.Vec eval.outcome.Place) (o : eval.outcome.Outcome) (rs' : List Place)
    (o' : Outcome) : Prop :=
  List.Forall₂ (PlaceRep nodes cells) rs.val rs' ∧ OutcomeRep nodes cells o o'

/-- `q` is the place that a rule needs, in the memo `M` for the place `π` (the first of the places
that it reads that `M` has no outcome of): `M` has none, and some extension of `M` has a `Step` that
reads `q`, after places that `M` has. -/
def NeedOk (c : Ctx) (M : Memo) (π q : Place) : Prop :=
  M q = none ∧ ∃ (M' : Memo) (rs : List Place) (o : Outcome),
    (∀ x v, M x = some v → M' x = some v) ∧ Step c M' π rs o ∧
    ∃ pre post, rs = pre ++ q :: post ∧ q ∉ pre ∧ ∀ r ∈ pre, M r ≠ none

/-- The heap has room for what a rule adds: `Heap::intern` pushes, which fails at `Usize.max` cells.
The machine keeps it (the cells made are bounded by the bound). -/
def HeapRoom (heap : eval.heap.Heap) : Prop := heap.cells.val.length + 2 ^ 45 ≤ Usize.max

/-- The dimension of an amount has exponents of at most 2^40: the values of a typed answer have the
exponents of their types, within 1,024 (`Ty.WF`). -/
def _root_.Lemma.Ir.Value.DimBounded : Value → Prop
  | .amt _ (.dimension d) => ∀ m, (d m).natAbs ≤ 2 ^ 40
  | _ => True

def _root_.Lemma.Ir.Outcome.DimBounded : Outcome → Prop
  | .val v => v.DimBounded
  | _ => True

/-- The number of elements of the list or table that an outcome is. -/
def _root_.Lemma.Ir.Outcome.listLen : Outcome → Nat
  | .val (.list ts) => ts.length
  | .val (.keyed rows) => rows.length
  | _ => 0

/-- The sources that an `index` makes: the `keysDistinct` sources of its outcome that no place it
reads has, one for each pair of rows whose keys conflict. A source that the rule passes on
from a place it reads is the cell of that place, not made again. No other rule makes pairs: its
count is 0. -/
noncomputable def pairsMade (M : Memo) (rs : List Place) (π : Place) (o : Outcome) : Nat :=
  match π.expr with
  | .index _ =>
    (o.sources.filter fun s =>
      (match s.requirement with | .keysDistinct _ _ => true | _ => false) = true ∧
        ∀ r ∈ rs, ∀ t ∈ ((M r).map Outcome.sources).getD [], s ≠ t).length
  | _ => 0

/-- The cells that reading the supplied value of a `given` makes: its items are interned one by one,
so a place that reads a request value pays the size of the value; no other place does. -/
noncomputable def suppliedCost (c : Ctx) (π : Place) : Nat :=
  match π.expr with
  | .given l _ => ((c.req (π.frame.instance.path ++ [.label l])).map ReqVal.cost).getD 0
  | _ => 0

/-- The cells that making an application or a unit costs by its shape: a path for each position of
the frame and a thunk for each argument (apply), a frame for each factor (unit). -/
noncomputable def shapeCost (π : Place) : Nat :=
  match π.expr with
  | .apply _ _ args => args.length + π.frame.positions.length
  | .unit fs => fs.length
  | _ => 0

/-- What a rule starts from: a context of the Lean and of the Rust, a plan and an accepted request,
the working precision of the Rust, and a memo of the Rust for the entries `es` of an answer. -/
def StepEnv (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) : Prop :=
  CtxRep ctx heap c ∧ WfCtx ctx heap ∧ c.Representable ∧ c.δ = δRust ∧ Setup c c.ann L ∧
    MemoRep ctx.program.exprs.nodes.val heap.cells.val memo es ∧ IsAnswer c es ∧ HeapRoom heap ∧ CellsSmall heap

/-- `StepEnv` without the room of the heap: it is kept when the heap is extended by the cells that a
rule adds (the room is used once, where a rule starts). -/
def StepEnvCore (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) : Prop :=
  CtxRep ctx heap c ∧ WfCtx ctx heap ∧ c.Representable ∧ c.δ = δRust ∧ Setup c c.ann L ∧
    MemoRep ctx.program.exprs.nodes.val heap.cells.val memo es ∧ IsAnswer c es

theorem StepEnv.core {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (h : StepEnv ctx heap c L memo es) :
    StepEnvCore ctx heap c L memo es :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- The refinement of the rule of a place whose expression is of the form `fam`. -/
def StepAt (fam : Expr → Prop) : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place),
    StepEnv ctx heap c L memo es →
    PlaceRep ctx.program.exprs.nodes.val heap.cells.val place π → fam π.expr →
    -- a number written in a place that a plan reaches is within the limit of exact arithmetic
    (∀ q, π.expr = .number q → Fits q) →
    (c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u) →
    -- the place is an entry of an answer of the plan: the lists of an answer are within the lengths
    (∃ E : List Entry, IsAnswer c E ∧
      (∀ i e, E[i]? = some e → Swept c (Memo.ofEntries E) e.place ∨ ReadLater E i) ∧
      HasEntry E π) →
    (∀ s heap', eval.steps.step ctx heap memo place = .ok (s, heap') →
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
      CellsSmall heap' ∧
      match s with
      | .Done rs o =>
        (∃ rs' o', DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o') ∧
          ∀ rs' o', DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o' →
            Step c (Memo.ofEntries es) π rs' o' ∧
            -- the cells that a rule adds: a thunk and a frame for each read or element, and the
            -- list (the machine sums these over an answer: reads ≤ |answer|, lists ≤ 2^30)
            heap'.cells.val.length ≤ heap.cells.val.length + 16 + 4 * max rs'.dedup.length o'.listLen +
              2 * pairsMade (Memo.ofEntries es) rs' π o' + suppliedCost c π + shapeCost π
      | .Need q =>
        (∃ πq, PlaceRep ctx.program.exprs.nodes.val heap'.cells.val q πq) ∧
          heap'.cells.val.length ≤ heap.cells.val.length + 16 + suppliedCost c π + shapeCost π) ∧
    -- complete, and the place needed is the next one that the rule reads: for every extension of the
    -- memo in which the place has a rule, the Rust gives that rule when the memo has every place it
    -- reads, and otherwise needs the first place it reads that the memo has not
    ∀ (M' : Memo) rs' o', (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
      Step c M' π rs' o' → o'.DimBounded →
      ((∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
        ∃ rs o heap', eval.steps.step ctx heap memo place = .ok (.Done rs o, heap') ∧
          DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o') ∧
      ((¬ ∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
        ∃ q heap' πq, eval.steps.step ctx heap memo place = .ok (.Need q, heap') ∧
          PlaceRep ctx.program.exprs.nodes.val heap'.cells.val q πq ∧
          ∃ pre post, rs' = pre ++ πq :: post ∧ Memo.ofEntries es πq = none ∧
            ∀ r ∈ pre, Memo.ofEntries es r ≠ none)

/-! ## The families of the rule -/

/-- `boolean`, `number`, `text` and `self`. -/
def Fam.leaf : Expr → Prop
  | .boolean _ | .number _ | .text _ | .self => True
  | _ => False

/-- `name` and `binder`, which force the thunk they read (`Forces`). -/
def Fam.nameBinder : Expr → Prop
  | .name _ | .binder _ => True
  | _ => False

def Fam.project : Expr → Prop
  | .project .. => True
  | _ => False

def Fam.apply : Expr → Prop
  | .apply .. => True
  | _ => False

/-- `given`: bound by an argument, supplied by the request (`ReadsSup`, `InstanceAt`, `PathRead`),
the fallback, and `present`. -/
def Fam.given : Expr → Prop
  | .given .. => True
  | _ => False

/-- `unit` and the size of a unit (`sizeOf`). -/
def Fam.unitSize : Expr → Prop
  | .unit _ | .sizeOf .. => True
  | _ => False

def Fam.prim : Expr → Prop
  | .prim .. => True
  | _ => False

/-- `range`, `lower`, `upper` and `member`: strict operators. -/
def Fam.strictOps : Expr → Prop
  | .range .. | .lower _ | .upper _ | .member .. => True
  | _ => False

/-- `and` and `or` (`GetJunction`). -/
def Fam.junction : Expr → Prop
  | .and _ | .or _ => True
  | _ => False

def Fam.choose : Expr → Prop
  | .choose .. => True
  | _ => False

def Fam.violate : Expr → Prop
  | .violate .. => True
  | _ => False

/-- `list` and `append`. -/
def Fam.listAppend : Expr → Prop
  | .list .. | .append .. => True
  | _ => False

def Fam.map : Expr → Prop
  | .map .. => True
  | _ => False

def Fam.filter : Expr → Prop
  | .filter .. => True
  | _ => False

def Fam.sort : Expr → Prop
  | .sort .. => True
  | _ => False

def Fam.find : Expr → Prop
  | .find .. => True
  | _ => False

/-- `any` and `all`. -/
def Fam.anyAll : Expr → Prop
  | .any .. | .all .. => True
  | _ => False

/-- `sum` and `product`. -/
def Fam.sumProduct : Expr → Prop
  | .sum .. | .product .. => True
  | _ => False

def Fam.top : Expr → Prop
  | .top .. => True
  | _ => False

/-- `first` and `last`. -/
def Fam.firstLast : Expr → Prop
  | .first _ | .last _ => True
  | _ => False

/-- `unique` and `index` (`Keys`). -/
def Fam.keyed : Expr → Prop
  | .unique _ | .index _ => True
  | _ => False

def Fam.lookup : Expr → Prop
  | .lookup .. => True
  | _ => False

def StepRefines.leaf : Prop := StepAt Fam.leaf
def StepRefines.nameBinder : Prop := StepAt Fam.nameBinder
def StepRefines.project : Prop := StepAt Fam.project
def StepRefines.apply : Prop := StepAt Fam.apply
def StepRefines.given : Prop := StepAt Fam.given
def StepRefines.unitSize : Prop := StepAt Fam.unitSize
def StepRefines.prim : Prop := StepAt Fam.prim
def StepRefines.strictOps : Prop := StepAt Fam.strictOps
def StepRefines.junction : Prop := StepAt Fam.junction
def StepRefines.choose : Prop := StepAt Fam.choose
def StepRefines.violate : Prop := StepAt Fam.violate
def StepRefines.listAppend : Prop := StepAt Fam.listAppend
def StepRefines.map : Prop := StepAt Fam.map
def StepRefines.filter : Prop := StepAt Fam.filter
def StepRefines.sort : Prop := StepAt Fam.sort
def StepRefines.find : Prop := StepAt Fam.find
def StepRefines.anyAll : Prop := StepAt Fam.anyAll
def StepRefines.sumProduct : Prop := StepAt Fam.sumProduct
def StepRefines.top : Prop := StepAt Fam.top
def StepRefines.firstLast : Prop := StepAt Fam.firstLast
def StepRefines.keyed : Prop := StepAt Fam.keyed
def StepRefines.lookup : Prop := StepAt Fam.lookup

/-- The rule of every place. -/
def StepRefines : Prop :=
  StepRefines.leaf ∧ StepRefines.nameBinder ∧ StepRefines.project ∧ StepRefines.apply ∧
  StepRefines.given ∧ StepRefines.unitSize ∧ StepRefines.prim ∧ StepRefines.strictOps ∧
  StepRefines.junction ∧ StepRefines.choose ∧ StepRefines.violate ∧ StepRefines.listAppend ∧
  StepRefines.map ∧ StepRefines.filter ∧ StepRefines.sort ∧ StepRefines.find ∧
  StepRefines.anyAll ∧ StepRefines.sumProduct ∧ StepRefines.top ∧ StepRefines.firstLast ∧
  StepRefines.keyed ∧ StepRefines.lookup

/-- The families of the rule cover every expression, so that `StepRefines` is the rule of every
place (`Expr.sizeOf` is in `unitSize`). -/
def FamiliesCover : Prop :=
  ∀ e : Expr, Fam.leaf e ∨ Fam.nameBinder e ∨ Fam.project e ∨ Fam.apply e ∨ Fam.given e ∨
    Fam.unitSize e ∨ Fam.prim e ∨ Fam.strictOps e ∨ Fam.junction e ∨ Fam.choose e ∨
    Fam.violate e ∨ Fam.listAppend e ∨ Fam.map e ∨ Fam.filter e ∨ Fam.sort e ∨ Fam.find e ∨
    Fam.anyAll e ∨ Fam.sumProduct e ∨ Fam.top e ∨ Fam.firstLast e ∨ Fam.keyed e ∨ Fam.lookup e

theorem familiesCover : FamiliesCover := by
  intro e
  cases e <;> simp [Fam.leaf, Fam.nameBinder, Fam.project, Fam.apply, Fam.given, Fam.unitSize,
    Fam.prim, Fam.strictOps, Fam.junction, Fam.choose, Fam.violate, Fam.listAppend, Fam.map,
    Fam.filter, Fam.sort, Fam.find, Fam.anyAll, Fam.sumProduct, Fam.top, Fam.firstLast,
    Fam.keyed, Fam.lookup]

/-! ## The helpers of the rule that read the memo -/

/-- `force` of a thunk gives what `Forces` says: the places read and the outcome, or the place
that is needed. -/
def Helper.force : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (t : Usize) (T : Thunk),
    StepEnvCore ctx heap c L memo es →
    ThunkRep ctx.program.exprs.nodes.val heap.cells.val t.val T →
    (∀ rs o, eval.reads.force heap memo t = .ok (.Got rs o) →
      ∃ rs' o', DoneRep ctx.program.exprs.nodes.val heap.cells.val rs o rs' o' ∧
        Forces (Memo.ofEntries es) T rs' o') ∧
    (∀ rs' o', Forces (Memo.ofEntries es) T rs' o' →
      ∃ rs o, eval.reads.force heap memo t = .ok (.Got rs o) ∧
        DoneRep ctx.program.exprs.nodes.val heap.cells.val rs o rs' o') ∧
    (∀ q, eval.reads.force heap memo t = .ok (.Need q) →
      ∀ πq, PlaceRep ctx.program.exprs.nodes.val heap.cells.val q πq →
        ∃ e Φ, T = .pending e Φ ∧ πq = ⟨Φ, e⟩ ∧ Memo.ofEntries es πq = none) ∧
    -- it ends, and the place it needs is a place
    (∃ r, eval.reads.force heap memo t = .ok r) ∧
    ∀ q, eval.reads.force heap memo t = .ok (.Need q) →
      ∃ πq, PlaceRep ctx.program.exprs.nodes.val heap.cells.val q πq

/-- `gather` reads the places in order: the outcomes, or the first place with none. -/
def Helper.gather : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (ps : Slice eval.outcome.Place) (ps' : List Place),
    StepEnvCore ctx heap c L memo es →
    List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap.cells.val) ps.val ps' →
    (∀ os, eval.reads.gather memo ps = .ok (.Got os) →
      ∃ os', List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os os' ∧
        Gets (Memo.ofEntries es) ps' os') ∧
    (∀ os', Gets (Memo.ofEntries es) ps' os' →
      ∃ os, eval.reads.gather memo ps = .ok (.Got os) ∧
        List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os os') ∧
    (∀ q, eval.reads.gather memo ps = .ok (.Need q) →
      ∀ πq, PlaceRep ctx.program.exprs.nodes.val heap.cells.val q πq →
        ∃ pre post, ps' = pre ++ πq :: post ∧ Memo.ofEntries es πq = none ∧
          ∀ r ∈ pre, Memo.ofEntries es r ≠ none) ∧
    -- it ends, and the place it needs is a place
    (∃ r, eval.reads.gather memo ps = .ok r) ∧
    ∀ q, eval.reads.gather memo ps = .ok (.Need q) →
      ∃ πq, PlaceRep ctx.program.exprs.nodes.val heap.cells.val q πq

/-- `q` is the place that a rule needs, in the memo `M`, when the rule is `R`: `M` has no outcome of
it, and an extension `M'` of `M` has a rule that reads it, after places that `M` has (`NeedOk` for a
rule that is not a `Step`). -/
def NeedOfReads (M : Memo) (R : Memo → List Place → Prop) (q : Place) : Prop :=
  M q = none ∧ ∃ (M' : Memo) (rs : List Place), (∀ x v, M x = some v → M' x = some v) ∧ R M' rs ∧
    ∃ pre post, rs = pre ++ q :: post ∧ q ∉ pre ∧ ∀ r ∈ pre, M r ≠ none

/-- `instance_at` finds the instance at a path that `InstanceAt` finds in the memo: it ends with
`Found`, never `Need` and never a panic, and the instance and the places it read are those of the
Lean (a path of a site is found in one way). The heap has room for the cells that it adds: three for
each part of the key and a few more (`Heap::push` fails at `Usize.max`). -/
def Helper.instanceAt : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (q : Usize) (k : Key),
    StepEnvCore ctx heap c L memo es →
    PathRep heap.cells.val q.val k →
    heap.cells.val.length + 3 * k.length + 8 < Usize.max →
    ∀ i rs, InstanceAt c (Memo.ofEntries es) k i rs →
      ∃ j rs' heap', eval.given.instance_at ctx heap memo q = .ok (.Found j rs', heap') ∧
        HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
        InstanceRep ctx.program.exprs.nodes.val heap'.cells.val j.val i ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap'.cells.val) rs'.val rs

/-- `instance_at` for a path that `InstanceAt` finds in an extension of the memo: it ends, with an
instance that `InstanceAt` finds in the memo, or with the first place that the memo has no outcome
of, which the extension reads after places that the memo has. -/
def Helper.instanceAtNeed : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (q : Usize) (k : Key),
    StepEnvCore ctx heap c L memo es →
    PathRep heap.cells.val q.val k →
    heap.cells.val.length + 3 * k.length + 8 < Usize.max →
    ∀ (M' : Memo) i rs, (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
      InstanceAt c M' k i rs →
      ∃ s heap', eval.given.instance_at ctx heap memo q = .ok (s, heap') ∧
        HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
        match s with
        | .Found j rs' =>
          ∀ I rs'', InstanceRep ctx.program.exprs.nodes.val heap'.cells.val j.val I →
            List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap'.cells.val) rs'.val rs'' →
            InstanceAt c (Memo.ofEntries es) k I rs''
        | .Need p =>
          (∃ πp, PlaceRep ctx.program.exprs.nodes.val heap'.cells.val p πp) ∧
            ∀ πp, PlaceRep ctx.program.exprs.nodes.val heap'.cells.val p πp →
              NeedOfReads (Memo.ofEntries es) (fun M'' rs => InstanceAt c M'' k i rs) πp

/-! ## The reading of a supplied value -/



/-- What a supplied value is read for (`Sup` of the Rust): the frame of the `given`, its instance,
the definition and the label of the member, and the type of the member. -/
def SupRep (nodes : List ir.program.Node) (cells : List eval.heap.Cell) (s : eval.given.Sup)
    (Φ : Frame) (I : Instance) (l : Nat) (T : Ty) : Prop :=
  FrameRep nodes cells s.frame.val Φ ∧ InstanceRep nodes cells s.instance.val I ∧
    Φ.instance = I ∧ NatRep s.definition I.definition ∧ NatRep s.label l ∧ TyRep s.ty T

/-- A function of the Rust that reads a supplied value, in a well formed heap that extends the heap:
what it gives is a `ReadsSup` of the memo (and no other); and for every extension `M'` of the memo
and every `ReadsSup` of `M'`, it gives the places and the outcome of it when the memo has every
place that it reads, and otherwise the first place that it reads that the memo has not. `Tm` is the
type of the member, `T` the type that the value is read for. -/
def ReadsSupAt (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (es : List Entry)
    (Φ : Frame) (I : Instance) (l : Nat) (Tm T : Ty) (rv : ReqVal)
    (run : Result (eval.outcome.Stepped × eval.heap.Heap)) : Prop :=
  (∀ st heap', run = .ok (st, heap') →
    HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
    CellsSmall heap' ∧
    match st with
    | .Done rs o =>
      (∃ rs' o', DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o') ∧
        ∀ rs' o', DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o' →
          ReadsSup c (Memo.ofEntries es) Φ I l Tm T rv rs' o' ∧
            heap'.cells.val.length ≤ heap.cells.val.length + 15 + 4 * max rs'.dedup.length o'.listLen
    | .Need q =>
      (∃ πq, PlaceRep ctx.program.exprs.nodes.val heap'.cells.val q πq) ∧
        heap'.cells.val.length ≤ heap.cells.val.length + 15) ∧
  ∀ (M' : Memo) rs' o', (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
    ReadsSup c M' Φ I l Tm T rv rs' o' → o'.DimBounded →
    ((∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
      ∃ rs o heap', run = .ok (.Done rs o, heap') ∧
        DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o') ∧
    ((¬ ∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
      ∃ q heap' πq, run = .ok (.Need q, heap') ∧
        PlaceRep ctx.program.exprs.nodes.val heap'.cells.val q πq ∧
        ∃ pre post, rs' = pre ++ πq :: post ∧ Memo.ofEntries es πq = none ∧
          ∀ r ∈ pre, Memo.ofEntries es r ≠ none)

/-- How the Rust classifies a path that an amount names, for the Lean `PathMade` and `PathPending`
of the key `k` (`Pending` holds the path before the first row that the request does not make, and
the label of its list). -/
def ClassRep (c : Ctx) (cells : List eval.heap.Cell) : eval.given.PathClass → Key → Prop
  | .Made, k => c.PathMade k
  | .Pending b lb, k => ∃ (q' : Key) (l j : Nat) (rest : Key), PathRep cells b.val q' ∧
      NatRep lb l ∧ k = q' ++ [.label l, .position j] ++ rest ∧ c.PathMade q' ∧
      c.req (q' ++ [.label l]) = none ∧ c.PathPending k
  | .Wrong, k => ¬ (c.PathMade k ∨ c.PathPending k)

/-- `classify` of the path of a key says which of `PathMade`, `PathPending` or neither it is. -/
def Helper.classify : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (q : Usize) (k : Key),
    StepEnvCore ctx heap c L memo es → PathRep heap.cells.val q.val k →
    heap.cells.val.length + 8 * (k.length + 3) < Usize.max →
    ∃ cls heap', eval.given.classify ctx heap q = .ok (cls, heap') ∧ HeapExtends heap heap' ∧
      WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧ ClassRep c heap'.cells.val cls k

/-- `path_read` of a classified path that is read (`PathRead`): what it gives is a `PathRead` of the
memo (and no other); and for every extension `M'` of the memo and every `PathRead` of `M'`, it gives
the places and the outcome of it when the memo has every place that it reads, and otherwise the
first place that it reads that the memo has not. -/
def Helper.pathRead : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (q : Usize) (k : Key)
    (cls : eval.given.PathClass),
    StepEnvCore ctx heap c L memo es → PathRep heap.cells.val q.val k →
    ClassRep c heap.cells.val cls k → (c.PathMade k ∨ c.PathPending k) →
    heap.cells.val.length + 8 * (k.length + 3) < Usize.max →
    (∀ r heap', eval.given.path_read ctx heap memo q cls = .ok (r, heap') →
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
      match r with
      | .Ok (rs, o) =>
        (∃ rs' o', DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o') ∧
          ∀ rs' o', DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o' →
            PathRead c (Memo.ofEntries es) k o' rs'
      | .Err p => ∃ πp, PlaceRep ctx.program.exprs.nodes.val heap'.cells.val p πp) ∧
    ∀ (M' : Memo) rs' o', (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
      PathRead c M' k o' rs' →
      ((∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
        ∃ rs o heap', eval.given.path_read ctx heap memo q cls = .ok (.Ok (rs, o), heap') ∧
          DoneRep ctx.program.exprs.nodes.val heap'.cells.val rs o rs' o') ∧
      ((¬ ∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
        ∃ p heap' πp, eval.given.path_read ctx heap memo q cls = .ok (.Err p, heap') ∧
          PlaceRep ctx.program.exprs.nodes.val heap'.cells.val p πp ∧
          ∃ pre post, rs' = pre ++ πp :: post ∧ Memo.ofEntries es πp = none ∧
            ∀ r ∈ pre, Memo.ofEntries es r ≠ none)

/-- `reads_amount`: an amount that has the shape of the member: what each path gives
(`PathsReadW`), then the sizes, as a strict operator (`ReadsSup.amount`). -/
def Helper.readsAmount : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (s : eval.given.Sup) (n : math.rationals.Rational)
    (fs : Slice eval.request.ReqFactor) (Φ : Frame) (I : Instance) (l : Nat) (Tm : Ty) (M' : Meas)
    (nq : ℚ) (fl : List (Key × Nat × Nat × Int)),
    StepEnvCore ctx heap c L memo es →
    SupRep ctx.program.exprs.nodes.val heap.cells.val s Φ I l Tm →
    Rational.Valid n → Rational.toQ n = nq →
    List.Forall₂ (ReqFactorRep heap.cells.val) fs.val fl →
    Shape c I.definition l (.elem (.measure M')) (.amount nq fl) →
    heap.cells.val.length + (ReqVal.amount nq fl).cost + 8 < Usize.max → CellsSmall heap →
    ReadsSupAt ctx heap c es Φ I l Tm (.elem (.measure M')) (.amount nq fl)
      (eval.given.reads_amount ctx heap memo s n fs)

/-! ## The pure functions of the rule -/

/-- A Rust outcome that may be none, and the Lean one. -/
def OptOutcomeRep (nodes : List ir.program.Node) (cells : List eval.heap.Cell)
    (r : Option eval.outcome.Outcome) (l : Option Outcome) : Prop :=
  match r, l with
  | none, none => True
  | some o, some o' => OutcomeRep nodes cells o o'
  | _, _ => False

/-- The values of the ids of a slice. -/
def ValuesRep (nodes : List ir.program.Node) (cells : List eval.heap.Cell)
    (vs : Slice Usize) (xs : List Value) : Prop :=
  List.Forall₂ (ValueRep nodes cells) (vs.val.map (·.val)) xs

/-- What a pure function starts from: the program of the context, a well formed heap, a frame. -/
def PureEnv (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) : Prop :=
  ProgramRep ctx.program c.prog ∧ WfProgram ctx.program ∧
    WfHeap ctx.program.exprs.nodes.val heap.cells.val ∧ c.δ = δRust ∧ HeapRoom heap ∧ CellsSmall heap

/-- A function that gives an optional outcome and a heap that extends the heap and is well formed,
and what the Lean gives. -/
def GivesOutcome (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (run : Result (Option eval.outcome.Outcome × eval.heap.Heap)) (l : Option Outcome) : Prop :=
  ∃ r heap', run = .ok (r, heap') ∧ HeapExtends heap heap' ∧
    WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
    OptOutcomeRep ctx.program.exprs.nodes.val heap'.cells.val r l

/-- The sources of a violation, deduplicated (`Sources.dedup`). -/
def Pure.dedup : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (vs : Slice Usize) (ss : List Source),
    PureEnv ctx heap c →
    List.Forall₂ (SourceRep ctx.program.exprs.nodes.val heap.cells.val) (vs.val.map (·.val)) ss →
    ∃ out, eval.outcomes.dedup vs = .ok out ∧
      List.Forall₂ (SourceRep ctx.program.exprs.nodes.val heap.cells.val) (ids out)
        (Sources.dedup ss)

/-- `Sources.needed` of sources. -/
def Pure.sourcesNeeded : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (vs : Slice Usize) (ss : List Source),
    PureEnv ctx heap c →
    List.Forall₂ (SourceRep ctx.program.exprs.nodes.val heap.cells.val) (vs.val.map (·.val)) ss →
    ∃ out, eval.outcomes.sources_needed heap vs = .ok out ∧
      List.Forall₂ (SourceRep ctx.program.exprs.nodes.val heap.cells.val) (ids out)
        (Sources.needed ss)

/-- `Sources.mayYet` of sources. -/
def Pure.sourcesMayYet : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (vs : Slice Usize) (ss : List Source),
    PureEnv ctx heap c →
    List.Forall₂ (SourceRep ctx.program.exprs.nodes.val heap.cells.val) (vs.val.map (·.val)) ss →
    ∃ out, eval.outcomes.sources_may_yet heap vs = .ok out ∧
      List.Forall₂ (SourceRep ctx.program.exprs.nodes.val heap.cells.val) (ids out)
        (Sources.mayYet ss)

/-- `Outcome.needed`: the violation of the operands that have none, by "all needed". -/
def Pure.needed : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (os : Slice eval.outcome.Outcome)
    (os' : List Outcome), PureEnv ctx heap c →
    List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os.val os' →
    ∃ r, eval.outcomes.needed heap os = .ok r ∧
      OptOutcomeRep ctx.program.exprs.nodes.val heap.cells.val r (Outcome.needed os')

/-- `Outcome.mayYet`. -/
def Pure.mayYet : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (os : Slice eval.outcome.Outcome)
    (os' : List Outcome), PureEnv ctx heap c →
    List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os.val os' →
    ∃ r, eval.outcomes.may_yet heap os = .ok r ∧
      OptOutcomeRep ctx.program.exprs.nodes.val heap.cells.val r (Outcome.mayYet os')

/-- `strict os f`: the values of the operands when they are all values, otherwise the violation
of "all needed". -/
def Pure.strict : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (os : Slice eval.outcome.Outcome)
    (os' : List Outcome), PureEnv ctx heap c →
    List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os.val os' →
    ∃ r, eval.outcomes.strict heap os = .ok r ∧
      match r with
      | .Values vs => ∃ xs, os'.mapM Outcome.value? = some xs ∧
          List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap.cells.val) (ids vs) xs
      | .Violation o => ¬ os'.all Outcome.IsVal ∧
          OptOutcomeRep ctx.program.exprs.nodes.val heap.cells.val (some o) (Outcome.needed os')

/-- `junction absorbing os`. -/
def Pure.junction : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (b : Bool)
    (os : Slice eval.outcome.Outcome) (os' : List Outcome), PureEnv ctx heap c →
    List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os.val os' →
    ∃ o heap', eval.outcomes.junction heap b os = .ok (o, heap') ∧ HeapExtends heap heap' ∧
      WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
      OptOutcomeRep ctx.program.exprs.nodes.val heap'.cells.val (some o) (Ir.junction b os')

/-! ## `Pure.primOut` for operands and a result of bounded dimensions

`Pure.primOut` says what `prim_out` gives for every well formed heap. For values whose dimensions
are not within 2^40 it is false: the Rust holds an exponent in an `i64`, and where the sum of two
exponents of 2^62 leaves it (`Applied::Undefined`, `core/src/primitives.rs`), the Lean has the
value `exact .num (d + e) (a * b)`, so that `prim_out` gives `none` where `Ir.primOut` gives a
value. The values of a typed answer have the exponents of their types, within 1,024 (`Ty.WF`):
`Pure.primOutBounded` is `Pure.primOut` for operands that are, and a result that is. -/

/-- `primOut c Φ op vs`, for values whose dimensions are within 2^40 and a result that is too. -/
def Pure.primOutBounded : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (op : ir.syntax.Op) (vs : Slice Usize) (xs : List Value), PureEnv ctx heap c →
    FrameRep ctx.program.exprs.nodes.val heap.cells.val frame.val Φ →
    ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs →
    (∀ x ∈ xs, x.DimBounded) →
    (∀ v, Ir.primOut c Φ (opIr op) xs = some (.val v) → v.DimBounded) →
    GivesOutcome ctx heap (eval.outcomes.prim_out ctx heap frame op vs) (Ir.primOut c Φ (opIr op) xs)

/-- The scalar of a value (`scOf`). -/
def ScRep : primitives.Sc → Sc → Prop
  | .Bool b, .bool c => b = c
  | .Num r, .num q => Rational.Valid r ∧ Rational.toQ r = q
  | .Ratio r, .ratio q => Rational.Valid r ∧ Rational.toQ r = q
  | .Text v, .text ps => v.val.map (·.val) = ps
  | _, _ => False

def OrderingRep : math.orders.Order → Ordering → Prop
  | .Less, .lt => True
  | .Equal, .eq => True
  | .Greater, .gt => True
  | _, _ => False

def Pure.scOf : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (v : Usize) (x : Value),
    PureEnv ctx heap c → ValueRep ctx.program.exprs.nodes.val heap.cells.val v.val x →
    ∃ r, eval.orders.sc_of heap v = .ok r ∧
      match r, Ir.scOf x with
      | none, none => True
      | some s, some t => ScRep s t
      | _, _ => False

/-- `opCmp a b`. -/
def Pure.opCmp : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (a b : Usize) (x y : Value),
    PureEnv ctx heap c → ValueRep ctx.program.exprs.nodes.val heap.cells.val a.val x →
    ValueRep ctx.program.exprs.nodes.val heap.cells.val b.val y →
    ∃ r, eval.orders.op_cmp heap a b = .ok r ∧
      match r, Ir.opCmp x y with
      | none, none => True
      | some o, some p => OrderingRep o p
      | _, _ => False

/-- `orderedRange a b`: a range with its ends in order. -/
def Pure.orderedRange : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (a b : Usize) (x y : Value),
    PureEnv ctx heap c → ValueRep ctx.program.exprs.nodes.val heap.cells.val a.val x →
    ValueRep ctx.program.exprs.nodes.val heap.cells.val b.val y →
    ∃ r heap', eval.orders.ordered_range heap a b = .ok (r, heap') ∧ HeapExtends heap heap' ∧
      WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
      ValueRep ctx.program.exprs.nodes.val heap'.cells.val r.val (Ir.orderedRange x y)

/-- `partMatches part x`. -/
def Pure.partMatches : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (p : Usize) (v : Value)
    (s : primitives.Sc) (t : Sc), PureEnv ctx heap c →
    ValueRep ctx.program.exprs.nodes.val heap.cells.val p.val v → ScRep s t →
    ∃ b, eval.orders.part_matches heap p s = .ok b ∧ (b = true ↔ Ir.partMatches v t)

/-- `Conflict a b`: two keys that some values match both. -/
def Pure.conflict : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (a b : Slice Usize)
    (xs ys : List Value), PureEnv ctx heap c →
    ValuesRep ctx.program.exprs.nodes.val heap.cells.val a xs →
    ValuesRep ctx.program.exprs.nodes.val heap.cells.val b ys →
    ∃ r, eval.orders.conflict heap a b = .ok r ∧ (r = true ↔ Ir.Conflict xs ys)

/-- `EmptyPart`: a range that contains no value. -/
def Pure.emptyPart : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (p : Usize) (v : Value),
    PureEnv ctx heap c → ValueRep ctx.program.exprs.nodes.val heap.cells.val p.val v →
    ∃ r, eval.orders.empty_part heap p = .ok r ∧ (r = true ↔ Ir.EmptyPart v)

/-- `rangeOut`. -/
def Pure.rangeOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (vs : Slice Usize) (xs : List Value),
    PureEnv ctx heap c → ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs →
    GivesOutcome ctx heap (eval.lists.range_out heap vs) (Ir.rangeOut xs)

/-- `endOut upper` (`lower` and `upper`). -/
def Pure.endOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (u : Bool) (vs : Slice Usize)
    (xs : List Value), PureEnv ctx heap c →
    ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs →
    ∃ r, eval.lists.end_out heap u vs = .ok r ∧
      OptOutcomeRep ctx.program.exprs.nodes.val heap.cells.val r (Ir.endOut u xs)

def Pure.memberOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (vs : Slice Usize) (xs : List Value),
    PureEnv ctx heap c → ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs →
    GivesOutcome ctx heap (eval.lists.member_out heap vs) (Ir.memberOut xs)

def Pure.appendOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (vs : Slice Usize) (xs : List Value),
    PureEnv ctx heap c → ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs →
    GivesOutcome ctx heap (eval.lists.append_out heap vs) (Ir.appendOut xs)

/-- `keep ts vs`: the elements whose condition is true. -/
def Pure.keep : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (ts vs : Slice Usize)
    (ts' : List Thunk) (xs : List Value), PureEnv ctx heap c →
    List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap.cells.val) (ts.val.map (·.val)) ts' →
    ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs →
    ∃ out, eval.lists.keep heap ts vs = .ok out ∧
      List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap.cells.val) (ids out) (Ir.keep ts' xs)

/-- `sortThunks descending ts ks`: the stable sort by key. -/
def Pure.sortThunks : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (d : Bool) (ts ks : Slice Usize)
    (ts' : List Thunk) (xs : List Value), PureEnv ctx heap c →
    List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap.cells.val) (ts.val.map (·.val)) ts' →
    ValuesRep ctx.program.exprs.nodes.val heap.cells.val ks xs →
    ∃ out, eval.lists.sort_thunks heap d ts ks = .ok out ∧
      List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap.cells.val) (ids out)
        (Ir.sortThunks d ts' xs)

/-- What a fold of the values `xs` of the type `T` with `op` has: `op` keeps `T`, every value of `T`
is of bounded dimension, and the values are of `T` (the partial results of a `sum` or a `product`
of a typed answer are of the type of its elements; for a `product` the exponents of the dimension
add, so that without the bound the Rust gives `Undefined` where `Ir.productOut` gives a value). -/
def Lists.FoldSide (op : Op) (T : Elem) (xs : List Value) : Prop :=
  opType op [(T, none), (T, none)] = some T ∧ (∀ w : Value, Ir.Value.OfElem w T → w.DimBounded) ∧
    ∀ x ∈ xs, Ir.Value.OfElem x T

def Pure.sumOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (ty : ir.syntax.Elem) (T : Elem) (vs : Slice Usize) (xs : List Value), PureEnv ctx heap c →
    vs.val.length ≤ 2 ^ 30 →
    FrameRep ctx.program.exprs.nodes.val heap.cells.val frame.val Φ → ElemRep ty T →
    ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs → Lists.FoldSide .add T xs →
    GivesOutcome ctx heap (eval.lists.sum_out ctx heap frame ty vs) (Ir.sumOut c Φ T xs)

def Pure.productOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (vs : Slice Usize) (xs : List Value), PureEnv ctx heap c → vs.val.length ≤ 2 ^ 30 →
    FrameRep ctx.program.exprs.nodes.val heap.cells.val frame.val Φ →
    ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs → (∃ T, Lists.FoldSide .mul T xs) →
    GivesOutcome ctx heap (eval.lists.product_out ctx heap frame vs) (Ir.productOut c Φ xs)

def Pure.topOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (vs : Slice Usize) (xs : List Value), PureEnv ctx heap c →
    FrameRep ctx.program.exprs.nodes.val heap.cells.val frame.val Φ →
    ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs →
    GivesOutcome ctx heap (eval.lists.top_out ctx heap frame vs) (Ir.topOut c Φ xs)

/-- `parseRows`: the rows of a table from the values of the elements of a keyed list. -/
def Pure.parseRows : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (vs : Slice Usize) (xs : List Value),
    PureEnv ctx heap c → ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs →
    ∃ r, eval.keyed.parse_rows ctx heap vs = .ok r ∧
      match r, c.prog.parseRows xs.length xs with
      | none, none => True
      | some rows, some rows' => RowsRep ctx.program.exprs.nodes.val heap.cells.val rows.val rows'
      | _, _ => False

def Pure.keyedOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (index : Bool) (vs : Slice Usize) (xs : List Value), PureEnv ctx heap c →
    FrameRep ctx.program.exprs.nodes.val heap.cells.val frame.val Φ →
    ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs →
    GivesOutcome ctx heap (eval.keyed.keyed_out ctx heap frame index vs) (Ir.keyedOut c Φ index xs)

def Pure.lookupOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (vs : Slice Usize) (xs : List Value), PureEnv ctx heap c →
    FrameRep ctx.program.exprs.nodes.val heap.cells.val frame.val Φ →
    ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs →
    GivesOutcome ctx heap (eval.keyed.lookup_out ctx heap frame vs) (Ir.lookupOut c Φ xs)

/-- `key_len`: the number of members of the key of an instance (`Program.keyLen`). -/
def Pure.keyLen : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (i : Usize) (I : Instance),
    PureEnv ctx heap c → InstanceRep ctx.program.exprs.nodes.val heap.cells.val i.val I →
    (c.prog.keyLen I.definition).isSome →
    ∃ n, eval.keyed.key_len ctx heap i = .ok n ∧ c.prog.keyLen I.definition = some n.val

/-- `key_place`: the place of the member at a position of the key of an instance, made when it is
read: the position of `keyPlaces`; the heap gains at most the frame. -/
def Pure.keyPlace : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (i m : Usize) (I : Instance)
    (ps : List Place),
    PureEnv ctx heap c → InstanceRep ctx.program.exprs.nodes.val heap.cells.val i.val I →
    keyPlaces c.prog I = some ps → m.val < ps.length →
    ∃ p heap', eval.keyed.key_place ctx heap i m = .ok (p, heap') ∧ HeapExtends heap heap' ∧
      WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧ CellsSmall heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      ∀ q, ps[m.val]? = some q → PlaceRep ctx.program.exprs.nodes.val heap'.cells.val p q

/-- `unitOut`: the product of the sizes of units to their exponents, as an amount. -/
def Pure.unitOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (exps : Slice I64) (dim : Slice (Usize × I64)) (vs : Slice Usize) (xs : List Value)
    (es : List Int) (d : Dimension), PureEnv ctx heap c →
    FrameRep ctx.program.exprs.nodes.val heap.cells.val frame.val Φ →
    exps.val.map (·.val) = es → DimListRep dim.val d →
    ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs →
    ∀ names : List (Nat × Nat), names.length = es.length →
      GivesOutcome ctx heap (eval.units.unit_out ctx heap frame exps dim vs)
        (Ir.unitOut c Φ names es d xs)

/-- `sizeOut`: the size of a unit from the outcome of its row. -/
def Pure.sizeOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame m u : Usize) (Φ : Frame)
    (ml ul : Nat) (o : eval.outcome.Outcome) (o' : Outcome), PureEnv ctx heap c →
    FrameRep ctx.program.exprs.nodes.val heap.cells.val frame.val Φ → NatRep m ml → NatRep u ul →
    OutcomeRep ctx.program.exprs.nodes.val heap.cells.val o o' →
    GivesOutcome ctx heap (eval.units.size_out ctx heap frame m u o) (Ir.sizeOut c Φ ml ul o')

/-! ## `Pure.sizePlaces` for units that the table of the program has

`Pure.sizePlaces` is false for a name that is no unit of a table of the program: `Ctx::size_of_expr`
panics (`BUG: every unit of a table has its sizeOf expression`), for it looks the node `sizeOf m u`
up in the table, which `Ctx::new` fills for the units of the tables only. -/

/-- `Pure.sizePlaces` for names whose `sizeOf` expression the table has, and fewer than 2^44 names. -/
def Pure.sizePlacesNodes : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (names : Slice (Usize × Usize)) (os : Slice eval.outcome.Outcome) (os' : List Outcome),
    PureEnv ctx heap c → names.val.length ≤ 2 ^ 44 →
    List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os.val os' →
    ∀ nl : List (Nat × Nat), List.Forall₂ (fun (p : Usize × Usize) (q : Nat × Nat) =>
        NatRep p.1 q.1 ∧ NatRep p.2 q.2) names.val nl →
      (∀ q ∈ nl, ∃ i, ExprRep ctx.program.exprs.nodes.val i (.sizeOf q.1 q.2)) →
      ∃ r heap', eval.units.size_places ctx heap names os = .ok (r, heap') ∧
        HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
        heap'.cells.val.length ≤ heap.cells.val.length + names.val.length ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap'.cells.val) r.val
          (Ir.sizePlaces nl os')

/-- Every pure function. -/
def PureRefines : Prop :=
  Pure.dedup ∧ Pure.sourcesNeeded ∧ Pure.sourcesMayYet ∧ Pure.needed ∧ Pure.mayYet ∧
  Pure.strict ∧ Pure.junction ∧ Pure.primOutBounded ∧ Pure.scOf ∧ Pure.opCmp ∧ Pure.orderedRange ∧
  Pure.partMatches ∧ Pure.conflict ∧ Pure.emptyPart ∧ Pure.rangeOut ∧ Pure.endOut ∧
  Pure.memberOut ∧ Pure.appendOut ∧ Pure.keep ∧ Pure.sortThunks ∧ Pure.sumOut ∧
  Pure.productOut ∧ Pure.topOut ∧ Pure.parseRows ∧ Pure.keyedOut ∧ Pure.lookupOut ∧
  Pure.keyLen ∧ Pure.keyPlace ∧ Pure.unitOut ∧ Pure.sizeOut ∧ Pure.sizePlacesNodes

/-! ## The machine -/

/-- The machine meets the laws of the functions when the rule of every place does (the pure
functions are not needed here): `eval`, `sweep` and `explain` end, give the answers of their laws
within the bound, for the root places and the swept places. To be proven. -/
def MachineOfStep : Prop :=
  StepRefines → NewRefines → (∀ c, Determinism c) → EvalRefines ∧ SweepRefines ∧ ExplainRefines

end Lemma.Link
