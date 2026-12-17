module
public import Specification.Link.Scalars
public import Specification.Link.Answering
public import Specification.Ir.Soundness
public import Specification.Link.Objects

/-! The rule of a place, and the pure functions it uses, as refinements of the Lean.

`eval.steps.step ctx heap memo place cursor` is the Rust rule of a place. It gives `Done rs o`, the
places it reads and the outcome from them, or `Need q k`, the first place it reads that the memo has
no outcome of and the cursor `k`. It adds cells to the heap, and never changes one (`HeapExtends`).

`StepAt fam` is the refinement of the rule for the places whose expression is of the form `fam`:

* sound: what `Done` says is `Step c M π rs o` of the Lean, for the memo `M` of the entries so far;
* complete: whatever `Step c M π rs o` says for some `rs` and `o`, the Rust gives, never a panic
  and never `Need` (`Step` is a function of the outcomes of the places it reads: `Proofs.Explains`);
* need: `Need q` is a place that `M` has no outcome of, which a `Step` of an extension of `M` reads,
  and the places it reads before `q` are in `M`.

Where no `Step` exists for any extension of the memo the Rust may panic: nothing is stated.

`StepAt` is stated for the cursor 0. `StepCursor` says that a rule stepped again with the cursor its
`Need` gave, in a heap and a memo that extend those it was stepped in, gives what it gives with the
cursor 0.

`StepRefines.<family>` is `StepAt` for one family of the constructors of `Step`, and `StepRefines`
is their conjunction. `Pure.<name>` is the refinement of one pure function of the Rust against its
Lean definition. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir
open Classical

/-! ## Extending the heap -/

/-- The heap `h'` extends `h`: every id of `h` keeps its cell, every chunk of an array of `h` its
elements, and every type of `h` its index. -/
def HeapExtends (h h' : eval.heap.Heap) : Prop :=
  h.cells.val <+: h'.cells.val ∧ ChunksExtend h.ids.val h'.ids.val ∧
    ChunksExtend h.words.val h'.words.val ∧ ChunksExtend h.dims.val h'.dims.val ∧
    ChunksExtend h.rows.val h'.rows.val ∧ ChunksExtend h.args.val h'.args.val ∧
    ChunksExtend h.enclosings.val h'.enclosings.val ∧ h.types.val <+: h'.types.val

/-- What the rule of a place reads and gives, in the Rust and in the Lean. -/
def DoneRep (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (rs : alloc.vec.Vec eval.outcome.Place) (o : eval.outcome.Outcome) (rs' : List Place)
    (o' : Outcome) : Prop :=
  List.Forall₂ (PlaceRep nodes heap) rs.val rs' ∧ OutcomeRep nodes heap o o'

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

/-- On a narrow target the vector capacity bound also limits the length of a list traversal. -/
def HeapStepRoom (heap : eval.heap.Heap) : Prop :=
  HeapRoom heap ∨
    (heap.cells.val.length + 3 * 2 ^ 30 + 64 ≤ Usize.max ∧
     (∀ c ∈ heap.ids.val, (2 * c.val.length + 4) * 4 ≤ 2 ^ 31 - 1) ∧
     (∀ c ∈ heap.rows.val, (2 * c.val.length + 4) * 4 ≤ 2 ^ 31 - 1) ∧
     (∀ c ∈ heap.dims.val, (2 * c.val.length + 4) * 4 ≤ 2 ^ 31 - 1))

theorem HeapStepRoom.slack {heap : eval.heap.Heap} (h : HeapStepRoom heap) :
    heap.cells.val.length + 3 * 2 ^ 30 + 64 ≤ Usize.max := by
  rcases h with h | h
  · unfold HeapRoom at h
    omega
  · exact h.1

/-- The dimension of an amount has exponents of at most 2^40: the values of a typed answer have the
exponents of their types, within 1,024 (`Ty.WF`). -/
def _root_.Lemma.Ir.Value.DimBounded : Value → Prop
  | .amt _ (.dimension d) | .radical _ d => ∀ m, (d m).natAbs ≤ 2 ^ 40
  | _ => True

def _root_.Lemma.Ir.Outcome.DimBounded : Outcome → Prop
  | .val v => v.DimBounded
  | _ => True

/-- The number of elements of the list or table that an outcome is. -/
def _root_.Lemma.Ir.Outcome.listLen : Outcome → Nat
  | .val (.list ts) => ts.length
  | .val (.keyed rows) => rows.length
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

/-! ## The memo and the place of a rule

A rule is stepped on a memo of the entries of an answer (`total`, `explain`), or on a memo of the
outcomes that the places it reads may have in a world (`query`, `must`: a memo of witnesses, whose
entries are not given by the rules of their places). What the rules need of the memo and of the
place is stated here, and holds of both. -/

/-- The entries of a memo stand for the entries `es`, by place and outcome, and the index agrees with
the entries: `MemoRep` without the rules of the entries. -/
def MemoEntriesRep (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (m : eval.outcome.Memo) (es : List Entry) : Prop :=
  List.Forall₂ (EntryRep nodes heap) m.entries.val es ∧ MemoIndexAgrees m

/-- An outcome that a memo holds for a place is one that the rule of the place gives, from some memo,
where the rules read through it: the instance of an application, and a list or a table of a
`given` (`InstanceAt`). -/
def EntryOk (c : Ctx) (π : Place) (o : Outcome) : Prop :=
  (∀ f n args, π.expr = .apply f n args → ∃ (M : Memo) (rs : List Place), Step c M π rs o) ∧
  ∀ l fb ts, π.expr = .given l fb → o = .val (.list ts) →
    ∃ (M : Memo) (rs : List Place), Step c M π rs o

/-- The memo of a rule: one entry for each place, each `EntryOk`. -/
def MemoOk (c : Ctx) (es : List Entry) : Prop :=
  (es.map (·.place)).Nodup ∧ ∀ e ∈ es, EntryOk c e.place e.outcome

/-- A `given` with no argument, no fallback and no request value has only the violation `present`
that its rule gives (`PathRead.missing` reads it). -/
def PendingGivenOk (c : Ctx) (M : Memo) : Prop :=
  ∀ (Φ : Frame) (l : Nat) (o : Outcome), M ⟨Φ, .given l none⟩ = some o →
    Φ.instance.argument l = none → c.req (Φ.instance.path ++ [.label l]) = none →
    o = c.raise Φ .present

def SizeInputsOk (M : Memo) : Prop :=
  ∀ (Φ : Frame) (m u : Nat) (v : Value), M ⟨Φ, .sizeOf m u⟩ = some (.val v) →
    ∃ x, scaleFactor v = some x

def PendingOk (c : Ctx) (M : Memo) : Prop :=
  PendingGivenOk c M ∧ SizeInputsOk M

/-- A key has a range at most at its last part. -/
def KeyRangeLast (key : List Value) : Prop :=
  ∀ k v, key[k]? = some v → k + 1 < key.length → ∀ a b, v ≠ .range a b

/-- What a fold of the values `xs` of the type `T` with `op` has: `op` keeps `T`, every value of `T`
is of bounded dimension, and the values are of `T` (the partial results of a `sum` or a `product`
of a typed answer are of the type of its elements; for a `product` the exponents of the dimension
add, so that without the bound the Rust gives `Undefined` where `Ir.productOut` gives a value). -/
def Lists.FoldSide (op : Op) (T : Elem) (xs : List Value) : Prop :=
  opType op [(T, none), (T, none)] = some T ∧
    ((∀ w : Value, Ir.Value.OfElem w T → w.DimBounded) ∧
      ∃ P : Program, P.measures.length ≤ largest ∧
        (T = .number ∨ ∃ m, T = .measure m ∧ m.WF P)) ∧
    ∀ x ∈ xs, Ir.Value.OfElem x T

/-- What the rule of the place `π` needs of the memo `M` and of the place, besides what `StepEnv`
says: the room of what it reads and gives, the sizes of an application and of a unit, the types of
the values that a primitive, a fold and a sort read, distinct tables with keys of the right length
whose ranges are at their last part, and the violation `present` of a pending `given`. For the
memo of an answer and a place of a reachable answer, these follow from the plan
(`Proofs/Steps/SideAnswer.lean`). -/
structure StepSide (c : Ctx) (M : Memo) (π : Place) : Prop where
  /-- The distinct places that the rule reads and the elements of what it gives. -/
  cost : ∀ rs o, Step c M π rs o → rs.dedup.length ≤ longest ∧ o.listLen ≤ longest
  /-- The binders of the frame of an application. -/
  positions : ∀ f n args, π.expr = .apply f n args → π.frame.positions.length ≤ 2 ^ 28
  /-- The dimension of a unit. -/
  unitFits : ∀ fl, π.expr = .unit fl →
    (c.prog.factorsDim (fl.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2))).Fits64
  /-- The unit of a factor whose operand is an instance is a unit of a table of a definition. -/
  unitSizes : ∀ fl os, π.expr = .unit fl →
    Gets M (fl.map fun f => (⟨π.frame, f.1⟩ : Place)) os →
    ∀ (j : Nat) (q : Nat × Nat) (I : Instance), (fl.map fun f => (f.2.1, f.2.2.1))[j]? = some q →
      os[j]? = some (.val (.inst I)) →
      ∃ D ∈ c.prog.definitions, ∃ t ∈ D.tables, t.measure = q.1 ∧ ∃ r ∈ t.rows, r.name = q.2
  /-- The operands of a primitive and what it gives are of bounded dimension. -/
  prim : ∀ op xs, π.expr = .prim op xs → ∀ (os : List Outcome) (vals : List Value),
    Gets M (xs.map fun e => (⟨π.frame, e⟩ : Place)) os → os.mapM Outcome.value? = some vals →
    (∀ x ∈ vals, x.DimBounded) ∧ ∀ o', primOut c π.frame op vals = some o' → o'.DimBounded
  /-- The values of the bodies of a `sum`. -/
  sum : ∀ l b ty, π.expr = .sum l b ty → ∀ (x : Value) (ts : List Thunk) (os : List Outcome)
    (xs : List Value), M ⟨π.frame, l⟩ = some (.val x) → x.asList? = some ts →
    Gets M (elementPlaces (.sum l b ty) π.frame ts b) os → os.mapM Outcome.value? = some xs →
    Lists.FoldSide .add ty xs
  /-- The values of the bodies of a `product`. -/
  product : ∀ l b, π.expr = .product l b → ∀ (x : Value) (ts : List Thunk) (os : List Outcome)
    (xs : List Value), M ⟨π.frame, l⟩ = some (.val x) → x.asList? = some ts →
    Gets M (elementPlaces (.product l b) π.frame ts b) os → os.mapM Outcome.value? = some xs →
    ∃ T, Lists.FoldSide .mul T xs
  /-- The keys of a `sort` are of one ordered type. -/
  sort : ∀ l k dir, π.expr = .sort l k dir → ∀ (x : Value) (ts : List Thunk) (os : List Outcome)
    (xs : List Value), M ⟨π.frame, l⟩ = some (.val x) → x.asList? = some ts →
    Gets M (elementPlaces (.sort l k dir) π.frame ts k) os → os.mapM Outcome.value? = some xs →
    ∃ K : Elem, K.Ordered ∧ ∀ x ∈ xs, x.OfElem K
  /-- The table that `unique` and `index` read has distinct rows, with keys of their definitions. -/
  keyedTable : ∀ le, (π.expr = .unique le ∨ π.expr = .index le) → ∀ rl,
    M ⟨π.frame, le⟩ = some (.val (.keyed rl)) →
    Distinct rl ∧ ∀ r ∈ rl, c.prog.keyLen r.1.definition = some r.2.length
  /-- A key scan can visit each field and its owning row before deduplication. -/
  keyedRaw : ∀ le, (π.expr = .unique le ∨ π.expr = .index le) → ∀ v ts,
    M ⟨π.frame, le⟩ = some (.val v) → v.asList? = some ts →
    ts.length * (1 + Room.κ c.prog) < Usize.max
  /-- The keys of the rows that `unique` and `index` make have a range at most at their last part. -/
  keyedRangeLast : ∀ le, (π.expr = .unique le ∨ π.expr = .index le) → ∀ (v : Value)
    (ts : List Thunk) (rs : List Place) (os : List Outcome) (xs : List Value),
    M ⟨π.frame, le⟩ = some (.val v) → v.asList? = some ts → Keys c M ts rs os →
    os.mapM Outcome.value? = some xs →
    ∀ rl, c.prog.parseRows xs.length xs = some rl → ∀ r ∈ rl, KeyRangeLast r.2
  /-- The tables that a `lookup` reads have distinct rows. -/
  lookupDistinct : ∀ xt xks, π.expr = .lookup xt xks → ∀ π' ∈ (⟨π.frame, xt⟩ :: xks.map fun e =>
    (⟨π.frame, e⟩ : Place)), ∀ rows, M π' = some (.val (.keyed rows)) → Distinct rows
  /-- The keys of the table of a `lookup` have a range at most at their last part. -/
  lookupRangeLast : ∀ xt xks, π.expr = .lookup xt xks → ∀ rows,
    M ⟨π.frame, xt⟩ = some (.val (.keyed rows)) → ∀ r ∈ rows, KeyRangeLast r.2
  /-- A `given` reads pending paths only through the violation `present`. -/
  pending : ∀ l fb, π.expr = .given l fb → PendingOk c M
  unitFactors : ∀ fs, π.expr = .unit fs → SizeInputsOk M

/-- The input tables and limits used by a step, independently of the machine word width. -/
def StepInput (c : Ctx) : Prop :=
  c.prog.Encodable ∧ Annotations.Representable c.prog c.ann ∧ c.RequestRepresentable

theorem StepInput.of_representable {c : Ctx} (h : c.Representable) : StepInput c :=
  ⟨h.1.2, h.2⟩

theorem StepInput.of_encodable {c : Ctx} (h : c.Encodable) : StepInput c :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- What a rule starts from: a context of the Lean and of the Rust, a plan and an accepted request,
the working precision of the Rust, and a memo of the Rust for the entries `es` (`MemoOk`). -/
def StepEnv (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) : Prop :=
  CtxRep ctx heap c ∧ WfCtx ctx heap ∧ StepInput c ∧ c.δ = δRust ∧ Setup c c.ann L ∧
    MemoEntriesRep ctx.program.exprs.nodes.val heap memo es ∧ MemoOk c es ∧ HeapStepRoom heap ∧ CellsSmall heap

/-- `StepEnv` without the room of the heap: it is kept when the heap is extended by the cells that a
rule adds (the room is used once, where a rule starts). -/
def StepEnvCore (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) : Prop :=
  CtxRep ctx heap c ∧ WfCtx ctx heap ∧ StepInput c ∧ c.δ = δRust ∧ Setup c c.ann L ∧
    MemoEntriesRep ctx.program.exprs.nodes.val heap memo es ∧ MemoOk c es

theorem StepEnv.core {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (h : StepEnv ctx heap c L memo es) :
    StepEnvCore ctx heap c L memo es :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- The refinement of the rule of a place whose expression is of the form `fam`. -/
def StepAt (fam : Expr → Prop) : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place),
    StepEnv ctx heap c L memo es →
    PlaceRep ctx.program.exprs.nodes.val heap place π → fam π.expr →
    -- a number written in a place that a plan reaches is within the limit of exact arithmetic
    (∀ q, π.expr = .number q → Fits q) →
    (c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u) →
    -- what the rule needs of the memo and of the place
    StepSide c (Memo.ofEntries es) π →
    (∀ s heap', eval.steps.step ctx heap memo place 0#usize = .ok (s, heap') →
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
      CellsSmall heap' ∧
      match s with
      | .Done rs o =>
        (∃ rs' o', DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o') ∧
          ∀ rs' o', DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o' →
            Step c (Memo.ofEntries es) π rs' o' ∧
            -- the cells that a rule adds: a thunk and a frame for each read or element, and the
            -- list (the machine sums these over an answer: reads ≤ |answer|, lists ≤ 2^30)
            heap'.cells.val.length ≤ heap.cells.val.length + 16 + 4 * max rs'.dedup.length o'.listLen +
              suppliedCost c π + shapeCost π
      | .Need q _ =>
        (∃ πq, PlaceRep ctx.program.exprs.nodes.val heap' q πq) ∧
          heap'.cells.val.length ≤ heap.cells.val.length + 16 + suppliedCost c π + shapeCost π) ∧
    -- complete, and the place needed is the next one that the rule reads: for every extension of the
    -- memo in which the place has a rule, the Rust gives that rule when the memo has every place it
    -- reads, and otherwise needs the first place it reads that the memo has not
    ∀ (M' : Memo) rs' o', (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
      Step c M' π rs' o' → o'.DimBounded →
      ((∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
        ∃ rs o heap', eval.steps.step ctx heap memo place 0#usize = .ok (.Done rs o, heap') ∧
          DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o') ∧
      ((¬ ∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
        ∃ q k heap' πq, eval.steps.step ctx heap memo place 0#usize = .ok (.Need q k, heap') ∧
          PlaceRep ctx.program.exprs.nodes.val heap' q πq ∧
          ∃ pre post, rs' = pre ++ πq :: post ∧ Memo.ofEntries es πq = none ∧
            ∀ r ∈ pre, Memo.ofEntries es r ≠ none)

/-! ## The cursor -/

/-- The cursors that the rule of `place` may be stepped with in `heap` and `memo`: 0, and the
cursor that a `Need` of it gave in a heap and a memo of the plan `c` that these extend (the memo by
entries added after its own). -/
inductive CursorFrom (ctx : eval.context.Ctx) (c : Ctx) (L : Limits) (place : eval.outcome.Place) :
    eval.heap.Heap → eval.outcome.Memo → Usize → Prop
  | start (heap : eval.heap.Heap) (memo : eval.outcome.Memo) :
      CursorFrom ctx c L place heap memo 0#usize
  | need {heap0 heap1 heap : eval.heap.Heap} {memo0 memo : eval.outcome.Memo} {es0 : List Entry}
      {π : Place} {k0 k : Usize} {q : eval.outcome.Place} :
      CursorFrom ctx c L place heap0 memo0 k0 → StepEnv ctx heap0 c L memo0 es0 →
      PlaceRep ctx.program.exprs.nodes.val heap0 place π →
      eval.steps.step ctx heap0 memo0 place k0 = .ok (.Need q k, heap1) →
      HeapExtends heap1 heap → memo0.entries.val <+: memo.entries.val →
      CursorFrom ctx c L place heap memo k

/-- A rule stepped with a cursor of `CursorFrom` gives what it gives with the cursor 0, the heap
included, for a place that `StepAt` is stated for. -/
def StepCursor : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place)
    (k : Usize),
    StepEnv ctx heap c L memo es →
    PlaceRep ctx.program.exprs.nodes.val heap place π →
    (∀ q, π.expr = .number q → Fits q) →
    (c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u) →
    StepSide c (Memo.ofEntries es) π →
    CursorFrom ctx c L place heap memo k →
    eval.steps.step ctx heap memo place k = eval.steps.step ctx heap memo place 0#usize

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

/-! ## The cells a rule adds, relative to the objects it interns

A heap is hash-consed (`WfHeap`): every cell stands for one object of the model (`RoomLedger.SObj`),
and an object has at most one cell. So the cells a rule adds are counted by the objects it interns
that the heap did not hold (`Grow`), and a search that steps many rules pays each shared object once,
whatever the number of rules that intern it. `StepGrowAt objs flat fam` is that count for the
places whose expression is of the form `fam`: the step adds at most `flat c π` cells besides the
objects of `objs c M π` it newly holds, for every list `S` that holds those objects. `objs` lists the
objects that the Rust rule interns (read off `eval/steps.rs`, `eval/steps_lists.rs`,
`eval/given.rs`, `eval/cells.rs`), from the memo `M` of the entries so far, and `flat` the cells it
adds that are no such object. `StepRefinesGrow.<family>` is it for one family. -/

/-- **The cells a rule adds, relative to the objects it interns.** -/
def StepGrowAt (objs : Ctx → Memo → Place → List RoomLedger.SObj) (flat : Ctx → Place → Nat)
    (fam : Expr → Prop) : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place),
    StepEnv ctx heap c L memo es →
    PlaceRep ctx.program.exprs.nodes.val heap place π → fam π.expr →
    (∀ q, π.expr = .number q → Fits q) →
    (c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u) →
    StepSide c (Memo.ofEntries es) π →
    ∀ s heap', eval.steps.step ctx heap memo place 0#usize = .ok (s, heap') →
      ∀ S : List RoomLedger.SObj, (∀ x ∈ objs c (Memo.ofEntries es) π, x ∈ S) →
        Grow ctx.program.exprs.nodes.val S (flat c π) heap heap'

/-- The objects of `boolean`, `number`, `text` and `self`: the value (`value_bool`, `value_num`,
`Draft::Text`, `value_inst` of the instance of the frame). -/
def GrowObjs.leaf (π : Place) : List RoomLedger.SObj :=
  match π.expr with
  | .boolean b => [.val (.bool b)]
  | .number q => [.val (.num q)]
  | .text s => [.val (.text s)]
  | .self => [.val (.inst π.frame.instance)]
  | _ => []

/-- The objects of `name` and `binder`: the frame of the member a name reads (`member_place`); a
binder forces its thunk, which interns nothing. -/
def GrowObjs.nameBinder (π : Place) : List RoomLedger.SObj :=
  match π.expr with
  | .name l => [.frame (π.frame.instance.frame l)]
  | _ => []

/-- The objects of `project`: the frame of the member of the instance that the operand is
(`member_place`), once the memo has the operand; nothing before, or when it is no value. -/
def GrowObjs.project (M : Memo) (π : Place) : List RoomLedger.SObj :=
  match π.expr with
  | .project e l _ _ =>
    match M ⟨π.frame, e⟩ with
    | some (.val (.inst j)) => [.frame (j.frame l)]
    | _ => []
  | _ => []

/-- The objects of `apply`: the path of the frame's instance with the application, then with each
of the positions of the frame (`path_push`), the pending thunk of each argument (`thunk_pending`),
the instance (`make_instance`) and its value (`value_inst`). -/
def GrowObjs.apply (π : Place) : List RoomLedger.SObj :=
  match π.expr with
  | .apply f n args =>
    (List.range (π.frame.positions.length + 1)).map (fun k => .key (π.frame.instance.path ++
      [.application n] ++ (π.frame.positions.take k).map Segment.position)) ++
    args.map (fun a => .thunk (.pending a.2 π.frame)) ++
    [.inst (OutcomeChain.appInstW π.frame f n args),
      .val (.inst (OutcomeChain.appInstW π.frame f n args))]
  | _ => []

def StepRefinesGrow.leaf : Prop := StepGrowAt (fun _ _ π => GrowObjs.leaf π) (fun _ _ => 0) Fam.leaf
def StepRefinesGrow.nameBinder : Prop :=
  StepGrowAt (fun _ _ π => GrowObjs.nameBinder π) (fun _ _ => 0) Fam.nameBinder
def StepRefinesGrow.project : Prop :=
  StepGrowAt (fun _ M π => GrowObjs.project M π) (fun _ _ => 0) Fam.project
def StepRefinesGrow.apply : Prop :=
  StepGrowAt (fun _ _ π => GrowObjs.apply π) (fun _ _ => 0) Fam.apply

/-- `choose` reads its conditions and a body and interns nothing (`step_choose` takes the heap
unchanged). -/
def StepRefinesGrow.choose : Prop := StepGrowAt (fun _ _ _ => []) (fun _ _ => 0) Fam.choose

/-- The objects of `prim`, `range`, `lower`, `upper`, `member`, `and`, `or` and `violate`: those of
their outcome (`stepObjs`): the value, the violation of the sources of the operands (`strict`,
`junction`), or a raise (`prim_out`, `raise` of `violate`); nothing before the memo has what they
read (`gather`, `junction_reads` take the heap unchanged). -/
def StepRefinesGrow.prim : Prop := StepGrowAt stepObjs (fun _ _ => 0) Fam.prim
def StepRefinesGrow.strictOps : Prop := StepGrowAt stepObjs (fun _ _ => 0) Fam.strictOps
def StepRefinesGrow.junction : Prop := StepGrowAt stepObjs (fun _ _ => 0) Fam.junction
def StepRefinesGrow.violate : Prop := StepGrowAt stepObjs (fun _ _ => 0) Fam.violate

/-- The objects of `unit` before the sizes are read: the size frame of each instance that an
operand is (`size_places`, `make_frame`), once the memo has the operand. -/
def GrowObjs.unitFrames (M : Memo) (π : Place) : List RoomLedger.SObj :=
  match π.expr with
  | .unit fs => fs.filterMap fun f => match M ⟨π.frame, f.1⟩ with
    | some (.val (.inst j)) => some (.frame j.sizeFrame)
    | _ => none
  | _ => []

/-- The objects of `unit` and `sizeOf`: the size frames of `unit`, and those of the outcome
(`unit_out`, `size_out`). -/
def StepRefinesGrow.unitSize : Prop :=
  StepGrowAt (fun c M π => GrowObjs.unitFrames M π ++ stepObjs c M π) (fun _ _ => 0) Fam.unitSize

/-- The objects of `given` (`step_given`, `eval/given.rs`): the key of the member and the objects of
reading the value the request supplies there (`reqObjs`), read in the frame of the `given` at the
type of the member. Bound by an argument, the rule forces its thunk, which interns nothing. -/
noncomputable def GrowObjs.given (c : Ctx) (M : Memo) (π : Place) : List RoomLedger.SObj :=
  match π.expr with
  | .given l _ =>
    match π.frame.instance.argument l with
    | some _ => []
    | none =>
      match (c.prog.definitions[π.frame.instance.definition]?).bind (·.member l) with
      | some m => RoomCount.reqObjs c M ⟨π.frame, l, m.ty⟩ (π.frame.instance.path ++ [.label l])
      | none => []
  | _ => []

/-- `given` adds at most 7 cells besides its objects: the raises of a reading, all of the subject of
the frame of the `given` (`wrong` and a wrong path of a factor raise `shape` of the type of the
member, `reads_ratio` and `supplied_out` raise `withinExactLimit` of `mul` or `pow`, which are the
only faults of a product of numbers): one subject, three sources and the violation of each. With no
value supplied, the key and the raise of `present` are 4; a fallback adds the key only. -/
def StepRefinesGrow.given : Prop := StepGrowAt GrowObjs.given (fun _ _ => 7) Fam.given

/-! ### The list families -/

/-- The elements of the list operand `l` in the frame `Φ`, from the memo `M`: the thunks of the
list, or of the rows of a table (`Value.asList?`); none when the memo has no list there. -/
def GrowObjs.listOf (M : Memo) (Φ : Frame) (l : Expr) : List Thunk :=
  match M ⟨Φ, l⟩ with
  | some (.val v) =>
    match v.asList? with
    | some ts => ts
    | none => []
  | _ => []

/-- The objects of taking the elements `ts` of a list (`element`, cells.rs): the thunk of each
element, and for a row of a table the value of its instance (`value_inst`, `thunk_ready`); the
thunks of a list are cells the heap has. -/
def GrowObjs.elems (ts : List Thunk) : List RoomLedger.SObj :=
  ts.flatMap fun t => match t with
    | .ready v => [.val v, .thunk t]
    | .pending .. => [.thunk t]

/-- The objects of `list` and `append`: the pending thunk of each element of `list`
(`step_list`, `thunk_pending`), and the elements of both lists of `append` (`append_out`). -/
def GrowObjs.listAppend (M : Memo) (π : Place) : List RoomLedger.SObj :=
  match π.expr with
  | .list xs _ => xs.map fun e => .thunk (.pending e π.frame)
  | .append a b => GrowObjs.elems (GrowObjs.listOf M π.frame a) ++
      GrowObjs.elems (GrowObjs.listOf M π.frame b)
  | _ => []

/-- The objects of `list` and `append`, and those of their outcome (`value_list`, `strict`). -/
def StepRefinesGrow.listAppend : Prop :=
  StepGrowAt (fun c M π => GrowObjs.listAppend M π ++ stepObjs c M π) (fun _ _ => 0) Fam.listAppend

/-- The objects of `top`: the elements of the list that it keeps (`top_out`, `as_list_prefix`). -/
def GrowObjs.top (M : Memo) (π : Place) : List RoomLedger.SObj :=
  match π.expr with
  | .top l _ => GrowObjs.elems (GrowObjs.listOf M π.frame l)
  | _ => []

/-- The objects of `top`, and those of its outcome (`value_list`, `raise`, `strict`). -/
def StepRefinesGrow.top : Prop :=
  StepGrowAt (fun c M π => GrowObjs.top M π ++ stepObjs c M π) (fun _ _ => 0) Fam.top

/-- The frames of the elements `ts` of a list that the operator `op` reads in (`frame_extend`,
`element_place`), as `elementPlaces`. -/
def GrowObjs.extFrames (op : Expr) (Φ : Frame) (ts : List Thunk) : List Frame :=
  ts.mapIdx fun j t => Φ.extend op t (j + 1)

/-- The objects of `map`: the elements of the list, and for each the frame of the element and the
pending thunk of the body there (`step_map`, `frame_extend`, `thunk_pending`). -/
def GrowObjs.map (M : Memo) (π : Place) : List RoomLedger.SObj :=
  match π.expr with
  | .map l body => GrowObjs.elems (GrowObjs.listOf M π.frame l) ++
      (GrowObjs.extFrames π.expr π.frame (GrowObjs.listOf M π.frame l)).flatMap fun Φ' =>
        [.frame Φ', .thunk (.pending body Φ')]
  | _ => []

/-- The objects of `map`, and those of its outcome (`value_list`). -/
def StepRefinesGrow.map : Prop :=
  StepGrowAt (fun c M π => GrowObjs.map M π ++ stepObjs c M π) (fun _ _ => 0) Fam.map

/-- The objects of `first` and `last`: the element they take (`element`); forcing its thunk
interns nothing. -/
def GrowObjs.firstLast (M : Memo) (π : Place) : List RoomLedger.SObj :=
  match π.expr with
  | .first l | .last l => GrowObjs.elems (GrowObjs.listOf M π.frame l)
  | _ => []

/-- The objects of `first` and `last`, and those of their outcome (the raise of `listNotEmpty`). -/
def StepRefinesGrow.firstLast : Prop :=
  StepGrowAt (fun c M π => GrowObjs.firstLast M π ++ stepObjs c M π) (fun _ _ => 0) Fam.firstLast

/-- The objects of `any` and `all`: the elements of the list (`element`) and the frame of each
element that the condition is read in (`element_place`, `junction_stop`, `element_reads`). -/
def GrowObjs.anyAll (M : Memo) (π : Place) : List RoomLedger.SObj :=
  match π.expr with
  | .any l _ | .all l _ => GrowObjs.elems (GrowObjs.listOf M π.frame l) ++
      (GrowObjs.extFrames π.expr π.frame (GrowObjs.listOf M π.frame l)).map .frame
  | _ => []

/-- The objects of `any` and `all`, and those of their outcome (`junction`). -/
def StepRefinesGrow.anyAll : Prop :=
  StepGrowAt (fun c M π => GrowObjs.anyAll M π ++ stepObjs c M π) (fun _ _ => 0) Fam.anyAll

/-- The objects of `filter` and `sort`: the elements of the list (`element`) and the frame of each
element that the condition or the key is read in (`element_place`, `first_missing`,
`element_reads`); `keep` and `sort_thunks` intern nothing. -/
def GrowObjs.filterSort (M : Memo) (π : Place) : List RoomLedger.SObj :=
  match π.expr with
  | .filter l _ | .sort l _ _ => GrowObjs.elems (GrowObjs.listOf M π.frame l) ++
      (GrowObjs.extFrames π.expr π.frame (GrowObjs.listOf M π.frame l)).map .frame
  | _ => []

/-- The objects of `filter`, and those of its outcome (`value_list`, `strict`). -/
def StepRefinesGrow.filter : Prop :=
  StepGrowAt (fun c M π => GrowObjs.filterSort M π ++ stepObjs c M π) (fun _ _ => 0) Fam.filter

/-- The objects of `sort`, and those of its outcome (`value_list`, `strict`). -/
def StepRefinesGrow.sort : Prop :=
  StepGrowAt (fun c M π => GrowObjs.filterSort M π ++ stepObjs c M π) (fun _ _ => 0) Fam.sort

/-- The objects of `find`: the elements of the list (`element`) and the frame of each element that
the condition is read in (`frame_extend`, `find_reads`); forcing the element found interns
nothing. -/
def GrowObjs.find (M : Memo) (π : Place) : List RoomLedger.SObj :=
  match π.expr with
  | .find l _ => GrowObjs.elems (GrowObjs.listOf M π.frame l) ++
      (GrowObjs.extFrames π.expr π.frame (GrowObjs.listOf M π.frame l)).map .frame
  | _ => []

/-- The objects of `find`, and those of its outcome (the raise of `match`). -/
def StepRefinesGrow.find : Prop :=
  StepGrowAt (fun c M π => GrowObjs.find M π ++ stepObjs c M π) (fun _ _ => 0) Fam.find

/-- The values of the outcomes of the places `ps` in the memo `M`, in order; a place without a
value gives none. -/
def GrowObjs.values (M : Memo) (ps : List Place) : List Value :=
  ps.filterMap fun p => match M p with
    | some (.val v) => some v
    | _ => none

/-- The accumulator of the left fold of `op` from `acc` over `vs` at its first failing step, which
`fold_out` interns (`value_of_operand`) for the requirement that names it; none when no step
fails. -/
noncomputable def GrowObjs.foldFault (c : Ctx) (op : Op) : Value → List Value → List RoomLedger.SObj
  | _, [] => []
  | acc, v :: vs =>
    match op.apply c.δ [acc, v] with
    | some (.ok r) => GrowObjs.foldFault c op r vs
    | some (.error _) => operandObjs acc
    | none => []

/-- The objects of a sum of the values `xs` besides its outcome: the zero of its type (`zero_of`)
and the accumulator of the fold at its failing step. -/
noncomputable def GrowObjs.sumObjs (c : Ctx) (ty : Elem) (xs : List Value) : List RoomLedger.SObj :=
  match zeroOf ty with
  | some z => .val z :: GrowObjs.foldFault c .add z xs
  | none => []

/-- The objects of a product of the values `xs` besides its outcome: the accumulator of the fold
at its failing step. -/
noncomputable def GrowObjs.productObjs (c : Ctx) : List Value → List RoomLedger.SObj
  | v :: vs => GrowObjs.foldFault c .mul v vs
  | [] => []

/-- The objects of `sum` and `product`: the elements of the list (`element`), the frame of each
element that the body is read in (`element_place`), and the objects of the fold of the values of
the body (`sum_out`, `product_out`). -/
noncomputable def GrowObjs.sumProduct (c : Ctx) (M : Memo) (π : Place) : List RoomLedger.SObj :=
  match π.expr with
  | .sum l body ty => GrowObjs.elems (GrowObjs.listOf M π.frame l) ++
      (GrowObjs.extFrames π.expr π.frame (GrowObjs.listOf M π.frame l)).map .frame ++
      GrowObjs.sumObjs c ty
        (GrowObjs.values M (elementPlaces π.expr π.frame (GrowObjs.listOf M π.frame l) body))
  | .product l body => GrowObjs.elems (GrowObjs.listOf M π.frame l) ++
      (GrowObjs.extFrames π.expr π.frame (GrowObjs.listOf M π.frame l)).map .frame ++
      GrowObjs.productObjs c
        (GrowObjs.values M (elementPlaces π.expr π.frame (GrowObjs.listOf M π.frame l) body))
  | _ => []

/-- The objects of `sum` and `product`, and those of their outcome (`value_of_operand`, `raise`,
`strict`). -/
def StepRefinesGrow.sumProduct : Prop :=
  StepGrowAt (fun c M π => GrowObjs.sumProduct c M π ++ stepObjs c M π) (fun _ _ => 0)
    Fam.sumProduct

/-! ### The keyed families -/

/-- The instance that the element `t` of a list is, from the memo `M`: the value of a ready thunk,
or the outcome of the place of a pending one (`Forces`), when it is an instance. -/
def GrowObjs.forcedInst (M : Memo) : Thunk → Option Instance
  | .ready (.inst j) => some j
  | .pending e Φ =>
    match M ⟨Φ, e⟩ with
    | some (.val (.inst j)) => some j
    | _ => none
  | _ => none

/-- The frames of the members of the key of the instance `j` (`keyPlaces`; `key_place`,
`member_place`, `make_frame`). -/
def GrowObjs.keyFrames (c : Ctx) (j : Instance) : List Frame :=
  match c.prog.definitions[j.definition]? with
  | some D => D.key.map j.frame
  | none => []

/-- The objects of `unique` and `index` (`step_keyed`, `eval/steps_lists.rs`): the frame of each
member of the key of each element that is an instance (`key_read`, `key_place`, made when the member
is read), and for the rows of a table the value of the instance of each row (`item_outcomes`,
`value_inst`). The elements of a list are cells the heap has (`element_source`), so they intern
nothing. -/
def GrowObjs.keyed (c : Ctx) (M : Memo) (π : Place) : List RoomLedger.SObj :=
  match π.expr with
  | .unique l | .index l =>
    (match M ⟨π.frame, l⟩ with
     | some (.val (.keyed rows)) => rows.map fun r => .val (.inst r.1)
     | _ => []) ++
    (GrowObjs.listOf M π.frame l).flatMap fun t =>
      match GrowObjs.forcedInst M t with
      | some j => (GrowObjs.keyFrames c j).map .frame
      | none => []
  | _ => []

open Classical in
/-- The parts of a violation whose sources are all about the frame `Φ`: the subject of the frame
and each source. A raise of several requirements (`raise_all`, `Ctx.raiseAll`) interns them;
`outObjs` has the violation itself. -/
noncomputable def GrowObjs.violParts (c : Ctx) (Φ : Frame) : Outcome → List RoomLedger.SObj
  | .violation S _ =>
    if ∀ s ∈ S, s.subject = c.subject Φ then .subj (c.subject Φ) :: S.map .src else []
  | .val _ => []

/-- The parts of the violation that the rule of `π` gives (`violParts`), when it gives one. -/
noncomputable def GrowObjs.raiseAll (c : Ctx) (M : Memo) (π : Place) : List RoomLedger.SObj :=
  match stepOut c M π with
  | some o => GrowObjs.violParts c π.frame o
  | none => []

/-- The objects of `unique` and `index`, the parts of the violation of their keys, and the objects
of their outcome (`value_bool`, `intern_table`, `raise_all`, `strict`). -/
def StepRefinesGrow.keyed : Prop :=
  StepGrowAt (fun c M π => GrowObjs.keyed c M π ++ GrowObjs.raiseAll c M π ++ stepObjs c M π)
    (fun _ _ => 0) Fam.keyed

/-- `lookup` reads its table and keys and interns nothing before the memo has them (`gather`);
its objects are those of its outcome (`lookup_out`: `value_inst` of the instance of the row found,
or the raise of `match`; `strict`). -/
def StepRefinesGrow.lookup : Prop := StepGrowAt stepObjs (fun _ _ => 0) Fam.lookup

/-! ### Every place -/

/-- **The objects that the rule of a place interns**, by the family of its expression: those of
`StepRefinesGrow.<family>`. -/
noncomputable def GrowObjs.all (c : Ctx) (M : Memo) (π : Place) : List RoomLedger.SObj :=
  match π.expr with
  | .boolean _ | .number _ | .text _ | .self => GrowObjs.leaf π
  | .name _ | .binder _ => GrowObjs.nameBinder π
  | .project .. => GrowObjs.project M π
  | .apply .. => GrowObjs.apply π
  | .given .. => GrowObjs.given c M π
  | .unit _ | .sizeOf .. => GrowObjs.unitFrames M π ++ stepObjs c M π
  | .prim .. | .range .. | .lower _ | .upper _ | .member .. | .and _ | .or _ | .violate ..
  | .lookup .. => stepObjs c M π
  | .choose .. => []
  | .list .. | .append .. => GrowObjs.listAppend M π ++ stepObjs c M π
  | .map .. => GrowObjs.map M π ++ stepObjs c M π
  | .filter .. | .sort .. => GrowObjs.filterSort M π ++ stepObjs c M π
  | .find .. => GrowObjs.find M π ++ stepObjs c M π
  | .any .. | .all .. => GrowObjs.anyAll M π ++ stepObjs c M π
  | .sum .. | .product .. => GrowObjs.sumProduct c M π ++ stepObjs c M π
  | .top .. => GrowObjs.top M π ++ stepObjs c M π
  | .first _ | .last _ => GrowObjs.firstLast M π ++ stepObjs c M π
  | .unique _ | .index _ => GrowObjs.keyed c M π ++ GrowObjs.raiseAll c M π ++ stepObjs c M π

/-- **The cells that the rule of a place adds besides its objects**: the 7 of the raises of a
`given` (`StepRefinesGrow.given`), none at any other place. -/
def growFlat (π : Place) : Nat :=
  match π.expr with
  | .given .. => 7
  | _ => 0

/-- **The cells of the rule of every place, relative to the objects it interns.** -/
def StepRefinesGrow : Prop :=
  StepRefinesGrow.leaf ∧ StepRefinesGrow.nameBinder ∧ StepRefinesGrow.project ∧
  StepRefinesGrow.apply ∧ StepRefinesGrow.given ∧ StepRefinesGrow.unitSize ∧ StepRefinesGrow.prim ∧
  StepRefinesGrow.strictOps ∧ StepRefinesGrow.junction ∧ StepRefinesGrow.choose ∧
  StepRefinesGrow.violate ∧ StepRefinesGrow.listAppend ∧ StepRefinesGrow.map ∧
  StepRefinesGrow.filter ∧ StepRefinesGrow.sort ∧ StepRefinesGrow.find ∧ StepRefinesGrow.anyAll ∧
  StepRefinesGrow.sumProduct ∧ StepRefinesGrow.top ∧ StepRefinesGrow.firstLast ∧
  StepRefinesGrow.keyed ∧ StepRefinesGrow.lookup

/-- **The cells of the rule of any place**: `StepGrowAt` at the objects `GrowObjs.all` and the flat
charge `growFlat`, for every expression. -/
def StepGrowAll : Prop := StepGrowAt GrowObjs.all (fun _ π => growFlat π) (fun _ => True)

/-! ## The helpers of the rule that read the memo -/

/-- `force` of a thunk gives what `Forces` says: the places read and the outcome, or the place
that is needed. -/
def Helper.force : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (t : Usize) (T : Thunk),
    StepEnvCore ctx heap c L memo es →
    ThunkRep ctx.program.exprs.nodes.val heap t.val T →
    (∀ rs o, eval.reads.force heap memo t = .ok (.Got rs o) →
      ∃ rs' o', DoneRep ctx.program.exprs.nodes.val heap rs o rs' o' ∧
        Forces (Memo.ofEntries es) T rs' o') ∧
    (∀ rs' o', Forces (Memo.ofEntries es) T rs' o' →
      ∃ rs o, eval.reads.force heap memo t = .ok (.Got rs o) ∧
        DoneRep ctx.program.exprs.nodes.val heap rs o rs' o') ∧
    (∀ q, eval.reads.force heap memo t = .ok (.Need q) →
      ∀ πq, PlaceRep ctx.program.exprs.nodes.val heap q πq →
        ∃ e Φ, T = .pending e Φ ∧ πq = ⟨Φ, e⟩ ∧ Memo.ofEntries es πq = none) ∧
    -- it ends, and the place it needs is a place
    (∃ r, eval.reads.force heap memo t = .ok r) ∧
    ∀ q, eval.reads.force heap memo t = .ok (.Need q) →
      ∃ πq, PlaceRep ctx.program.exprs.nodes.val heap q πq

/-- `gather` reads the places in order: the outcomes, or the first place with none. -/
def Helper.gather : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (ps : Slice eval.outcome.Place) (ps' : List Place),
    StepEnvCore ctx heap c L memo es →
    List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) ps.val ps' →
    (∀ os, eval.reads.gather memo ps = .ok (.Got os) →
      ∃ os', List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) os os' ∧
        Gets (Memo.ofEntries es) ps' os') ∧
    (∀ os', Gets (Memo.ofEntries es) ps' os' →
      ∃ os, eval.reads.gather memo ps = .ok (.Got os) ∧
        List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) os os') ∧
    (∀ q, eval.reads.gather memo ps = .ok (.Need q) →
      ∀ πq, PlaceRep ctx.program.exprs.nodes.val heap q πq →
        ∃ pre post, ps' = pre ++ πq :: post ∧ Memo.ofEntries es πq = none ∧
          ∀ r ∈ pre, Memo.ofEntries es r ≠ none) ∧
    -- it ends, and the place it needs is a place
    (∃ r, eval.reads.gather memo ps = .ok r) ∧
    ∀ q, eval.reads.gather memo ps = .ok (.Need q) →
      ∃ πq, PlaceRep ctx.program.exprs.nodes.val heap q πq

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
    PathRep heap q.val k →
    heap.cells.val.length + 3 * k.length + 8 < Usize.max →
    ∀ i rs, InstanceAt c (Memo.ofEntries es) k i rs →
      ∃ j rs' heap', eval.given.instance_at ctx heap memo q = .ok (.Found j rs', heap') ∧
        HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
        InstanceRep ctx.program.exprs.nodes.val heap' j.val i ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap') rs'.val rs

/-- `instance_at` for a path that `InstanceAt` finds in an extension of the memo: it ends, with an
instance that `InstanceAt` finds in the memo, or with the first place that the memo has no outcome
of, which the extension reads after places that the memo has. -/
def Helper.instanceAtNeed : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (q : Usize) (k : Key),
    StepEnvCore ctx heap c L memo es →
    PathRep heap q.val k →
    heap.cells.val.length + 3 * k.length + 8 < Usize.max →
    ∀ (M' : Memo) i rs, (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
      InstanceAt c M' k i rs →
      ∃ s heap', eval.given.instance_at ctx heap memo q = .ok (s, heap') ∧
        HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
        match s with
        | .Found j rs' =>
          ∀ I rs'', InstanceRep ctx.program.exprs.nodes.val heap' j.val I →
            List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap') rs'.val rs'' →
            InstanceAt c (Memo.ofEntries es) k I rs''
        | .Need p =>
          (∃ πp, PlaceRep ctx.program.exprs.nodes.val heap' p πp) ∧
            ∀ πp, PlaceRep ctx.program.exprs.nodes.val heap' p πp →
              NeedOfReads (Memo.ofEntries es) (fun M'' rs => InstanceAt c M'' k i rs) πp

/-! ## The reading of a supplied value -/



/-- What a supplied value is read for (`Sup` of the Rust): the frame of the `given`, its instance,
the definition and the label of the member, and the type of the member. -/
def SupRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (s : eval.given.Sup)
    (Φ : Frame) (I : Instance) (l : Nat) (T : Ty) : Prop :=
  FrameRep nodes heap s.frame.val Φ ∧ InstanceRep nodes heap s.instance.val I ∧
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
    HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
    CellsSmall heap' ∧
    match st with
    | .Done rs o =>
      (∃ rs' o', DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o') ∧
        ∀ rs' o', DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o' →
          ReadsSup c (Memo.ofEntries es) Φ I l Tm T rv rs' o' ∧
            heap'.cells.val.length ≤ heap.cells.val.length + 15 + 4 * max rs'.dedup.length o'.listLen
    | .Need q _ =>
      (∃ πq, PlaceRep ctx.program.exprs.nodes.val heap' q πq) ∧
        heap'.cells.val.length ≤ heap.cells.val.length + 15) ∧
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

/-- How the Rust classifies a path that an amount names, for the Lean `PathMade` and `PathPending`
of the key `k` (`Pending` holds the path before the first row that the request does not make, and
the label of its list). -/
def ClassRep (c : Ctx) (heap : eval.heap.Heap) : eval.given.PathClass → Key → Prop
  | .Made, k => c.PathMade k
  | .Pending b lb, k => ∃ (q' : Key) (l j : Nat) (rest : Key), PathRep heap b.val q' ∧
      NatRep lb l ∧ k = q' ++ [.label l, .position j] ++ rest ∧ c.PathMade q' ∧
      c.req (q' ++ [.label l]) = none ∧ c.PathPending k
  | .Wrong, k => ¬ (c.PathMade k ∨ c.PathPending k)

/-- `classify` of the path of a key says which of `PathMade`, `PathPending` or neither it is. -/
def Helper.classify : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (q : Usize) (k : Key),
    StepEnvCore ctx heap c L memo es → PathRep heap q.val k →
    heap.cells.val.length + 8 * (k.length + 3) < Usize.max →
    ∃ cls heap', eval.given.classify ctx heap q = .ok (cls, heap') ∧ HeapExtends heap heap' ∧
      WfHeap ctx.program.exprs.nodes.val heap' ∧ ClassRep c heap' cls k

/-- `path_read` of a classified path that is read (`PathRead`): what it gives is a `PathRead` of the
memo (and no other); and for every extension `M'` of the memo and every `PathRead` of `M'`, it gives
the places and the outcome of it when the memo has every place that it reads, and otherwise the
first place that it reads that the memo has not. -/
def Helper.pathRead : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (q : Usize) (k : Key)
    (cls : eval.given.PathClass),
    StepEnvCore ctx heap c L memo es → PendingOk c (Memo.ofEntries es) → PathRep heap q.val k →
    ClassRep c heap cls k → (c.PathMade k ∨ c.PathPending k) →
    heap.cells.val.length + 8 * (k.length + 3) < Usize.max →
    (∀ r heap', eval.given.path_read ctx heap memo q cls = .ok (r, heap') →
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
      match r with
      | .Ok (rs, o) =>
        (∃ rs' o', DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o') ∧
          ∀ rs' o', DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o' →
            PathRead c (Memo.ofEntries es) k o' rs'
      | .Err p => ∃ πp, PlaceRep ctx.program.exprs.nodes.val heap' p πp) ∧
    ∀ (M' : Memo) rs' o', (∀ x v, Memo.ofEntries es x = some v → M' x = some v) →
      PathRead c M' k o' rs' →
      ((∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
        ∃ rs o heap', eval.given.path_read ctx heap memo q cls = .ok (.Ok (rs, o), heap') ∧
          DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o') ∧
      ((¬ ∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
        ∃ p heap' πp, eval.given.path_read ctx heap memo q cls = .ok (.Err p, heap') ∧
          PlaceRep ctx.program.exprs.nodes.val heap' p πp ∧
          ∃ pre post, rs' = pre ++ πp :: post ∧ Memo.ofEntries es πp = none ∧
            ∀ r ∈ pre, Memo.ofEntries es r ≠ none)

/-- `reads_amount`: an amount that has the shape of the member: what each path gives
(`PathsReadW`), then the sizes, as a strict operator (`ReadsSup.amount`). -/
def Helper.readsAmount : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (s : eval.given.Sup) (n : math.rationals.Rational)
    (fs : Slice eval.request.ReqFactor) (Φ : Frame) (I : Instance) (l : Nat) (Tm : Ty) (M' : Meas)
    (nq : ℚ) (fl : List (Key × Nat × Nat × Int)),
    StepEnvCore ctx heap c L memo es → PendingOk c (Memo.ofEntries es) →
    SupRep ctx.program.exprs.nodes.val heap s Φ I l Tm →
    Rational.Valid n → Rational.toQ n = nq →
    List.Forall₂ (ReqFactorRep heap) fs.val fl →
    Shape c I.definition l (.elem (.measure M')) (.amount nq fl) →
    heap.cells.val.length + (ReqVal.amount nq fl).cost + 8 < Usize.max → CellsSmall heap →
    ReadsSupAt ctx heap c es Φ I l Tm (.elem (.measure M')) (.amount nq fl)
      (eval.given.reads_amount ctx heap memo s n fs)

/-! ## The pure functions of the rule -/

/-- A Rust outcome that may be none, and the Lean one. -/
def OptOutcomeRep (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (r : Option eval.outcome.Outcome) (l : Option Outcome) : Prop :=
  match r, l with
  | none, none => True
  | some o, some o' => OutcomeRep nodes heap o o'
  | _, _ => False

/-- The values of the ids of a slice. -/
def ValuesRep (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (vs : Slice Usize) (xs : List Value) : Prop :=
  List.Forall₂ (ValueRep nodes heap) (vs.val.map (·.val)) xs

/-- What a pure function starts from: the program of the context, a well formed heap, a frame, and
the tables of the context agree with its program and annotations. -/
def PureEnv (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) : Prop :=
  ProgramRep ctx.program c.prog ∧ WfProgram ctx.program ∧
    WfHeap ctx.program.exprs.nodes.val heap ∧ c.δ = δRust ∧ HeapStepRoom heap ∧ CellsSmall heap ∧
    TablesRep ctx.program ctx.annotations ctx.tables

/-- A function that gives an optional outcome and a heap that extends the heap and is well formed,
and what the Lean gives. -/
def GivesOutcome (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (run : Result (Option eval.outcome.Outcome × eval.heap.Heap)) (l : Option Outcome) : Prop :=
  ∃ r heap', run = .ok (r, heap') ∧ HeapExtends heap heap' ∧
    WfHeap ctx.program.exprs.nodes.val heap' ∧
    OptOutcomeRep ctx.program.exprs.nodes.val heap' r l

/-- The sources of a violation, deduplicated (`Sources.dedup`). -/
def Pure.dedup : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (vs : Slice Usize) (ss : List Source),
    PureEnv ctx heap c →
    List.Forall₂ (SourceRep ctx.program.exprs.nodes.val heap) (vs.val.map (·.val)) ss →
    ∃ out, eval.outcomes.dedup vs = .ok out ∧
      List.Forall₂ (SourceRep ctx.program.exprs.nodes.val heap) (ids out)
        (Sources.dedup ss)

/-- `Outcome.combined`: the violation of the operands. -/
def Pure.combined : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (os : Slice eval.outcome.Outcome)
    (os' : List Outcome), PureEnv ctx heap c →
    List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) os.val os' →
    GivesOutcome ctx heap (eval.outcomes.combined heap os) (Outcome.combined os')

/-- `strict os f`: the values of the operands when they are all values, otherwise the violation
of the operands. -/
def Pure.strict : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (os : Slice eval.outcome.Outcome)
    (os' : List Outcome), PureEnv ctx heap c →
    List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) os.val os' →
    ∃ r heap', eval.outcomes.strict heap os = .ok (r, heap') ∧ HeapExtends heap heap' ∧
      WfHeap ctx.program.exprs.nodes.val heap' ∧
      match r with
      | .Values vs => ∃ xs, os'.mapM Outcome.value? = some xs ∧
          List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap') (ids vs) xs
      | .Violation o => ¬ os'.all Outcome.IsVal ∧
          OptOutcomeRep ctx.program.exprs.nodes.val heap' (some o) (Outcome.combined os')

/-- `junction absorbing os`. -/
def Pure.junction : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (b : Bool)
    (os : Slice eval.outcome.Outcome) (os' : List Outcome), PureEnv ctx heap c →
    List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) os.val os' →
    ∃ o heap', eval.outcomes.junction heap b os = .ok (o, heap') ∧ HeapExtends heap heap' ∧
      WfHeap ctx.program.exprs.nodes.val heap' ∧
      OptOutcomeRep ctx.program.exprs.nodes.val heap' (some o) (Ir.junction b os')

/-! ## `Pure.primOut` for operands and a result of bounded dimensions

`Pure.primOut` says what `prim_out` gives for every well formed heap. For values whose dimensions
are not within 2^40 it is false: the Rust holds an exponent in an `i64`, and where the sum of two
exponents of 2^62 leaves it (`Applied::Undefined`, `engine/src/core/primitives.rs`), the Lean has the
value `exact .num (d + e) (a * b)`, so that `prim_out` gives `none` where `Ir.primOut` gives a
value. The values of a typed answer have the exponents of their types, within 1,024 (`Ty.WF`):
`Pure.primOutBounded` is `Pure.primOut` for operands that are, and a result that is. -/

/-- `primOut c Φ op vs`, for values whose dimensions are within 2^40 and a result that is too. -/
def Pure.primOutBounded : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (op : ir.syntax.Op) (vs : Slice Usize) (xs : List Value), PureEnv ctx heap c →
    FrameRep ctx.program.exprs.nodes.val heap frame.val Φ →
    ValuesRep ctx.program.exprs.nodes.val heap vs xs →
    (∀ x ∈ xs, x.DimBounded) →
    (∀ v, Ir.primOut c Φ (opIr op) xs = some (.val v) → v.DimBounded) →
    GivesOutcome ctx heap (eval.outcomes.prim_out ctx heap frame op vs) (Ir.primOut c Φ (opIr op) xs)

/-- The scalar of a value (`scOf`). -/
def ScRep : primitives.Sc → Sc → Prop
  | .Bool b, .bool c => b = c
  | .Num r, .num q => Rational.Valid r ∧ Rational.toQ r = q
  | .Radical x, .radical a => x.Valid ∧ (primitives.Sc.Radical x).toIr = .radical a
  | .Pair x, .radical a => x.Valid ∧ (primitives.Sc.Pair x).toIr = .radical a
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
    PureEnv ctx heap c → ValueRep ctx.program.exprs.nodes.val heap v.val x →
    ∃ r, eval.orders.sc_of heap v = .ok r ∧
      match r, Ir.scOf x with
      | none, none => True
      | some s, some t => ScRep s t
      | _, _ => False

/-- `opCmp a b`. -/
def Pure.opCmp : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (a b : Usize) (x y : Value),
    PureEnv ctx heap c → ValueRep ctx.program.exprs.nodes.val heap a.val x →
    ValueRep ctx.program.exprs.nodes.val heap b.val y →
    ∃ r, eval.orders.op_cmp heap a b = .ok r ∧
      match r, Ir.opCmp x y with
      | none, none => True
      | some o, some p => OrderingRep o p
      | _, _ => False

/-- `orderedRange a b`: a range with its ends in order. -/
def Pure.orderedRange : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (a b : Usize) (x y : Value),
    PureEnv ctx heap c → ValueRep ctx.program.exprs.nodes.val heap a.val x →
    ValueRep ctx.program.exprs.nodes.val heap b.val y →
    ∃ r heap', eval.orders.ordered_range heap a b = .ok (r, heap') ∧ HeapExtends heap heap' ∧
      WfHeap ctx.program.exprs.nodes.val heap' ∧
      ValueRep ctx.program.exprs.nodes.val heap' r.val (Ir.orderedRange x y)

/-- `partMatches part x`. -/
def Pure.partMatches : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (p : Usize) (v : Value)
    (s : primitives.Sc) (t : Sc), PureEnv ctx heap c →
    ValueRep ctx.program.exprs.nodes.val heap p.val v → ScRep s t →
    ∃ b, eval.orders.part_matches heap p s = .ok b ∧ (b = true ↔ Ir.partMatches v t)

/-- `Conflict a b`: two keys that some values match both. -/
def Pure.conflict : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (a b : Slice Usize)
    (xs ys : List Value), PureEnv ctx heap c →
    ValuesRep ctx.program.exprs.nodes.val heap a xs →
    ValuesRep ctx.program.exprs.nodes.val heap b ys →
    ∃ r, eval.orders.conflict heap a b = .ok r ∧ (r = true ↔ Ir.Conflict xs ys)

/-- `EmptyPart`: a range that contains no value. -/
def Pure.emptyPart : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (p : Usize) (v : Value),
    PureEnv ctx heap c → ValueRep ctx.program.exprs.nodes.val heap p.val v →
    ∃ r, eval.orders.empty_part heap p = .ok r ∧ (r = true ↔ Ir.EmptyPart v)

/-- `rangeOut`. -/
def Pure.rangeOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (vs : Slice Usize) (xs : List Value),
    PureEnv ctx heap c → ValuesRep ctx.program.exprs.nodes.val heap vs xs →
    GivesOutcome ctx heap (eval.lists.range_out heap vs) (Ir.rangeOut xs)

/-- `endOut upper` (`lower` and `upper`). -/
def Pure.endOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (u : Bool) (vs : Slice Usize)
    (xs : List Value), PureEnv ctx heap c →
    ValuesRep ctx.program.exprs.nodes.val heap vs xs →
    ∃ r, eval.lists.end_out heap u vs = .ok r ∧
      OptOutcomeRep ctx.program.exprs.nodes.val heap r (Ir.endOut u xs)

def Pure.memberOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (vs : Slice Usize) (xs : List Value),
    PureEnv ctx heap c → ValuesRep ctx.program.exprs.nodes.val heap vs xs →
    GivesOutcome ctx heap (eval.lists.member_out heap vs) (Ir.memberOut xs)

def Pure.appendOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (vs : Slice Usize) (xs : List Value),
    PureEnv ctx heap c → ValuesRep ctx.program.exprs.nodes.val heap vs xs →
    GivesOutcome ctx heap (eval.lists.append_out heap vs) (Ir.appendOut xs)

/-- `keep ts vs`: the elements whose condition is true. -/
def Pure.keep : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (ts vs : Slice Usize)
    (ts' : List Thunk) (xs : List Value), PureEnv ctx heap c →
    List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap) (ts.val.map (·.val)) ts' →
    ValuesRep ctx.program.exprs.nodes.val heap vs xs →
    ∃ out, eval.lists.keep heap ts vs = .ok out ∧
      List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap) (ids out) (Ir.keep ts' xs)

/-- `sortThunks descending ts ks`: the stable sort by key. -/
def Pure.sortThunks : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (d : Bool) (ts ks : Slice Usize)
    (ts' : List Thunk) (xs : List Value), PureEnv ctx heap c →
    List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap) (ts.val.map (·.val)) ts' →
    ValuesRep ctx.program.exprs.nodes.val heap ks xs →
    -- the keys of a typed sort are values of one ordered type (`Typed.sort`)
    (∃ K : Elem, K.Ordered ∧ ∀ x ∈ xs, Ir.Value.OfElem x K) →
    ∃ out, eval.lists.sort_thunks heap d ts ks = .ok out ∧
      List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap) (ids out)
        (Ir.sortThunks d ts' xs)

def Pure.sumOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (ty : ir.syntax.Elem) (T : Elem) (vs : Slice Usize) (xs : List Value), PureEnv ctx heap c →
    vs.val.length ≤ 2 ^ 30 →
    FrameRep ctx.program.exprs.nodes.val heap frame.val Φ → ElemRep ty T →
    ValuesRep ctx.program.exprs.nodes.val heap vs xs → Lists.FoldSide .add T xs →
    GivesOutcome ctx heap (eval.lists.sum_out ctx heap frame ty vs) (Ir.sumOut c Φ T xs)

def Pure.productOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (vs : Slice Usize) (xs : List Value), PureEnv ctx heap c → vs.val.length ≤ 2 ^ 30 →
    FrameRep ctx.program.exprs.nodes.val heap frame.val Φ →
    ValuesRep ctx.program.exprs.nodes.val heap vs xs → (∃ T, Lists.FoldSide .mul T xs) →
    GivesOutcome ctx heap (eval.lists.product_out ctx heap frame vs) (Ir.productOut c Φ xs)

def Pure.topOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (vs : Slice Usize) (xs : List Value), PureEnv ctx heap c →
    FrameRep ctx.program.exprs.nodes.val heap frame.val Φ →
    ValuesRep ctx.program.exprs.nodes.val heap vs xs →
    GivesOutcome ctx heap (eval.lists.top_out ctx heap frame vs) (Ir.topOut c Φ xs)

/-- `parseRows`: the rows of a table from the values of the elements of a keyed list. -/
def Pure.parseRows : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (vs : Slice Usize) (xs : List Value),
    PureEnv ctx heap c → ValuesRep ctx.program.exprs.nodes.val heap vs xs →
    ∃ r, eval.keyed.parse_rows ctx heap vs = .ok r ∧
      match r, c.prog.parseRows xs.length xs with
      | none, none => True
      | some rows, some rows' => RowsRep ctx.program.exprs.nodes.val heap (vs.val.map (·.val)) rows.val
          rows'
      | _, _ => False

def Pure.keyedOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (index : Bool) (vs : Slice Usize) (xs : List Value), PureEnv ctx heap c →
    FrameRep ctx.program.exprs.nodes.val heap frame.val Φ →
    ValuesRep ctx.program.exprs.nodes.val heap vs xs →
    GivesOutcome ctx heap (eval.keyed.keyed_out ctx heap frame index vs) (Ir.keyedOut c Φ index xs)

def Pure.lookupOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (vs : Slice Usize) (xs : List Value), PureEnv ctx heap c →
    FrameRep ctx.program.exprs.nodes.val heap frame.val Φ →
    ValuesRep ctx.program.exprs.nodes.val heap vs xs →
    GivesOutcome ctx heap (eval.keyed.lookup_out ctx heap frame vs) (Ir.lookupOut c Φ xs)

/-- `key_len`: the number of members of the key of an instance (`Program.keyLen`). -/
def Pure.keyLen : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (i : Usize) (I : Instance),
    PureEnv ctx heap c → InstanceRep ctx.program.exprs.nodes.val heap i.val I →
    (c.prog.keyLen I.definition).isSome →
    ∃ n, eval.keyed.key_len ctx heap i = .ok n ∧ c.prog.keyLen I.definition = some n.val

/-- `key_place`: the place of the member at a position of the key of an instance, made when it is
read: the position of `keyPlaces`; the heap gains at most the frame. -/
def Pure.keyPlace : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (i m : Usize) (I : Instance)
    (ps : List Place),
    PureEnv ctx heap c → InstanceRep ctx.program.exprs.nodes.val heap i.val I →
    keyPlaces c.prog I = some ps → m.val < ps.length →
    ∃ p heap', eval.keyed.key_place ctx heap i m = .ok (p, heap') ∧ HeapExtends heap heap' ∧
      WfHeap ctx.program.exprs.nodes.val heap' ∧ CellsSmall heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      ∀ q, ps[m.val]? = some q → PlaceRep ctx.program.exprs.nodes.val heap' p q

/-- A symbolic product is attempted only for aligned inputs containing
a radical. Each such size has passed the numeric and positivity checks. -/
def F1.ScaleInputs (xs : List Value) (count : Nat) : Prop :=
  xs.length = count → (∃ (j : Nat) (r : Radical) (D : Dimension),
    xs[j]? = some (.radical r D)) →
    xs.length ≤ 2 ^ 51 ∧ ∃ ss, List.Forall₂ (fun x s => scaleFactor x = some s) xs ss

/-- `unitOut`: the product of the sizes of units to their exponents, as an amount. -/
def Pure.unitOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (exps : Slice I64) (dim : Slice (Usize × I64)) (vs : Slice Usize) (xs : List Value)
    (es : List Int) (d : Dimension), PureEnv ctx heap c →
    FrameRep ctx.program.exprs.nodes.val heap frame.val Φ →
    exps.val.map (·.val) = es → DimListRep dim.val d →
    ValuesRep ctx.program.exprs.nodes.val heap vs xs →
    ∀ names : List (Nat × Nat), names.length = es.length → F1.ScaleInputs xs es.length →
      GivesOutcome ctx heap (eval.units.unit_out ctx heap frame exps dim vs)
        (Ir.unitOut c Φ names es d xs)

/-- `sizeOut`: the size of a unit from the outcome of its row. -/
def Pure.sizeOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame m u : Usize) (Φ : Frame)
    (ml ul : Nat) (o : eval.outcome.Outcome) (o' : Outcome), PureEnv ctx heap c →
    FrameRep ctx.program.exprs.nodes.val heap frame.val Φ → NatRep m ml → NatRep u ul →
    OutcomeRep ctx.program.exprs.nodes.val heap o o' →
    GivesOutcome ctx heap (eval.units.size_out ctx heap frame m u o) (Ir.sizeOut c Φ ml ul o')

/-! ## `Pure.sizePlaces` for units that the table of the program has

`Pure.sizePlaces` is false for a name that is no unit of a table of the program: `Ctx::size_of_expr`
panics (`BUG: every unit of a table has its sizeOf expression`), for it looks the node `sizeOf m u`
up in the table, which `Prepared::new` fills for the units of the tables only. -/

/-- `Pure.sizePlaces` for names whose `sizeOf` expression the table has, and fewer than 2^44 names. -/
def Pure.sizePlacesNodes : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (names : Slice (Usize × Usize)) (os : Slice eval.outcome.Outcome) (os' : List Outcome),
    PureEnv ctx heap c → heap.cells.val.length + names.val.length + 1 ≤ Usize.max →
    List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) os.val os' →
    ∀ nl : List (Nat × Nat), List.Forall₂ (fun (p : Usize × Usize) (q : Nat × Nat) =>
        NatRep p.1 q.1 ∧ NatRep p.2 q.2) names.val nl →
      (∀ q ∈ nl, ∃ i, ExprRep ctx.program.exprs.nodes.val i (.sizeOf q.1 q.2)) →
      ∃ r heap', eval.units.size_places ctx heap names os = .ok (r, heap') ∧
        HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧
        heap'.cells.val.length ≤ heap.cells.val.length + names.val.length ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap') r.val
          (Ir.sizePlaces nl os')

/-- Every pure function. -/
def PureRefines : Prop :=
  Pure.dedup ∧ Pure.combined ∧
  Pure.strict ∧ Pure.junction ∧ Pure.primOutBounded ∧ Pure.scOf ∧ Pure.opCmp ∧ Pure.orderedRange ∧
  Pure.partMatches ∧ Pure.conflict ∧ Pure.emptyPart ∧ Pure.rangeOut ∧ Pure.endOut ∧
  Pure.memberOut ∧ Pure.appendOut ∧ Pure.keep ∧ Pure.sortThunks ∧ Pure.sumOut ∧
  Pure.productOut ∧ Pure.topOut ∧ Pure.parseRows ∧ Pure.keyedOut ∧ Pure.lookupOut ∧
  Pure.keyLen ∧ Pure.keyPlace ∧ Pure.unitOut ∧ Pure.sizeOut ∧ Pure.sizePlacesNodes

/-! ## The machine -/

/-- The machine meets the laws of the functions when the rule of every place does (the pure
functions are not needed here): `eval`, `sweep`, `total` and `explain` end, give the answers of their
laws within the bound, for the root places, the swept places and every place of the request. -/
def MachineOfStep : Prop :=
  StepRefines → StepCursor → NewRefines → (∀ c, Determinism c) →
    EvalRefines ∧ SweepRefines ∧ TotalRefines ∧ ExplainRefines

end Lemma.Link
