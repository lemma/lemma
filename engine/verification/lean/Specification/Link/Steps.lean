module
public import Specification.Link.Answering
public import Specification.Ir.Soundness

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

/-- The heap has room for what a rule adds: it has at most an eighth of the indices as cells, which
the machine checks before every rule (`place_room`). A rule adds fewer cells than the rest: a few
for each place it reads, each element of what it gives and each item of a supplied value, and
these are within a 64th of the indices each (`StepSide.cost`, `Request::step_room`). -/
def HeapStepRoom (heap : eval.heap.Heap) : Prop := heap.cells.val.length ≤ heapRoom

/-- A heap with room has six 64ths of the indices and 64 more left. -/
theorem HeapStepRoom.slack {heap : eval.heap.Heap} (h : HeapStepRoom heap) :
    heap.cells.val.length + 6 * stepRoom + 64 ≤ Usize.max := by
  unfold HeapStepRoom at h
  have : 4294967295 ≤ Usize.max := by scalar_tac
  omega

/-- The dimension of an amount has exponents of at most 2^40. It is a premise of the rules, not a
limit: the exponents of the types of a program that `plan` accepts are within 1,024 (`Meas.WF`,
`Reason.dimensionTooLarge`), a value of a typed answer has those of its type, and a rule multiplies
two of them at most. No theorem about a call (`Specification.Link.Answering`) speaks of it. The room
up to the `i64` of the Rust is what a partial result of a rule needs. -/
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

/-- The expressions whose rule needs the room of the list or table that it gives: a list of
expressions, an `append`, and `unique` and `index`, which go through the rows of a table. -/
def _root_.Lemma.Ir.Expr.GivesRows : Expr → Prop
  | .list _ _ | .append _ _ | .unique _ | .index _ => True
  | _ => False

/-- Each inherited argument interns an owner frame and a pending thunk. These
are shared by all siblings. The empty list also fits this upper bound. -/
def captureCells (P : Program) (i : Instance) (l : Nat) : ReqVal → Nat
  | .rows _ => 2 * (P.rowArguments i.definition l).length
  | _ => 0

/-- The cells that reading the supplied value of a `given` makes: its items are interned one by one,
so a place that reads a request value pays the size of the value; no other place does. -/
noncomputable def suppliedCost (c : Ctx) (π : Place) : Nat :=
  match π.expr with
  | .given l _ => ((c.req (π.frame.instance.path ++ [.label l])).map fun v =>
      v.cost + captureCells c.prog π.frame.instance l v).getD 0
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
outcomes that the places it reads may have in a world (`query`, `required`: a memo of witnesses, whose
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
def PendingOk (c : Ctx) (M : Memo) : Prop :=
  ∀ (Φ : Frame) (l : Nat) (o : Outcome), M ⟨Φ, .given l none⟩ = some o →
    Φ.instance.argument l = none → c.req (Φ.instance.path ++ [.label l]) = none →
    o = c.raise Φ .present

/-- Each row carries the same declared sequence of exact and interval
components. Empty tables satisfy this for any sequence of parts. -/
def RowsKeyParts (rows : List (Instance × List Value)) : Prop :=
  ∃ ps, ∀ r ∈ rows, List.Forall₂ KeyPartOk r.2 ps

/-- What a fold of the values `xs` of the type `T` with `op` has: `op` keeps `T`, every value of `T`
is of bounded dimension, and the values are of `T` (the partial results of a `sum` or a `product`
of a typed answer are of the type of its elements; for a `product` the exponents of the dimension
add, so that without the bound the Rust gives `Undefined` where `Ir.productOut` gives a value). -/
def Lists.FoldSide (op : Op) (T : Elem) (xs : List Value) : Prop :=
  opType op [(T, none), (T, none)] = some T ∧
    (∀ w : Value, Ir.Value.OfElem w T → w.DimBounded) ∧
    ∀ x ∈ xs, Ir.Value.OfElem x T

/-- The most parts of a key of a definition of a program. -/
def _root_.Lemma.Ir.Program.maxKey (P : Program) : Nat :=
  (P.definitions.map (·.key.length)).foldr max 0

/-- What the rule of the place `π` needs of the memo `M` and of the place, besides what `StepEnv`
says: the room of what it reads and gives, the sizes of an application and of a unit, the types of
the values that a primitive, a fold and a sort read, tables with distinct keys whose exact and
range parts share a declared shape, and the violation `present` of a pending `given`. For the
memo of an answer and a place of a reachable answer, these follow from the plan
(`Proofs/Steps/SideAnswer.lean`). -/
structure StepSide (c : Ctx) (M : Memo) (π : Place) : Prop where
  /-- The distinct places that the rule reads, and the elements of what it gives when it is a rule
  that goes through them (`Expr.GivesRows`). -/
  cost : ∀ rs o, Step c M π rs o →
    rs.dedup.length ≤ stepRoom ∧ (π.expr.GivesRows → o.listLen ≤ stepRoom)
  /-- The binders of the frame of an application. -/
  positions : ∀ f n args, π.expr = .apply f n args → π.frame.positions.length ≤ partRoom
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
  /-- The outcomes that `unique` and `index` read, of the elements and of their key places, each as
  often as it is read, have room. -/
  keyedRaw : ∀ le, (π.expr = .unique le ∨ π.expr = .index le) → ∀ v ts rs os,
    M ⟨π.frame, le⟩ = some (.val v) → v.asList? = some ts → Keys c M ts rs os →
    os.length ≤ heapRoom
  /-- The keys of the rows that `unique` and `index` make share a sequence of typed parts. -/
  keyedParts : ∀ le, (π.expr = .unique le ∨ π.expr = .index le) → ∀ (v : Value)
    (ts : List Thunk) (rs : List Place) (os : List Outcome) (xs : List Value),
    M ⟨π.frame, le⟩ = some (.val v) → v.asList? = some ts → Keys c M ts rs os →
    os.mapM Outcome.value? = some xs →
    ∀ rl, c.prog.parseRows xs.length xs = some rl → RowsKeyParts rl
  /-- The tables that a `lookup` reads have distinct rows. -/
  lookupDistinct : ∀ xt xks, π.expr = .lookup xt xks → ∀ π' ∈ (⟨π.frame, xt⟩ :: xks.map fun e =>
    (⟨π.frame, e⟩ : Place)), ∀ rows, M π' = some (.val (.keyed rows)) → Distinct rows
  /-- The keys of the table of a `lookup` share a sequence of typed parts. -/
  lookupParts : ∀ xt xks, π.expr = .lookup xt xks → ∀ rows,
    M ⟨π.frame, xt⟩ = some (.val (.keyed rows)) → RowsKeyParts rows
  /-- A `given` reads pending paths only through the violation `present`. -/
  pending : ∀ l fb, π.expr = .given l fb → PendingOk c M

/-- A run has indices for the exponents of the dimensions of a program (`storage::measures_room`,
which a run checks before it starts): the Rust computes them with exponents of any size, of up to 63
bits for each measure, so the measures are at most a 128th of the indices there are. -/
def MeasureRoom (P : Program) : Prop := P.measures.length ≤ measuresRoom

/-- A run has indices for the parts of an expression and for the binders around it
(`machine::rule_room`, which a run checks before a rule). -/
def ExprRoom (P : Program) : Prop :=
  (∀ e, P.HasExpr e → e.parts.length ≤ partRoom) ∧
    (∃ es : List Expr, (∀ e, P.HasExpr e → e ∈ es) ∧ es.length ≤ partRoom) ∧
    P.rowArgumentCount ≤ stepRoom

theorem ExprRoom.bindings {P : Program} (h : ExprRoom P) (d l : Nat) :
    (P.rowArguments d l).length ≤ stepRoom := by
  unfold Program.rowArguments
  cases hD : P.definitions[d]? with
  | none => simp
  | some D =>
    cases hm : D.member l with
    | none => simp [hm]
    | some m =>
      have hd := List.mem_of_getElem? hD
      have hmem : m ∈ D.members := List.mem_of_find?_eq_some hm
      simp [hm]
      exact Program.rowArgumentCount_le.mp h.2.2 D hd m hmem

/-- The room of an expression is a sixteenth of the indices. -/
theorem partRoom_eq : 16 * partRoom = Usize.max + 1 := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp [partRoom, wordLimit, Usize.max, Usize.numBits, UScalarTy.numBits, h]

/-- The input tables and limits used by a step, independently of the machine word width, and the
room for the dimensions and the expressions of the program. -/
def StepInput (c : Ctx) : Prop :=
  c.prog.Representable ∧ Annotations.Fits c.prog c.ann ∧ c.RequestRepresentable ∧
    MeasureRoom c.prog ∧ ExprRoom c.prog

/-- What a rule starts from: a context of the Lean and of the Rust, a plan and an accepted request,
the working precision of the Rust, and a memo of the Rust for the entries `es` (`MemoOk`). -/
def StepEnv (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) : Prop :=
  CtxRep ctx heap c ∧ WfCtx ctx heap ∧ StepInput c ∧ c.δ = δRust ∧ Setup c c.ann ∧
    MemoEntriesRep ctx.program.exprs.nodes.val heap memo es ∧ MemoOk c es ∧ HeapStepRoom heap ∧ CellsSmall heap

/-- `StepEnv` without the room of the heap: it is kept when the heap is extended by the cells that a
rule adds (the room is used once, where a rule starts). -/
def StepEnvCore (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) : Prop :=
  CtxRep ctx heap c ∧ WfCtx ctx heap ∧ StepInput c ∧ c.δ = δRust ∧ Setup c c.ann ∧
    MemoEntriesRep ctx.program.exprs.nodes.val heap memo es ∧ MemoOk c es

theorem StepEnv.core {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (h : StepEnv ctx heap c memo es) :
    StepEnvCore ctx heap c memo es :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- What a run of the rule of the place `π` gives, in the memo of the entries `es`: it is sound, and
complete. -/
abbrev StepConcl (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (es : List Entry) (π : Place) (run : Result (eval.outcome.Stepped × eval.heap.Heap)) : Prop :=
    (∀ s heap', run = .ok (s, heap') →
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
        ∃ rs o heap', run = .ok (.Done rs o, heap') ∧
          DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o') ∧
      ((¬ ∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
        ∃ q k heap' πq, run = .ok (.Need q k, heap') ∧
          PlaceRep ctx.program.exprs.nodes.val heap' q πq ∧
          ∃ pre post, rs' = pre ++ πq :: post ∧ Memo.ofEntries es πq = none ∧
            ∀ r ∈ pre, Memo.ofEntries es r ≠ none)

/-- What a rule is stepped on: `StepEnv`, a place of the Lean, whose numbers are within the limit of
exact arithmetic and whose expression is one of the program or the size of a unit, and what the rule
needs of the memo and of the place (`StepSide`). -/
def StepOn (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place) : Prop :=
  StepEnv ctx heap c memo es ∧
    PlaceRep ctx.program.exprs.nodes.val heap place π ∧
    -- a number written in a place that a plan reaches is within the limit of exact arithmetic
    (∀ q, π.expr = .number q → Fits q) ∧
    (c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u) ∧
    -- what the rule needs of the memo and of the place
    StepSide c (Memo.ofEntries es) π

/-- The refinement of the rule of a place whose expression is of the form `fam`. -/
def StepAt (fam : Expr → Prop) : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place),
    StepEnv ctx heap c memo es →
    PlaceRep ctx.program.exprs.nodes.val heap place π → fam π.expr →
    -- a number written in a place that a plan reaches is within the limit of exact arithmetic
    (∀ q, π.expr = .number q → Fits q) →
    (c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u) →
    -- what the rule needs of the memo and of the place
    StepSide c (Memo.ofEntries es) π →
    StepConcl ctx heap c es π (eval.steps.step ctx heap memo place 0#usize)

/-! ## The cursor -/

/-- The cursors that the rule of `place` may be stepped with in `heap` and `memo`: 0, and the
cursor that a `Need` of it gave in a heap and a memo of the plan `c` that these extend (the memo by
entries added after its own). -/
inductive CursorFrom (ctx : eval.context.Ctx) (c : Ctx) (place : eval.outcome.Place) :
    eval.heap.Heap → eval.outcome.Memo → Usize → Prop
  | start (heap : eval.heap.Heap) (memo : eval.outcome.Memo) :
      CursorFrom ctx c place heap memo 0#usize
  | need {heap0 heap1 heap : eval.heap.Heap} {memo0 memo : eval.outcome.Memo} {es0 : List Entry}
      {π : Place} {k0 k : Usize} {q : eval.outcome.Place} :
      CursorFrom ctx c place heap0 memo0 k0 → StepEnv ctx heap0 c memo0 es0 →
      PlaceRep ctx.program.exprs.nodes.val heap0 place π →
      eval.steps.step ctx heap0 memo0 place k0 = .ok (.Need q k, heap1) →
      HeapExtends heap1 heap → memo0.entries.val <+: memo.entries.val →
      CursorFrom ctx c place heap memo k

/-- A rule stepped with a cursor of `CursorFrom` gives what it gives with the cursor 0, the heap
included, for a place that `StepAt` is stated for. -/
def StepCursor : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place)
    (k : Usize),
    StepEnv ctx heap c memo es →
    PlaceRep ctx.program.exprs.nodes.val heap place π →
    (∀ q, π.expr = .number q → Fits q) →
    (c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u) →
    StepSide c (Memo.ofEntries es) π →
    CursorFrom ctx c place heap memo k →
    eval.steps.step ctx heap memo place k = eval.steps.step ctx heap memo place 0#usize

/-! ## What is known of the paths of a supplied value -/

/-- How the Rust classifies a path that an amount names, for the Lean `PathMade` and `PathPending`
of the key `k` (`Pending` holds the path before the first row that the request does not make, and
the label of its list). -/
def ClassRep (c : Ctx) (heap : eval.heap.Heap) : eval.given.PathClass → Key → Prop
  | .Made, k => c.PathMade k
  | .Pending b lb, k => ∃ (q' : Key) (l j : Nat) (rest : Key), PathRep heap b.val q' ∧
      NatRep lb l ∧ k = q' ++ [.label l, .position j] ++ rest ∧ c.PathMade q' ∧
      c.req (q' ++ [.label l]) = none ∧ c.PathPending k
  | .Wrong, k => ¬ (c.PathMade k ∨ c.PathPending k)

/-- The paths that a value names when it is an amount: that of each unit, in order. -/
def amountPaths : ReqVal → List Key
  | .amount _ fs => fs.map (·.1)
  | _ => []

/-- The paths that an item of a list names: those of an amount, or of the ends of a range. -/
def itemPaths : ReqVal → List Key
  | .range a b => amountPaths a ++ amountPaths b
  | v => amountPaths v

/-- The paths that reading a supplied value reads, in order: each as often as a unit names it. -/
def _root_.Lemma.Ir.ReqVal.pathsRead : ReqVal → List Key
  | .list items => items.flatMap itemPaths
  | v => itemPaths v

/-- The paths that a supplied value names, which the rule of its `given` may read
(`Request::amounts`): those of the value when it is an amount, of the ends of a range, and of the
items of a list and of the ends of an item (`pathsRead`). -/
def _root_.Lemma.Ir.ReqVal.NamesPath (rv : ReqVal) (k : Key) : Prop := k ∈ rv.pathsRead

/-- What the caller of the rule of a `given` knows of a path (`KnownPath`), for the key `k` and the
memo `M`: its class, the definition of the instance site at it (as `Ctx::site` gives it), and, when the paths are followed (`followed`), the instance that finding the
instance at the path gives and the places read to find it: the instance at the path when the request
makes every row on it, and the instance at the path before the first list on it that may yet be
given. -/
def KnownPathRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (c : Ctx) (M : Memo)
    (followed : Prop) (kp : eval.given.KnownPath) (k : Key) : Prop :=
  PathRep heap kp.path.val k ∧ ClassRep c heap kp.class k ∧
    (match kp.site with
      | none => c.evidence.site k = none
      | some d => c.evidence.site k = some d.val) ∧
    (followed →
      match kp.class with
      | .Made => ∃ j i rs, kp.instance = some j ∧ InstanceAt c M k i rs ∧
          InstanceRep nodes heap j.val i ∧ List.Forall₂ (PlaceRep nodes heap) kp.reads.val rs
      | .Pending b _ => ∃ j q' i rs, kp.instance = some j ∧ PathRep heap b.val q' ∧
          InstanceAt c M q' i rs ∧ InstanceRep nodes heap j.val i ∧
          List.Forall₂ (PlaceRep nodes heap) kp.reads.val rs
      | .Wrong => True)

/-- What the caller of the rule of a `given` knows of the paths that a supplied value names
(`KnownPaths`): every path that the value names is known (`KnownPathRep`), and the instances on
them are found when the value has the shape of the member (`followed`). -/
def KnownRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (c : Ctx) (M : Memo)
    (followed : Prop) (known : eval.given.KnownPaths) (rv : ReqVal) : Prop :=
  ∀ k, rv.NamesPath k → ∃ (q i : Usize) (kp : eval.given.KnownPath), PathRep heap q.val k ∧
    eval.paths.PathIndex.get known.index q 0#usize = .ok (some i) ∧
    known.paths.val[i.val]? = some kp ∧ KnownPathRep nodes heap c M followed kp k

/-- The places that reading a unit of the path `k` holds at most: those read on the path, as the
caller knows them, and one more. -/
def KnownReads (heap : eval.heap.Heap) (known : eval.given.KnownPaths) (k : Key) (n : Nat) : Prop :=
  ∃ (q : Usize) (kp : eval.given.KnownPath), PathRep heap q.val k ∧
    eval.given.KnownPaths.of known q = .ok kp ∧ n = kp.reads.val.length + 1

/-- One step can hold the places read on the paths that a supplied value names
(`paths::reads_room`, which `NamedPaths::step` checks): an amount reads
the places on a path once for each unit that names it, and one more for a list on it that may yet
be given. All of them are within a 16th of the indices. -/
def KnownReadsRoom (heap : eval.heap.Heap) (known : eval.given.KnownPaths) (rv : ReqVal) : Prop :=
  ∃ ns : List Nat, List.Forall₂ (KnownReads heap known) rv.pathsRead ns ∧
    ns.sum ≤ pathsRoom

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

def Fam.isVeto : Expr → Prop
  | .isVeto _ => True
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
/-- The units that a value names when it is an amount. -/
def amountUnits : ReqVal → Nat
  | .amount _ fs => fs.length
  | _ => 0

/-- The units that an item of a list names: those of an amount, or of the ends of a range. -/
def itemUnits : ReqVal → Nat
  | .range a b => amountUnits a + amountUnits b
  | v => amountUnits v

/-- One step can read a supplied value (`Request::step_room`, which the machine checks before it
runs): its rows, the units of each amount, and the items of each list and the units that they name
are within a 64th of the indices. -/
def ReqStepRoom (rv : ReqVal) : Prop :=
  ∀ y, ReqVal.Sub y rv →
    match y with
    | .rows n => n ≤ stepRoom
    | .amount _ fs => fs.length ≤ stepRoom
    | .list items => items.length ≤ stepRoom ∧ (items.map itemUnits).sum ≤ stepRoom
    | _ => True

/-- The cells that reading a value that is no range and no list adds at most: three for each unit of
an amount (`reads_leaf`; a value that has not the shape of the member adds three). -/
def leafCells : ReqVal → Nat
  | .amount _ fs => 16 + 4 * fs.length
  | .ratio _ _ => 12
  | _ => 4

/-- The cells that reading a value of an element type adds at most (`reads_elem`): a range reads
both ends. -/
def elemCells : ReqVal → Nat
  | .range a b => 2 + leafCells a + leafCells b
  | v => leafCells v

/-- The cells that reading the supplied value of a member adds at most (`reads_top`): a list reads
each item, and adds two cells for each. -/
def topCells : ReqVal → Nat
  | .list items => 16 + 2 * items.length + (items.map elemCells).sum
  | .rows n => 16 + 8 * n
  | v => elemCells v

def readCells (P : Program) (i : Instance) (l : Nat) (v : ReqVal) : Nat :=
  topCells v + captureCells P i l v

/-- A function that reads a supplied value has room in the heap for the `cells` that it adds, and
64 more. -/
def ReadRoom (heap : eval.heap.Heap) (cells : Nat) : Prop :=
  heap.cells.val.length + cells + 64 ≤ Usize.max

theorem leafCells_le (v : ReqVal) : leafCells v ≤ 16 + 4 * amountUnits v := by
  cases v <;> simp [leafCells, amountUnits]

theorem elemCells_le (v : ReqVal) : elemCells v ≤ 34 + 4 * itemUnits v := by
  cases v with
  | range a b =>
    have := leafCells_le a
    have := leafCells_le b
    simp only [elemCells, itemUnits]
    omega
  | _ => simp [elemCells, leafCells, itemUnits, amountUnits]

theorem elemCells_sum_le (items : List ReqVal) :
    (items.map elemCells).sum ≤ 34 * items.length + 4 * (items.map itemUnits).sum := by
  induction items with
  | nil => simp
  | cons x xs ih =>
    have := elemCells_le x
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- A value that one step can read adds at most 40 64ths of the indices and 34 cells. -/
theorem ReqStepRoom.topCells_le {rv : ReqVal} (h : ReqStepRoom rv) :
    topCells rv ≤ 40 * stepRoom + 34 := by
  have self := h rv .refl
  cases rv with
  | list items =>
    have := elemCells_sum_le items
    simp only [topCells]
    simp only at self
    omega
  | rows n =>
    simp only [topCells]
    simp only at self
    omega
  | amount n fs =>
    simp only [topCells, elemCells, leafCells]
    simp only at self
    omega
  | range a b =>
    have ha : amountUnits a ≤ stepRoom := by
      have := h a (.single (by simp [ReqVal.parts]))
      cases a <;> simp_all [amountUnits]
    have hb : amountUnits b ≤ stepRoom := by
      have := h b (.single (by simp [ReqVal.parts]))
      cases b <;> simp_all [amountUnits]
    have := leafCells_le a
    have := leafCells_le b
    simp only [topCells, elemCells]
    omega
  | _ => simp [topCells, elemCells, leafCells]

/-- A rule that starts with room (`HeapStepRoom`) has room to read a supplied value that one step
can read, after the cell of its key. -/
theorem ReadRoom.of_step {heap heap' : eval.heap.Heap} {rv : ReqVal} (h : HeapStepRoom heap)
    (hs : ReqStepRoom rv) (grow : heap'.cells.val.length ≤ heap.cells.val.length + 1) :
    ReadRoom heap' (topCells rv) := by
  have := hs.topCells_le
  unfold HeapStepRoom at h
  unfold ReadRoom
  have : 4294967295 ≤ Usize.max := by scalar_tac
  omega

theorem ReadRoom.of_member {heap heap' : eval.heap.Heap} {rv : ReqVal}
    {P : Program} {i : Instance} {l : Nat} (h : HeapStepRoom heap)
    (hs : ReqStepRoom rv) (grow : heap'.cells.val.length ≤ heap.cells.val.length + 1)
    (fit : ExprRoom P) : ReadRoom heap' (readCells P i l rv) := by
  have cap : captureCells P i l rv ≤ 2 * stepRoom := by
    have := fit.bindings i.definition l
    cases rv <;> simp only [captureCells] <;> omega
  have := hs.topCells_le
  unfold HeapStepRoom at h
  unfold ReadRoom readCells
  have : 4294967295 ≤ Usize.max := by scalar_tac
  omega

/-- The rule of a `given`, with what its caller knows of the paths that the supplied value names
(`KnownRep`; nothing when no value is supplied) and the room for the places read on them
(`KnownReadsRoom`), for a supplied value that one step can read (`ReqStepRoom`, which the machine
checks of every value of the request before it runs): `eval.steps.step` knows no path, and is the
rule for a `given` whose supplied value names none. -/
def StepRefines.given : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place)
    (known : eval.given.KnownPaths) (l : Nat) (fb : Option Expr) (lu : Usize)
    (fbu : Option Usize),
    StepOn ctx heap c memo es place π → π.expr = .given l fb →
    ctx.program.exprs.nodes.val[place.expr.val]? = some (.Given lu fbu) →
    (∀ rv, π.frame.instance.argument l = none →
      c.req (π.frame.instance.path ++ [.label l]) = some rv → ReqStepRoom rv ∧
      ∀ D m, c.prog.definitions[π.frame.instance.definition]? = some D → D.member l = some m →
        KnownRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es)
          (Shape c π.frame.instance.definition l m.ty rv) known rv ∧
        KnownReadsRoom heap known rv) →
    StepConcl ctx heap c es π (eval.given.step_given ctx heap memo place (lu, fbu) 0#usize known)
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
def StepRefines.isVeto : Prop := StepAt Fam.isVeto

/-- The rule of every place. -/
def StepRefines : Prop :=
  StepRefines.leaf ∧ StepRefines.nameBinder ∧ StepRefines.project ∧ StepRefines.apply ∧
  StepRefines.given ∧ StepRefines.unitSize ∧ StepRefines.prim ∧ StepRefines.strictOps ∧
  StepRefines.junction ∧ StepRefines.choose ∧ StepRefines.violate ∧ StepRefines.listAppend ∧
  StepRefines.map ∧ StepRefines.filter ∧ StepRefines.sort ∧ StepRefines.find ∧
  StepRefines.anyAll ∧ StepRefines.sumProduct ∧ StepRefines.top ∧ StepRefines.firstLast ∧
  StepRefines.keyed ∧ StepRefines.lookup ∧ StepRefines.isVeto

/-- The families of the rule cover every expression, so that `StepRefines` is the rule of every
place (`Expr.sizeOf` is in `unitSize`). -/
def FamiliesCover : Prop :=
  ∀ e : Expr, Fam.leaf e ∨ Fam.nameBinder e ∨ Fam.project e ∨ Fam.apply e ∨ Fam.given e ∨
    Fam.unitSize e ∨ Fam.prim e ∨ Fam.strictOps e ∨ Fam.junction e ∨ Fam.choose e ∨
    Fam.violate e ∨ Fam.listAppend e ∨ Fam.map e ∨ Fam.filter e ∨ Fam.sort e ∨ Fam.find e ∨
    Fam.anyAll e ∨ Fam.sumProduct e ∨ Fam.top e ∨ Fam.firstLast e ∨ Fam.keyed e ∨ Fam.lookup e ∨ Fam.isVeto e

theorem familiesCover : FamiliesCover := by
  intro e
  cases e <;> simp [Fam.leaf, Fam.nameBinder, Fam.project, Fam.apply, Fam.given, Fam.unitSize,
    Fam.prim, Fam.strictOps, Fam.junction, Fam.choose, Fam.violate, Fam.listAppend, Fam.map,
    Fam.filter, Fam.sort, Fam.find, Fam.anyAll, Fam.sumProduct, Fam.top, Fam.firstLast,
    Fam.keyed, Fam.lookup, Fam.isVeto]

/-! ## The helpers of the rule that read the memo -/

/-- `force` of a thunk gives what `Forces` says: the places read and the outcome, or the place
that is needed. -/
def Helper.force : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (t : Usize) (T : Thunk),
    StepEnvCore ctx heap c memo es →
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
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (ps : Slice eval.outcome.Place) (ps' : List Place),
    StepEnvCore ctx heap c memo es →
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

/-- `path_read` of a known path that is read (`PathRead`): what it gives is a `PathRead` of the
memo (and no other); and for every extension `M'` of the memo and every `PathRead` of `M'`, it gives
the places and the outcome of it when the memo has every place that it reads, and otherwise the
first place that it reads that the memo has not. It asks room for two cells and for one more place
only, since `reads_amount` calls it once for each factor, in a heap that the factors before have
grown. -/
def Helper.pathRead : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (kp : eval.given.KnownPath) (k : Key),
    StepEnvCore ctx heap c memo es → PendingOk c (Memo.ofEntries es) →
    KnownPathRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) True kp k →
    (c.PathMade k ∨ c.PathPending k) →
    heap.cells.val.length + 2 ≤ Usize.max → kp.reads.val.length < Usize.max →
    (∀ r heap', eval.given.path_read ctx heap memo kp = .ok (r, heap') →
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
        ∃ rs o heap', eval.given.path_read ctx heap memo kp = .ok (.Ok (rs, o), heap') ∧
          DoneRep ctx.program.exprs.nodes.val heap' rs o rs' o') ∧
      ((¬ ∀ r ∈ rs', Memo.ofEntries es r ≠ none) →
        ∃ p heap' πp, eval.given.path_read ctx heap memo kp = .ok (.Err p, heap') ∧
          PlaceRep ctx.program.exprs.nodes.val heap' p πp ∧
          ∃ pre post, rs' = pre ++ πp :: post ∧ Memo.ofEntries es πp = none ∧
            ∀ r ∈ pre, Memo.ofEntries es r ≠ none)

/-- `reads_amount`: an amount that has the shape of the member: what each path gives
(`PathsReadW`), then the sizes, as a strict operator (`ReadsSup.amount`). -/
def Helper.readsAmount : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (known : eval.given.KnownPaths)
    (s : eval.given.Sup) (n : math.rationals.Rational)
    (fs : Slice eval.request.ReqFactor) (Φ : Frame) (I : Instance) (l : Nat) (Tm : Ty) (M' : Meas)
    (nq : ℚ) (fl : List (Key × Nat × Nat × Int)),
    StepEnvCore ctx heap c memo es → PendingOk c (Memo.ofEntries es) →
    SupRep ctx.program.exprs.nodes.val heap s Φ I l Tm →
    Rational.Valid n → Rational.toQ n = nq →
    List.Forall₂ (ReqFactorRep heap) fs.val fl →
    Shape c I.definition l (.elem (.measure M')) (.amount nq fl) →
    KnownRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) True known (.amount nq fl) →
    KnownReadsRoom heap known (.amount nq fl) →
    ReadRoom heap (16 + 4 * fl.length) → fl.length ≤ stepRoom → CellsSmall heap →
    ReadsSupAt ctx heap c es Φ I l Tm (.elem (.measure M')) (.amount nq fl)
      (eval.given.reads_amount ctx heap memo known s n fs)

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

/-- The ordered sources of the operands, deduplicated at first occurrence. -/
def Pure.dedup : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (os : Slice eval.outcome.Outcome)
    (os' : List Outcome), PureEnv ctx heap c →
    List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) os.val os' →
    ∃ out, eval.outcomes.all_sources heap os = .ok out ∧
      List.Forall₂ (SourceRep ctx.program.exprs.nodes.val heap) (ids out)
        (Sources.dedup (os'.flatMap Outcome.sources)) ∧ out.val.Nodup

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
    ∃ out, eval.lists.keep heap ts vs (alloc.vec.Vec.new Usize) = .ok out ∧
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
    vs.val.length ≤ stepRoom →
    FrameRep ctx.program.exprs.nodes.val heap frame.val Φ → ElemRep ty T →
    ValuesRep ctx.program.exprs.nodes.val heap vs xs → Lists.FoldSide .add T xs →
    GivesOutcome ctx heap (eval.lists.sum_out ctx heap frame ty vs) (Ir.sumOut c Φ T xs)

def Pure.productOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (vs : Slice Usize) (xs : List Value), PureEnv ctx heap c → vs.val.length ≤ stepRoom →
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
    ∃ r, eval.keyed.try_parse_rows
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.heap.Row)
      ctx heap vs () = .ok (.Ok r, ()) ∧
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

/-- `unitOut`: the product of the sizes of units to their exponents, as an amount. -/
def Pure.unitOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (exps : Slice I64) (dim : Slice (Usize × I64)) (vs : Slice Usize) (xs : List Value)
    (es : List Int) (d : Dimension), PureEnv ctx heap c →
    FrameRep ctx.program.exprs.nodes.val heap frame.val Φ →
    exps.val.map (·.val) = es → DimListRep dim.val d →
    ValuesRep ctx.program.exprs.nodes.val heap vs xs →
    ∀ names : List (Nat × Nat), names.length = es.length →
      GivesOutcome ctx heap (eval.units.unit_out ctx heap frame exps dim vs)
        (Ir.unitOut c Φ names es d xs)

/-- `sizeOut`: the size of a unit from the outcome of its row. -/
def Pure.sizeOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame m u : Usize) (Φ : Frame)
    (ml ul : Nat) (o : eval.outcome.Outcome) (o' : Outcome), PureEnv ctx heap c →
    FrameRep ctx.program.exprs.nodes.val heap frame.val Φ → NatRep m ml → NatRep u ul →
    OutcomeRep ctx.program.exprs.nodes.val heap o o' →
    ∃ r heap', eval.units.size_out plan.occurrences.Direct.Insts.Lemma_irEvalUnitsSizeBuffer
      ctx heap frame m u o () = .ok (.Ok r, heap', ()) ∧ HeapExtends heap heap' ∧
      WfHeap ctx.program.exprs.nodes.val heap' ∧
      OptOutcomeRep ctx.program.exprs.nodes.val heap' r (Ir.sizeOut c Φ ml ul o')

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
functions are not needed here): `eval`, `sweep`, `total` and `explain` end, and give the answers of
their laws for the root places, the swept places and every place of the request, or stop for the
work of the answer. -/
def MachineOfStep (W : Works) : Prop :=
  StepRefines → StepCursor → NewRefines → (∀ c, Determinism c) →
    EvalRefines W ∧ SweepRefines W ∧ TotalRefines W ∧ ExplainRefines W

end Lemma.Link
