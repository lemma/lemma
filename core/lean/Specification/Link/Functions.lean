module
public import Specification.Link.Heap
public import Specification.Ir.Answering

/-! The functions of the Rust as the functions of the specification (theorem 0).

Each function of the Rust is stated to refine the law of the Lean function: for Rust data that
stand for the Lean data and are well formed, the Rust function returns `ok` (it ends and does not
panic), and what it returns stands for what the law says. The Rust is proven to meet these
propositions in `Proofs`; `rustFunctions` (`Query.lean`, after `query` and `must`) is the
`Functions` that they give, and `answering_of_refines` is that `Answering` follows from them.

The Rust data of a plan are a program, annotations and limits (`PlanData`); of a context, a
program, annotations, a request and the heap that holds the keys of the request (`CtxData`).
`Prepared::new` adds the `sizeOf` expressions of the units of the tables to the table of the program
and makes the tables of the lookups, and `Ctx::new` makes a context of it and a request
(`NewRefines`); the functions after it take the context it returns. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- What a function of the Rust returns, when it ends without a panic. -/
def okOpt {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok x => some x
  | _ => none

/-! ## The data of the Rust -/

/-- What `plan` is given. -/
structure PlanData where
  program : ir.program.Program
  annotations : ir.annotations.Annotations
  limits : plan.reports.Limits

/-- What a context is made of: the heap holds the keys of the request. -/
structure CtxData where
  program : ir.program.Program
  annotations : ir.annotations.Annotations
  request : eval.request.Request
  heap : eval.heap.Heap

/-- The data of a plan stand for a program, its annotations and its limits, and are well formed. -/
def PlanRep (d : PlanData) (P : Program) (A : Annotations) (L : Limits) : Prop :=
  ProgramRep d.program P ∧ WfProgram d.program ∧ AnnRep d.annotations P A ∧
    WfAnnotations d.annotations ∧ AnnAtSpots d.annotations P ∧ LimitsRep d.limits L

/-- The data of a context stand for a context, but for its working precision, and are well formed:
the program, the annotations, which hold entries at the spots of the program only (as for `plan`),
and the request with the heap that holds its keys. -/
def CtxDataRep (d : CtxData) (c : Ctx) : Prop :=
  ProgramRep d.program c.prog ∧ WfProgram d.program ∧ AnnRep d.annotations c.prog c.ann ∧
    WfAnnotations d.annotations ∧ AnnAtSpots d.annotations c.prog ∧ RequestRep d.heap d.request c.req ∧
    WfRequest d.heap d.request ∧ WfHeap d.program.exprs.nodes.val d.heap ∧
    d.program.exprs.nodes.val.length < nameLimit

/-- For every program, annotations and limits that `plan` takes there are Rust data that stand for
them: the table of expressions and the table of annotations are built by `intern`. -/
def EncodePlan : Prop :=
  ∀ P A L, P.Representable → Annotations.Representable P A → L.Representable →
    ∃ d : PlanData, PlanRep d P A L ∧ d.program.exprs.nodes.val.length < nameLimit

/-- For every limits that the functions take there are Rust limits that stand for them. -/
def EncodeLimits : Prop := ∀ L : Limits, L.Representable → ∃ rl, LimitsRep rl L

/-- The static data: programs, annotations and limits. -/
def EncodeStatic : Prop := EncodePlan ∧ EncodeLimits

/-- No list or table of the heap has more than 2^30 entries (the lists of a typed answer are within
the lengths of the plan, at most `longest`): positions stay below `nameLimit` and no loop over them
overflows. A frame has no more binders than the heap has cells, since its binders are a chain of
earlier cells. -/
def CellsSmall (heap : eval.heap.Heap) : Prop :=
  ∀ c ∈ heap.cells.val, match c with
    | .List s => s.len.val ≤ 2 ^ 30
    | .Keyed s _ => s.len.val ≤ 2 ^ 30
    | _ => True

/-- The heap that holds the keys of a request is small: at most 2^40 cells (the cost of a
representable request), and no list or table of it is large (`CellsSmall`). The machine adds
at most 2^63 + 2^61 cells to it, so `HeapRoom` holds throughout; within `longest` the heap that it
returns fits in bytes (`HeapBytes`). -/
def InitialHeap (heap : eval.heap.Heap) : Prop :=
  heap.cells.val.length ≤ 2 ^ 40 ∧ CellsSmall heap

/-! ## The room in bytes

A `Vec` of the Rust panics when its buffer would pass `isize::MAX` bytes (the capacity overflow of
`RawVec`), while the Aeneas model of `Vec::push` fails only at `Usize.max` items. A `Vec` grows by
doubling, to at least 4 items, so one that holds `n` items has asked for at most `2 * n + 4` of
them. The sizes in bytes are those of the Rust on a 64-bit target, pinned by the test
`eval::heap::tests::sizes_of_the_items_of_the_heap_are_those_of_the_lean`. -/

/-- `isize::MAX` of a 64-bit target. -/
def isizeMax : Nat := 2 ^ 63 - 1

/-- `size_of::<eval::heap::Cell>()`. -/
def cellBytes : Nat := 96

/-- `size_of::<Vec<T>>()`: a chunk of an array of the heap (`ids`, `words`, `dims`, `rows`, `args`,
`enclosings`). -/
def chunkBytes : Nat := 24

/-- `size_of::<ir::syntax::Ty>()`: an item of `types`. -/
def tyBytes : Nat := 48

/-- `size_of::<eval::keyed::KeyedIndex>()`: an item of `lookups`. -/
def keyedIndexBytes : Nat := 168

/-- `size_of::<eval::table::KeyEntry>()`: an entry of `lookup_of`. -/
def keyEntryBytes : Nat := 32

/-- `size_of::<eval::outcome::Entry>()`: an entry of a memo. -/
def entryBytes : Nat := 32

/-- A `Vec` of `n` items of `b` bytes each fits: what it has asked for is at most `isize::MAX`
bytes. -/
def VecFits (n b : Nat) : Prop := (2 * n + 4) * b ≤ isizeMax

/-- Every `Vec` of the heap whose length the heap's invariants bound fits in bytes: the cells, the
chunk lists of the arrays (`ChunksFew`), the types, and the tables of the lookups
(`LookupsAgree`). -/
def HeapBytes (heap : eval.heap.Heap) : Prop :=
  VecFits heap.cells.val.length cellBytes ∧ VecFits heap.ids.val.length chunkBytes ∧
    VecFits heap.words.val.length chunkBytes ∧ VecFits heap.dims.val.length chunkBytes ∧
    VecFits heap.rows.val.length chunkBytes ∧ VecFits heap.args.val.length chunkBytes ∧
    VecFits heap.enclosings.val.length chunkBytes ∧ VecFits heap.types.val.length tyBytes ∧
    VecFits heap.lookups.val.length keyedIndexBytes ∧
    VecFits heap.lookup_of.entries.val.length keyEntryBytes

/-- For every request there are Rust data that stand for the context: the heap holds the keys of the
request, which are interned in it, and is small. -/
def EncodeRequest : Prop :=
  ∀ c : Ctx, c.Representable → ∃ d : CtxData, CtxDataRep d c ∧ InitialHeap d.heap

/-- The Rust data exist for the representable data. -/
def EncodeExists : Prop := EncodePlan ∧ EncodeRequest ∧ EncodeLimits

theorem encodeExists_of (hs : EncodeStatic) (hr : EncodeRequest) : EncodeExists :=
  ⟨hs.1, hr, hs.2⟩

/-! ## The refinements -/

/-- `Prepared::new` returns what the contexts of the program share, and `Ctx::new` returns a context
of it and the request that stands for the context of the data and is well formed. -/
def NewRefines : Prop :=
  ∀ (d : CtxData) (c : Ctx), CtxDataRep d c → c.Representable →
    ∃ p ctx, eval.context.Prepared.new d.program d.annotations = .ok p ∧
      eval.context.Ctx.new p d.request = .ok ctx ∧ CtxRep ctx d.heap c ∧ WfCtx ctx d.heap

/-- `plan` returns the plan when the program is planned, and otherwise the reports of the Lean, each
once and none when the program is planned (`Reports`). -/
def PlanRefines : Prop :=
  ∀ (d : PlanData) (P : Program) (A : Annotations) (L : Limits), PlanRep d P A L →
    P.Representable → Annotations.Representable P A → L.Representable →
    ∃ r, plan.plan d.program d.annotations d.limits = .ok r ∧
      match r with
      | .Ok () => Planned P A L ∧ Reports P A L = ∅
      | .Err rs => ¬ Planned P A L ∧ (∃ xs, List.Forall₂ ReportRep rs.val xs) ∧
        ∀ xs, List.Forall₂ ReportRep rs.val xs →
          xs.Nodup ∧ xs ≠ [] ∧ ∀ x, x ∈ xs ↔ x ∈ Reports P A L

/-- `intake` accepts exactly the requests that the Lean accepts, for a program that is planned (the
evidence of the sites is that of the plan: without it the Lean `Evidence.ofPlan` reads the
annotations of a program they do not fit). -/
def IntakeRefines : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (rl : plan.reports.Limits)
    (L : Limits), CtxRep ctx heap c → WfCtx ctx heap → c.Representable → LimitsRep rl L →
    L.Representable → Planned c.prog c.ann L →
    ∃ b heap', eval.intake ctx heap rl.rows = .ok (b, heap') ∧ (b = true ↔ c.Intake L.rows)

/-- `eval` returns the memo of an answer for the root places (`EvalLaw`), in a heap that is well
formed, for a plan of the program and an accepted request, and the precision of the Rust. -/
def EvalRefines : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap heap → c.Representable → c.δ = δRust →
    Setup c c.ann L →
    ∃ memo heap', eval.eval ctx heap = .ok (memo, heap') ∧
      WfHeap ctx.program.exprs.nodes.val heap' ∧
      (∃ es, MemoRep c ctx.program.exprs.nodes.val heap' memo es) ∧
      ∀ es, MemoRep c ctx.program.exprs.nodes.val heap' memo es →
        EvalLaw c (c.prog.bound c.ann L.rows) es

/-- `sweep` returns the memo of an answer for the swept places (`SweepLaw`). -/
def SweepRefines : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap heap → c.Representable → c.δ = δRust →
    Setup c c.ann L →
    ∃ memo heap', eval.sweep ctx heap = .ok (memo, heap') ∧
      WfHeap ctx.program.exprs.nodes.val heap' ∧
      (∃ es, MemoRep c ctx.program.exprs.nodes.val heap' memo es) ∧
      ∀ es, MemoRep c ctx.program.exprs.nodes.val heap' memo es →
        SweepLaw c (c.prog.bound c.ann L.rows) es

/-- `total` returns the memo of an answer for every place of the request (`TotalLaw`). -/
def TotalRefines : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap heap → c.Representable → c.δ = δRust →
    Setup c c.ann L →
    ∃ memo heap', eval.total ctx heap = .ok (memo, heap') ∧
      WfHeap ctx.program.exprs.nodes.val heap' ∧
      (∃ es, MemoRep c ctx.program.exprs.nodes.val heap' memo es) ∧
      ∀ es, MemoRep c ctx.program.exprs.nodes.val heap' memo es →
        TotalLaw c (c.prog.bound c.ann L.rows) es

/-- `eval` returns a heap whose vectors fit in bytes, and a memo whose entries do. -/
def EvalBytes : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap heap → c.Representable → c.δ = δRust →
    Setup c c.ann L →
    ∃ memo heap', eval.eval ctx heap = .ok (memo, heap') ∧ HeapBytes heap' ∧
      VecFits memo.entries.val.length entryBytes

/-- `sweep` returns a heap whose vectors fit in bytes, and a memo whose entries do. -/
def SweepBytes : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap heap → c.Representable → c.δ = δRust →
    Setup c c.ann L →
    ∃ memo heap', eval.sweep ctx heap = .ok (memo, heap') ∧ HeapBytes heap' ∧
      VecFits memo.entries.val.length entryBytes

/-- `total` returns a heap whose vectors fit in bytes, and a memo whose entries do. -/
def TotalBytes : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap heap → c.Representable → c.δ = δRust →
    Setup c c.ann L →
    ∃ memo heap', eval.total ctx heap = .ok (memo, heap') ∧ HeapBytes heap' ∧
      VecFits memo.entries.val.length entryBytes

/-- `explain`, run on a place of the answer of `total` (on the memo and in the heap that `total`
returns), returns the entries of the explanation of that place, each with its reads
(`ExplainLaw`). -/
def ExplainRefines : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap heap1 : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap heap → c.Representable → c.δ = δRust →
    Setup c c.ann L →
    eval.total ctx heap = .ok (memo, heap1) →
    WfHeap ctx.program.exprs.nodes.val heap1 →
    MemoRep c ctx.program.exprs.nodes.val heap1 memo es →
    PlaceRep ctx.program.exprs.nodes.val heap1 place π →
    HasEntry es π →
    ∃ xs heap2, eval.explain ctx heap1 memo place = .ok (xs, heap2) ∧
      WfHeap ctx.program.exprs.nodes.val heap2 ∧
      (∃ es', List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val heap2) xs.val es') ∧
      ∀ es', List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val heap2) xs.val es' →
        ExplainLaw c π es'

/-! ## The functions of the Rust -/

/-- The data of a plan that stand for the program, if there are some. -/
noncomputable def encodePlan (P : Program) (A : Annotations) (L : Limits) : Option PlanData :=
  open Classical in
  if h : ∃ d, PlanRep d P A L then some h.choose else none

/-- The limits that stand for the Lean limits, if there are some. -/
noncomputable def encodeLimits (L : Limits) : Option plan.reports.Limits :=
  open Classical in
  if h : ∃ rl, LimitsRep rl L then some h.choose else none

/-- The data of a context, if there are some. -/
noncomputable def encodeCtx (c : Ctx) : Option CtxData :=
  open Classical in
  if h : ∃ d, CtxDataRep d c ∧ InitialHeap d.heap then some h.choose else none

/-- The reports that stand for the reports of the Rust, if there are some. -/
noncomputable def decodeReports (rs : alloc.vec.Vec plan.reports.Report) : List Report :=
  open Classical in
  if h : ∃ xs, List.Forall₂ ReportRep rs.val xs then h.choose else []

/-- The entries that a memo of the Rust stands for, if there are some. -/
noncomputable def decodeMemo (c : Ctx) (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (m : eval.outcome.Memo) : List Entry :=
  open Classical in
  if h : ∃ es, MemoRep c nodes heap m es then h.choose else []

/-- The entries that an explanation of the Rust stands for, if there are some. -/
noncomputable def decodeExplained (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (xs : alloc.vec.Vec eval.outcome.Explained) : List Entry :=
  open Classical in
  if h : ∃ es, List.Forall₂ (ExplainedRep nodes heap) xs.val es then h.choose else []

/-- The context that `Ctx::new` makes of the request of the data, with what `Prepared::new` makes of
its program and annotations. -/
def runCtx (d : CtxData) : Option eval.context.Ctx :=
  match okOpt (eval.context.Prepared.new d.program d.annotations) with
  | some p => okOpt (eval.context.Ctx.new p d.request)
  | none => none

/-- `plan` of the Rust, on the data that stand for the program. Data that are not representable, a
panic and a report that stands for nothing give no reports. -/
noncomputable def rustPlan (P : Program) (A : Annotations) (L : Limits) : Except (List Report) Unit :=
  match encodePlan P A L with
  | none => .error []
  | some d =>
    match okOpt (plan.plan d.program d.annotations d.limits) with
    | some (.Ok ()) => .ok ()
    | some (.Err rs) => .error (decodeReports rs)
    | none => .error []

/-- `intake` of the Rust. -/
noncomputable def rustIntake (c : Ctx) (L : Limits) : Bool :=
  match encodeCtx c, encodeLimits L with
  | some d, some rl =>
    match runCtx d with
    | some ctx =>
      match okOpt (eval.intake ctx d.heap rl.rows) with
      | some (b, _) => b
      | none => false
    | none => false
  | _, _ => false

/-- The answer of a function of the Rust that makes a memo and a heap from a context. -/
noncomputable def rustAnswer (run : eval.context.Ctx → eval.heap.Heap →
    Result (eval.outcome.Memo × eval.heap.Heap)) (c : Ctx) : List Entry :=
  match encodeCtx c with
  | none => []
  | some d =>
    match runCtx d with
    | none => []
    | some ctx =>
      match okOpt (run ctx d.heap) with
      | none => []
      | some (m, h) => decodeMemo c ctx.program.exprs.nodes.val h m

/-- `explain` of the Rust: on the place of the answer of `total` that stands for the place, in the
heap that `total` returns. -/
noncomputable def rustExplain (c : Ctx) (π : Place) : List Entry :=
  match encodeCtx c with
  | none => []
  | some d =>
    match runCtx d with
    | none => []
    | some ctx =>
      match okOpt (eval.total ctx d.heap) with
      | none => []
      | some (m, h1) =>
        open Classical in
        if hp : ∃ e ∈ m.entries.val, PlaceRep ctx.program.exprs.nodes.val h1 e.place π
        then
          match okOpt (eval.explain ctx h1 m hp.choose.place) with
          | none => []
          | some (xs, h2) => decodeExplained ctx.program.exprs.nodes.val h2 xs
        else []

end Lemma.Link
