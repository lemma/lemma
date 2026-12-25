module
public import Specification.Link.Heap
public import Specification.Ir.Answering
public import Specification.Ir.MissingList

/-! The functions of the Rust as the functions of the specification (theorem 0).

Each function of the Rust is stated to refine the law of the Lean function: for Rust data that
stand for the Lean data and are well formed, the Rust function returns `ok` (it ends and does not
panic), and what it returns stands for what the law says, or it is a stop (`Stop`) for the indices
of the machine: a stop is only for work that asks more indices than the machine has, and work that
asks no more returns (`StopFor`). The work is a number of the call alone (`Works`); the work that the Rust does is `rustWorks` (`Proofs/Theorems.lean`).

The planner counts the items of a program before it starts (`plan::room`), and so does
`Prepared::new`. When the machine has room for them (`Program.Fits`) the planner returns; otherwise it
stops, and then the work of planning asks more indices than the machine has (`RoomStop`).

The extracted Vec model permits growth up to `usize::MAX` items. The direct calls below
assume that allocations succeed. Checked calls ask the storage host for growth and propagate
refusal. The runtime theorems in `Proofs/Runtime.lean` link these calls to the same answer
laws and track their allocation histories. The Rust is proven to meet these
propositions in `Proofs`; `rustFunctions` (`Query.lean`, after `query` and `required`) is the
`Functions` that they give, and `answering_of_refines` is that `Answering` follows from them.

The Rust data of a plan are a program and annotations (`PlanData`); of a context, a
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

/-- What a context is made of: the heap holds the keys of the request. -/
structure CtxData where
  program : ir.program.Program
  annotations : ir.annotations.Annotations
  request : eval.request.Request
  heap : eval.heap.Heap

/-- The data of a plan stand for a program and its annotations, and are well formed. -/
def PlanRep (d : PlanData) (P : Program) (A : Annotations) : Prop :=
  ProgramRep d.program P ∧ WfProgram d.program ∧ AnnRep d.annotations P A ∧
    WfAnnotations d.annotations ∧ AnnAtSpots d.annotations P

/-- The data of a context stand for a context, but for its working precision, and are well formed:
the program, the annotations, which hold entries at the spots of the program only (as for `plan`),
and the request with the heap that holds its keys. The index of the table of expressions has at
most 16 slots or four times its nodes, as `Exprs::intern` keeps it from `Exprs::new`. -/
def CtxDataRep (d : CtxData) (c : Ctx) : Prop :=
  ProgramRep d.program c.prog ∧ WfProgram d.program ∧ AnnRep d.annotations c.prog c.ann ∧
    WfAnnotations d.annotations ∧ AnnAtSpots d.annotations c.prog ∧ RequestRep d.heap d.request c.req ∧
    WfRequest d.heap d.request ∧ WfHeap d.program.exprs.nodes.val d.heap ∧
    d.program.exprs.nodes.val.length < nameLimit ∧
    d.program.exprs.slots.val.length ≤ max 16 (4 * d.program.exprs.nodes.val.length)

/-- The data of a program and its evidence hold nothing but what stands for it: every node of the
table is an expression of the program, and the evidence has no more nodes and entries than the spots of
the program ask. -/
def PlanSized (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) : Prop :=
  (∀ i < rp.exprs.nodes.val.length, ∃ e, ExprRep rp.exprs.nodes.val i e ∧ P.HasExpr e) ∧
    ra.nodes.val.length ≤ Annotations.spotNodes P A ∧ ra.members.val.length ≤ P.memberCount ∧
    ra.sizes.val.length ≤ P.rowCount ∧ ra.unit_ranks.val.length ≤ P.rowCount

/-- For every program and annotations that the machine has room for there are Rust data that stand for
them and hold nothing else: the table of expressions and the table of annotations are built by
`intern`. -/
def EncodePlan : Prop :=
  ∀ P A, P.Fits → Annotations.Fits P A →
    ∃ d : PlanData, PlanRep d P A ∧ PlanSized d.program d.annotations P A ∧
      d.program.exprs.nodes.val.length < nameLimit

/-- A cell of a heap of `n` cells is small: a list has no more items than a step can index (a 64th
of the indices, `outcome_room`), and a table no more rows, and its values are within an eighth of the
indices (`place_room`); a dimension has at most 4,294,967,296 measures (distinct, each a
name); an instance has at most `partRoom` arguments (those of an application of the program, `machine::rule_room`); a list of
ids of a requirement is within an eighth of the indices (the operands of a primitive or of a
`violate`, or the key of a row of a table); a subject has at most `n` enclosing elements (one for
each binder of a frame, a chain of earlier cells) and a violation at most `n` sources (distinct
cells). The numbers of a cell are within the limit of exact arithmetic (`CellValid` of `WfHeap`). -/
def CellSmall (n : Nat) : eval.heap.Cell → Prop
  | .List s => s.len.val ≤ stepRoom
  | .Keyed s v => s.len.val ≤ stepRoom ∧ v.len.val ≤ heapRoom
  | .Amount _ (.Dimension s) => s.len.val ≤ nameLimit
  | .Instance _ _ s => s.len.val ≤ partRoom
  | .Subject _ _ s => s.len.val ≤ n
  | .Source _ r => ∀ k ∈ reqIdLens r, k ≤ heapRoom
  | .Violation s => s.len.val ≤ n
  | _ => True

/-- Every cell of the heap is small (`CellSmall`): no loop over a range of a cell overflows. A frame
has no more binders than the heap has cells, since its binders are a chain of earlier cells. -/
def CellsSmall (heap : eval.heap.Heap) : Prop :=
  ∀ c ∈ heap.cells.val, CellSmall heap.cells.val.length c

/-- The heap that holds the keys of a request: its cells are at most those of the values of the
request and a cell for each part of a path of it, and no list or table of it is large
(`CellsSmall`). -/
def InitialHeap (c : Ctx) (heap : eval.heap.Heap) : Prop :=
  heap.cells.val.length ≤ c.requestCost + c.requestPaths ∧ CellsSmall heap

/-- For every request whose work the machine has the indices for, of a program that it has room for,
there are Rust data that stand for
the context: the heap holds the keys of the request, which are interned in it, and is small. -/
def EncodeRequest : Prop :=
  ∀ c : Ctx, c.Fits → 64 * c.requestWork < 2 ^ Usize.numBits →
    ∃ d : CtxData, CtxDataRep d c ∧ InitialHeap c d.heap ∧
      PlanSized d.program d.annotations c.prog c.ann

/-- The Rust data exist for the representable data. -/
def EncodeExists : Prop := EncodePlan ∧ EncodeRequest

/-! ## The refinements -/

/-- A stop of the count of the items of a program (`plan::room`): it is for the indices, and the work
of planning asks more indices than the machine has, when the data hold nothing but what stands for the
program. -/
def RoomStop (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (s : eval.storage.Stop) : Prop :=
  s = .Index ∧ (PlanSized rp ra P A → ¬ 64 * planWork P A < 2 ^ Usize.numBits)

/-- The vectors of the data of a program and its evidence are within a 64th of the indices. -/
def DataRoom (rp : ir.program.Program) (ra : ir.annotations.Annotations) : Prop :=
  64 * (rp.exprs.nodes.val.length + ra.nodes.val.length + ra.members.val.length +
    ra.sizes.val.length + ra.unit_ranks.val.length) ≤ Usize.max

/-- `plan::room` returns only when the machine has room for the program, its evidence and the data, and
otherwise it is a stop for the work of planning. -/
def RoomRefines : Prop :=
  ∀ (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program) (A : Annotations),
    ProgramRep rp P → WfProgram rp → AnnRep ra P A → WfAnnotations ra →
    P.Representable → Annotations.Representable P A →
    ∃ r, plan.room.room rp ra = .ok r ∧
      match r with
      | .Ok () => P.Fits ∧ Annotations.Fits P A ∧ DataRoom rp ra
      | .Err s => RoomStop rp ra P A s

/-- `Prepared::new` returns what the contexts of a planned program share, and `Ctx::new` returns a
context of it and the request that stands for the context of the data and is well formed; or
`Prepared::new` stops for the room of the program. -/
def NewRefines : Prop :=
  ∀ (d : CtxData) (c : Ctx), CtxDataRep d c → c.Representable → Accepted c.prog c.ann →
    ∃ r, eval.context.Prepared.new d.program d.annotations = .ok r ∧
      match r with
      | .Ok p => c.Fits ∧ ∃ ctx, eval.context.Ctx.new p d.request = .ok ctx ∧
          CtxRep ctx d.heap c ∧ WfCtx ctx d.heap
      | .Err s => RoomStop d.program d.annotations c.prog c.ann s

/-- A stop of a function of the Rust for an amount of work: it is for the indices, and the work asks
more indices than the machine has. -/
def StopFor (work : Nat) (s : eval.storage.Stop) : Prop :=
  s = .Index ∧ ¬ 64 * work < 2 ^ Usize.numBits

/-- What a function that may stop returns, for an amount of work: what `good` says, or a stop for
the work (`StopFor`); and it is no stop when the machine has the indices that the work asks. -/
def Returns {α : Type} (work : Nat) (r : core.result.Result α eval.storage.Stop)
    (good : α → Prop) : Prop :=
  (match r with
    | .Ok a => good a
    | .Err s => StopFor work s) ∧
  (64 * work < 2 ^ Usize.numBits → ∃ a, r = .Ok a)

/-- `plan` returns the plan when the program is accepted, and otherwise the reports of the Lean, each
once and none when the program is accepted (`Reports`), in the order of the reports
(`Report.Before`); or it stops for the room of the program. -/
def PlanRefines : Prop :=
  ∀ (d : PlanData) (P : Program) (A : Annotations), PlanRep d P A →
    P.Representable → Annotations.Representable P A →
    ∃ r, plan.plan d.program d.annotations = .ok r ∧
      match r with
      | .Err s => RoomStop d.program d.annotations P A s
      | .Ok (.Ok ()) => Accepted P A ∧ Reports P A = ∅
      | .Ok (.Err rs) => ¬ Accepted P A ∧ (∃ xs, List.Forall₂ ReportRep rs.val xs) ∧
        ∀ xs, List.Forall₂ ReportRep rs.val xs →
          xs.Nodup ∧ xs ≠ [] ∧ (∀ x, x ∈ xs ↔ x ∈ Reports P A) ∧
            xs.Pairwise (Report.Before P A)

/-- `missing_list_fallback` finds a list that a request can supply and that has no fallback, for an
accepted program: it finds none exactly when no list is missing (`ListsNeverMissing`), what it finds
is a missing list of a definition that a request can supply (`MissingAt`, `Program.InputMember`),
and it is the first in the order of the search (`Program.firstMissingList`); or it stops for the
room of the program. -/
def ListsRefines : Prop :=
  ∀ (d : PlanData) (P : Program) (A : Annotations), PlanRep d P A →
    P.Representable → Annotations.Representable P A → Accepted P A →
    ∃ r, plan.input_lists.missing_list_fallback d.program d.annotations = .ok r ∧
      match r with
      | .Ok found => (found = none ↔ ListsNeverMissing P A) ∧
          (∀ d l, found = some (d, l) → MissingAt P d.val (P.InputMember A d.val) l.val) ∧
          found.map (fun p => (p.1.val, p.2.val)) = P.firstMissingList A
      | .Err s => RoomStop d.program d.annotations P A s

/-- `intake` accepts exactly the requests that the Lean accepts, for a program that is planned (the
evidence of the sites is that of the plan: without it the Lean `Evidence.ofPlan` reads the
annotations of a program they do not fit). -/
def IntakeRefines : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx),
    CtxRep ctx heap c → WfCtx ctx heap → c.Fits → Planned c.prog c.ann →
    ∃ b, eval.intake ctx heap = .ok b ∧ (b = true ↔ c.Intake)

/-- A function of the Rust that makes a memo (`eval`, `sweep`, `total`) returns the memo of an answer
of its law, in a heap that is well formed, for a plan of the program and an accepted request, and
the precision of the Rust; or it stops for the work of the answer (`Returns`). -/
def AnswerRefines (W : Works)
    (run : eval.context.Ctx → eval.heap.Heap →
      Result (core.result.Result eval.outcome.Memo eval.storage.Stop × eval.heap.Heap))
    (law : Ctx → List Entry → Prop) : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (es : List Entry),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap c heap → c.Fits → c.δ = δRust →
    Setup c c.ann → law c es →
    ∃ r heap', run ctx heap = .ok (r, heap') ∧
      Returns (W.answer c es) r fun memo =>
        WfHeap ctx.program.exprs.nodes.val heap' ∧
        (∃ es', MemoRep c ctx.program.exprs.nodes.val heap' memo es') ∧
        ∀ es', MemoRep c ctx.program.exprs.nodes.val heap' memo es' → law c es'

/-- `eval` returns the memo of an answer for the root places (`EvalLaw`). -/
def EvalRefines (W : Works) : Prop := AnswerRefines W eval.eval EvalLaw

/-- `sweep` returns the memo of an answer for the swept places (`SweepLaw`). -/
def SweepRefines (W : Works) : Prop := AnswerRefines W eval.sweep SweepLaw

/-- `total` returns the memo of an answer for every place of the request (`TotalLaw`). -/
def TotalRefines (W : Works) : Prop := AnswerRefines W eval.total TotalLaw

/-- `explain`, run on a place of the answer of `total` (on the memo and in the heap that `total`
returns), returns the entries of the explanation of that place, each with its reads
(`ExplainLaw`), in the order in which that answer holds them, or it stops for the work of the
answer. -/
def ExplainRefines (W : Works) : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap heap1 : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap c heap → c.Fits → c.δ = δRust →
    Setup c c.ann →
    eval.total ctx heap = .ok (.Ok memo, heap1) →
    WfHeap ctx.program.exprs.nodes.val heap1 →
    MemoRep c ctx.program.exprs.nodes.val heap1 memo es →
    PlaceRep ctx.program.exprs.nodes.val heap1 place π →
    HasEntry es π →
    ∃ r heap2, eval.explain ctx heap1 memo place = .ok (r, heap2) ∧
      Returns (W.answer c es) r fun xs =>
        WfHeap ctx.program.exprs.nodes.val heap2 ∧
        (∃ es', List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val heap2) xs.val es') ∧
        ∀ es', List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val heap2) xs.val es' →
          ExplainLaw c π es' ∧ es'.Sublist es

/-! ## The functions of the Rust -/

/-- The data of a plan that stand for the program and hold nothing else, if there are some. -/
noncomputable def encodePlan (P : Program) (A : Annotations) : Option PlanData :=
  open Classical in
  if h : ∃ d : PlanData, PlanRep d P A ∧ PlanSized d.program d.annotations P A then some h.choose else none

/-- The data of a context that stand for it and hold nothing else, if there are some. -/
noncomputable def encodeCtx (c : Ctx) : Option CtxData :=
  open Classical in
  if h : ∃ d : CtxData, CtxDataRep d c ∧ InitialHeap c d.heap ∧
      PlanSized d.program d.annotations c.prog c.ann then some h.choose else none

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
its program and annotations, or the stop of `Prepared::new`. -/
def runCtx (d : CtxData) : Option (core.result.Result eval.context.Ctx eval.storage.Stop) :=
  match okOpt (eval.context.Prepared.new d.program d.annotations) with
  | some (.Ok p) => (okOpt (eval.context.Ctx.new p d.request)).map .Ok
  | some (.Err s) => some (.Err s)
  | none => none

/-- The machine of the Rust: its indices are a `usize`, and its host grants what is asked (an
allocation that a host refuses aborts the process, which no run of the extraction is). -/
def rustMachine : Execution.Machine where
  bits := Usize.numBits
  positive := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
  grants := fun _ _ => true

/-- The run of a function of the Rust that does not stop: `broken` when it panics. -/
def runOk {α β : Type} (r : Result α) (f : α → β) : Execution.Run β :=
  match okOpt r with
  | some a => .returned (f a)
  | none => .broken

/-- The run that a stop of the Rust is, for an amount of work: a stop is of the indices that the work
asks. -/
def stopped {β : Type} (work : Nat) : eval.storage.Stop → Execution.Run β
  | .Index => .stopped (.index (64 * work))
  | .Layout => .stopped (.layout (64 * work))
  | .Refused => .stopped (.refused (64 * work))

/-- The run of a function of the Rust that may stop and has no heap, for an amount of work. -/
def runPlan {α β : Type} (work : Nat) (r : Result (core.result.Result α eval.storage.Stop))
    (f : α → β) : Execution.Run β :=
  match okOpt r with
  | some (.Ok a) => .returned (f a)
  | some (.Err s) => stopped work s
  | none => .broken

/-- The run of a function of the Rust that may stop, for an amount of work. -/
def runStop {α β : Type} (work : Nat)
    (r : Result (core.result.Result α eval.storage.Stop × eval.heap.Heap))
    (f : α → eval.heap.Heap → β) : Execution.Run β :=
  match okOpt r with
  | some (.Ok a, h) => .returned (f a h)
  | some (.Err s, _) => stopped work s
  | none => .broken

/-- `plan` of the Rust, on the data that stand for the program. A program that no Rust data stand for is
a stop for the indices of its work: a vector of it has no room, or a type names a measure or a
definition beyond `measureLimit`. The contract asks that its work is then more than the machine has. A
panic and reports that stand for nothing give a broken run. -/
noncomputable def rustPlan (W : Works) (P : Program) (A : Annotations) :
    Execution.Run (Except (List Report) Unit) :=
  match encodePlan P A with
  | none => .stopped (.index (64 * W.plan P A))
  | some d =>
    runPlan (W.plan P A) (plan.plan d.program d.annotations) fun
      | .Ok () => .ok ()
      | .Err rs => .error (decodeReports rs)

/-- The list check of the Rust, as `rustPlan`. -/
noncomputable def rustLists (W : Works) (P : Program) (A : Annotations) : Execution.Run Bool :=
  match encodePlan P A with
  | none => .stopped (.index (64 * W.plan P A))
  | some d =>
    runPlan (W.plan P A) (plan.input_lists.missing_list_fallback d.program d.annotations) (·.isNone)

/-- `intake` of the Rust. It stops when `Prepared::new` does. A context that no Rust data stand for is a stop for the indices of its work:
it has a table, a text or a position that a `usize` does not count, or the machine has no room for its
program. The contract asks that its work
is then more than the machine has. -/
noncomputable def rustIntake (W : Works) (c : Ctx) : Execution.Run Bool :=
  match encodeCtx c with
  | none => .stopped (.index (64 * W.request c))
  | some d =>
    match runCtx d with
    | some (.Ok ctx) => runOk (eval.intake ctx d.heap) id
    | some (.Err s) => stopped (W.request c) s
    | none => .broken

/-- The work of the answer of a law: of an answer that the law has, which is one. -/
noncomputable def answerWork (W : Works) (c : Ctx) (law : Ctx → List Entry → Prop) : Nat :=
  open Classical in
  if h : ∃ es, law c es then W.answer c h.choose else 0

/-- The answer of a function of the Rust that makes a memo and a heap from a context. A stop of
`Prepared::new` and a context that no Rust data stand for are a stop, as for `rustIntake`, for the work
of the answer. -/
noncomputable def rustAnswer (W : Works)
    (run : eval.context.Ctx → eval.heap.Heap →
      Result (core.result.Result eval.outcome.Memo eval.storage.Stop × eval.heap.Heap))
    (law : Ctx → List Entry → Prop) (c : Ctx) : Execution.Run (List Entry) :=
  match encodeCtx c with
  | none => .stopped (.index (64 * answerWork W c law))
  | some d =>
    match runCtx d with
    | none => .broken
    | some (.Err s) => stopped (answerWork W c law) s
    | some (.Ok ctx) =>
      runStop (answerWork W c law) (run ctx d.heap) fun m h =>
        decodeMemo c ctx.program.exprs.nodes.val h m

/-- `explain` of the Rust: on the place of the answer of `total` that stands for the place, in the
heap that `total` returns. It is broken when `total` gives no answer with an entry for the place. -/
noncomputable def rustExplain (W : Works) (c : Ctx) (π : Place) : Execution.Run (List Entry) :=
  match encodeCtx c with
  | none => .broken
  | some d =>
    match runCtx d with
    | some (.Ok ctx) =>
      match okOpt (eval.total ctx d.heap) with
      | some (.Ok m, h1) =>
        open Classical in
        if hp : ∃ e ∈ m.entries.val, PlaceRep ctx.program.exprs.nodes.val h1 e.place π
        then
          runStop (W.answer c (decodeMemo c ctx.program.exprs.nodes.val h1 m))
              (eval.explain ctx h1 m hp.choose.place) fun xs h2 =>
            decodeExplained ctx.program.exprs.nodes.val h2 xs
        else .broken
      | _ => .broken
    | _ => .broken

end Lemma.Link
