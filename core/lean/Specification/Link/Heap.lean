module
public import Specification.Link.Static

/-! The dynamic data of the Rust as the dynamic data of the specification.

The Rust holds the values, thunks, instances, frames, paths, subjects, requirements and sources of
an evaluation in one table, the heap, whose cells hold ids of earlier cells and which is
hash-consed (`Heap::intern`). `ValueRep nodes cells i v` says that the cell `i` stands for the
value `v`; a thunk that is an expression in a frame holds the id of the expression in the table of
the program (`nodes`). The relations of values, thunks, instances and frames are one family,
as in the Lean (`Values.lean`). Equality of ids is equality of Lean values on a heap that is well
formed (`WfHeap`), which the evaluating functions keep.

A request is a table of values and entries, a path of the heap and a value of the table; the first
entry of a key is its value (`RequestRep`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-! ## Paths and keys -/

/-- A segment of a key. -/
def SegRep : eval.heap.Seg → Segment → Prop
  | .Label u, .label l => NatRep u l
  | .Application u, .application n => NatRep u n
  | .Position u, .position j => NatRep u j
  | _, _ => False

/-- The cell `i` is the key `k`: the empty key, or a key and a segment after it. -/
inductive PathRep (cells : List eval.heap.Cell) : Nat → Key → Prop where
  | nil {i : Nat} (h : cells[i]? = some .PathEnd) : PathRep cells i []
  | push {i : Nat} {p : Usize} {s : eval.heap.Seg} {k : Key} {g : Segment}
      (h : cells[i]? = some (.PathPush p s)) (hp : PathRep cells p.val k) (hs : SegRep s g) :
      PathRep cells i (k ++ [g])

/-- An optional number, as the member of a frame or of a subject. -/
def OptNatRep : Option Usize → Option Nat → Prop
  | none, none => True
  | some u, some n => NatRep u n
  | _, _ => False

/-! ## Values, thunks, instances and frames -/

mutual

/-- The cell `i` is the value `v`. -/
inductive ValueRep (nodes : List ir.program.Node) (cells : List eval.heap.Cell) :
    Nat → Value → Prop where
  | bool {i : Nat} {b : Bool} (h : cells[i]? = some (.Bool b)) : ValueRep nodes cells i (.bool b)
  | num {i : Nat} {r : math.rationals.Rational} {q : ℚ} (h : cells[i]? = some (.Num r))
      (hv : Rational.Valid r) (hq : Rational.toQ r = q) : ValueRep nodes cells i (.num q)
  | amt {i : Nat} {r : math.rationals.Rational} {m : ir.syntax.Meas} {q : ℚ} {n : Meas}
      (h : cells[i]? = some (.Amount r m)) (hv : Rational.Valid r) (hq : Rational.toQ r = q)
      (hm : MeasRep m n) : ValueRep nodes cells i (.amt q n)
  | text {i : Nat} {v : alloc.vec.Vec U32} {ps : List Nat} (h : cells[i]? = some (.Text v))
      (hp : v.val.map (·.val) = ps) : ValueRep nodes cells i (.text ps)
  | range {i : Nat} {a b : Usize} {x y : Value} (h : cells[i]? = some (.Range a b))
      (hx : ValueRep nodes cells a.val x) (hy : ValueRep nodes cells b.val y) :
      ValueRep nodes cells i (.range x y)
  | list {i : Nat} {v : alloc.vec.Vec Usize} {ts : List Thunk} (h : cells[i]? = some (.List v))
      (ht : List.Forall₂ (ThunkRep nodes cells) (ids v) ts) : ValueRep nodes cells i (.list ts)
  | inst {i : Nat} {j : Usize} {I : Instance} (h : cells[i]? = some (.Inst j))
      (hj : InstanceRep nodes cells j.val I) : ValueRep nodes cells i (.inst I)
  | keyed {i : Nat} {rows : alloc.vec.Vec eval.heap.Row} {rl : List (Instance × List Value)}
      (h : cells[i]? = some (.Keyed rows)) (hr : RowsRep nodes cells rows.val rl) :
      ValueRep nodes cells i (.keyed rl)

/-- The cell `i` is the thunk `t`: a ready value, or an expression of the program in a frame. -/
inductive ThunkRep (nodes : List ir.program.Node) (cells : List eval.heap.Cell) :
    Nat → Thunk → Prop where
  | ready {i : Nat} {v : Usize} {x : Value} (h : cells[i]? = some (.Ready v))
      (hv : ValueRep nodes cells v.val x) : ThunkRep nodes cells i (.ready x)
  | pending {i : Nat} {e f : Usize} {x : Expr} {Φ : Frame} (h : cells[i]? = some (.Pending e f))
      (he : ExprRep nodes e.val x) (hf : FrameRep nodes cells f.val Φ) :
      ThunkRep nodes cells i (.pending x Φ)

/-- The cell `i` is the instance `I`: its definition, its path and its arguments. -/
inductive InstanceRep (nodes : List ir.program.Node) (cells : List eval.heap.Cell) :
    Nat → Instance → Prop where
  | mk {i : Nat} {d p : Usize} {args : alloc.vec.Vec eval.heap.Arg} {dl : Nat} {k : Key}
      {al : List (Nat × Thunk)} (h : cells[i]? = some (.Instance d p args)) (hd : NatRep d dl)
      (hp : PathRep cells p.val k) (ha : InstArgsRep nodes cells args.val al) :
      InstanceRep nodes cells i (.mk dl k al)

/-- The cell `i` is the frame `Φ`: an instance, what the binders are bound to, and the member. -/
inductive FrameRep (nodes : List ir.program.Node) (cells : List eval.heap.Cell) :
    Nat → Frame → Prop where
  | mk {i : Nat} {j : Usize} {bs : alloc.vec.Vec eval.heap.Bind} {o : Option Usize}
      {I : Instance} {bl : List ((Thunk × Nat) × Expr)} {ol : Option Nat}
      (h : cells[i]? = some (.Frame j bs o)) (hj : InstanceRep nodes cells j.val I)
      (hb : BindsRep nodes cells bs.val bl) (ho : OptNatRep o ol) :
      FrameRep nodes cells i (.mk I bl ol)

/-- The arguments of an instance: the label of the member and the thunk. -/
inductive InstArgsRep (nodes : List ir.program.Node) (cells : List eval.heap.Cell) :
    List eval.heap.Arg → List (Nat × Thunk) → Prop where
  | nil : InstArgsRep nodes cells [] []
  | cons {a : eval.heap.Arg} {xs : List eval.heap.Arg} {l : Nat} {t : Thunk}
      {rest : List (Nat × Thunk)} (hl : NatRep a.label l) (ht : ThunkRep nodes cells a.thunk.val t)
      (hr : InstArgsRep nodes cells xs rest) : InstArgsRep nodes cells (a :: xs) ((l, t) :: rest)

/-- What the binders of a frame are bound to: the thunk, its position and the list operator. -/
inductive BindsRep (nodes : List ir.program.Node) (cells : List eval.heap.Cell) :
    List eval.heap.Bind → List ((Thunk × Nat) × Expr) → Prop where
  | nil : BindsRep nodes cells [] []
  | cons {b : eval.heap.Bind} {xs : List eval.heap.Bind} {t : Thunk} {j : Nat} {e : Expr}
      {rest : List ((Thunk × Nat) × Expr)} (ht : ThunkRep nodes cells b.thunk.val t)
      (hj : NatRep b.position j) (he : ExprRep nodes b.operator.val e)
      (hr : BindsRep nodes cells xs rest) :
      BindsRep nodes cells (b :: xs) (((t, j), e) :: rest)

/-- The rows of a table with keys: an instance and the parts of its key. -/
inductive RowsRep (nodes : List ir.program.Node) (cells : List eval.heap.Cell) :
    List eval.heap.Row → List (Instance × List Value) → Prop where
  | nil : RowsRep nodes cells [] []
  | cons {r : eval.heap.Row} {xs : List eval.heap.Row} {I : Instance} {ks : List Value}
      {rest : List (Instance × List Value)} (hi : InstanceRep nodes cells r.instance.val I)
      (hk : List.Forall₂ (ValueRep nodes cells) (ids r.key) ks) (hr : RowsRep nodes cells xs rest) :
      RowsRep nodes cells (r :: xs) ((I, ks) :: rest)

end

/-! ## Subjects, requirements, sources and outcomes -/

/-- A list element that encloses a violation: the list operator and its position. -/
def EnclosingRep (nodes : List ir.program.Node) (e : eval.heap.Enclosing) (p : Expr × Nat) :
    Prop :=
  ExprRep nodes e.operator.val p.1 ∧ NatRep e.position p.2

/-- The cell `i` is the subject `s`. -/
inductive SubjectRep (nodes : List ir.program.Node) (cells : List eval.heap.Cell) :
    Nat → Subject → Prop where
  | mk {i : Nat} {p : Usize} {m : Option Usize} {en : alloc.vec.Vec eval.heap.Enclosing}
      {k : Key} {ml : Option Nat} {bl : List (Expr × Nat)}
      (h : cells[i]? = some (.Subject p m en)) (hp : PathRep cells p.val k) (hm : OptNatRep m ml)
      (hb : List.Forall₂ (EnclosingRep nodes) en.val bl) :
      SubjectRep nodes cells i ⟨k, ml, bl⟩

/-- The requirement of a source. -/
def ReqRep (nodes : List ir.program.Node) (cells : List eval.heap.Cell) :
    eval.heap.Req → Requirement → Prop
  | .Present, .present => True
  | .Shape t, .shape T => TyRep t T
  | .DivisorNotZero, .divisorNotZero => True
  | .StepPositive u, .stepPositive v => ValueRep nodes cells u.val v
  | .InsideDomain o vs, .insideDomain op ws =>
    opIr o = op ∧ List.Forall₂ (ValueRep nodes cells) (ids vs) ws
  | .WithinExactLimit o, .withinExactLimit op => opIr o = op
  | .PrecisionEnough o vs, .precisionEnough op ws =>
    opIr o = op ∧ List.Forall₂ (ValueRep nodes cells) (ids vs) ws
  | .ScalePositive m u q, .scalePositive m' u' s =>
    NatRep m m' ∧ NatRep u u' ∧ Rational.Valid q ∧ Rational.toQ q = s
  | .ListNotEmpty, .listNotEmpty => True
  | .CountWhole u, .countWhole v => ValueRep nodes cells u.val v
  | .Match vs, .match_ ws => List.Forall₂ (ValueRep nodes cells) (ids vs) ws
  | .KeyContainsValue u, .keyContainsValue v => ValueRep nodes cells u.val v
  | .KeysDistinct a b, .keysDistinct x y =>
    List.Forall₂ (ValueRep nodes cells) (ids a) x ∧ List.Forall₂ (ValueRep nodes cells) (ids b) y
  | .Stated g vs, .stated g' ws => NatRep g g' ∧ List.Forall₂ (ValueRep nodes cells) (ids vs) ws
  | _, _ => False

/-- The cell `i` is the source `s`: a subject and a requirement. -/
inductive SourceRep (nodes : List ir.program.Node) (cells : List eval.heap.Cell) :
    Nat → Source → Prop where
  | mk {i : Nat} {j : Usize} {r : eval.heap.Req} {s : Subject} {q : Requirement}
      (h : cells[i]? = some (.Source j r)) (hs : SubjectRep nodes cells j.val s)
      (hr : ReqRep nodes cells r q) : SourceRep nodes cells i ⟨s, q⟩

/-- The outcome of a place: a value, or the sources of a violation in order, which are not none. -/
inductive OutcomeRep (nodes : List ir.program.Node) (cells : List eval.heap.Cell) :
    eval.outcome.Outcome → Outcome → Prop where
  | val {v : Usize} {x : Value} (h : ValueRep nodes cells v.val x) :
      OutcomeRep nodes cells (.Val v) (.val x)
  | violation {v : alloc.vec.Vec Usize} {ss : List Source} (hne : ss ≠ [])
      (h : List.Forall₂ (SourceRep nodes cells) (ids v) ss) :
      OutcomeRep nodes cells (.Violation v) (.violation ss hne)

/-! ## Places, entries and the memo -/

/-- A place: a frame of the heap and an expression of the table of the program. -/
def PlaceRep (nodes : List ir.program.Node) (cells : List eval.heap.Cell)
    (p : eval.outcome.Place) (π : Place) : Prop :=
  FrameRep nodes cells p.frame.val π.frame ∧ ExprRep nodes p.expr.val π.expr

/-- An entry of an answer: a place, its outcome and the places its rule reads. -/
def EntryRep (nodes : List ir.program.Node) (cells : List eval.heap.Cell)
    (e : eval.outcome.Entry) (x : Entry) : Prop :=
  PlaceRep nodes cells e.place x.place ∧ OutcomeRep nodes cells e.outcome x.outcome ∧
    List.Forall₂ (PlaceRep nodes cells) e.reads.val x.reads

/-- The entries of a memo, in order, stand for the entries `es` of an answer. -/
def MemoRep (nodes : List ir.program.Node) (cells : List eval.heap.Cell)
    (m : eval.outcome.Memo) (es : List Entry) : Prop :=
  List.Forall₂ (EntryRep nodes cells) m.entries.val es

/-! ## The request -/

def ratioUnitIr : eval.request.RatioUnit → RatioUnit
  | .Percent => .percent
  | .Permille => .permille

/-- A factor of an amount that a request gives: the key of an instance, a measure, a unit and an
exponent. -/
def ReqFactorRep (cells : List eval.heap.Cell) (f : eval.request.ReqFactor)
    (p : Key × Nat × Nat × Int) : Prop :=
  PathRep cells f.path.val p.1 ∧ NatRep f.measure p.2.1 ∧ NatRep f.unit p.2.2.1 ∧
    IntRep f.exponent p.2.2.2

/-- The value `i` of the table of a request is the request value `x`. -/
inductive ReqValRep (vals : List eval.request.ReqVal) (cells : List eval.heap.Cell) :
    Nat → Ir.ReqVal → Prop where
  | bool {i : Nat} {b : Bool} (h : vals[i]? = some (.Bool b)) : ReqValRep vals cells i (.bool b)
  | num {i : Nat} {r : math.rationals.Rational} {q : ℚ} (h : vals[i]? = some (.Num r))
      (hv : Rational.Wf r) (hq : Rational.toQ r = q) : ReqValRep vals cells i (.num q)
  | text {i : Nat} {v : alloc.vec.Vec U32} {ps : List Nat} (h : vals[i]? = some (.Text v))
      (hp : v.val.map (·.val) = ps) : ReqValRep vals cells i (.text ps)
  | amount {i : Nat} {r : math.rationals.Rational} {v : alloc.vec.Vec eval.request.ReqFactor}
      {n : ℚ} {fs : List (Key × Nat × Nat × Int)} (h : vals[i]? = some (.Amount r v))
      (hv : Rational.Wf r) (hq : Rational.toQ r = n)
      (hf : List.Forall₂ (ReqFactorRep cells) v.val fs) : ReqValRep vals cells i (.amount n fs)
  | ratio {i : Nat} {r : math.rationals.Rational} {u : eval.request.RatioUnit} {n : ℚ}
      (h : vals[i]? = some (.Ratio r u)) (hv : Rational.Wf r) (hq : Rational.toQ r = n) :
      ReqValRep vals cells i (.ratio n (ratioUnitIr u))
  | range {i : Nat} {a b : Usize} {x y : Ir.ReqVal} (h : vals[i]? = some (.Range a b))
      (hx : ReqValRep vals cells a.val x) (hy : ReqValRep vals cells b.val y) :
      ReqValRep vals cells i (.range x y)
  | list {i : Nat} {v : alloc.vec.Vec Usize} {items : List Ir.ReqVal}
      (h : vals[i]? = some (.List v)) (hi : List.Forall₂ (ReqValRep vals cells) (ids v) items) :
      ReqValRep vals cells i (.list items)
  | rows {i : Nat} {n : Usize} {nl : Nat} (h : vals[i]? = some (.Rows n)) (hn : NatRep n nl) :
      ReqValRep vals cells i (.rows nl)

/-- The request of the Rust is the function `f` of keys: the value of the first entry whose path is
the key, and none when no entry has it. Every entry has a key and a value. -/
def RequestRep (cells : List eval.heap.Cell) (rq : eval.request.Request) (f : Key → Option Ir.ReqVal) :
    Prop :=
  (∀ e ∈ rq.entries.val, ∃ k x, PathRep cells e.1.val k ∧ ReqValRep rq.values.val cells e.2.val x) ∧
  ∀ k x, f k = some x ↔ ∃ (i : Nat) (e : Usize × Usize), rq.entries.val[i]? = some e ∧ PathRep cells e.1.val k ∧
    (∀ (j : Nat) (e' : Usize × Usize), j < i → rq.entries.val[j]? = some e' → ¬ PathRep cells e'.1.val k) ∧
    ReqValRep rq.values.val cells e.2.val x

/-! ## The context -/

/-- The context of the Rust, after `Ctx::new`, stands for the context of the Lean but for the working
precision, which the Rust decides: the program, the annotations of the plan and the request, whose
keys are paths of the heap. -/
def CtxRep (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) : Prop :=
  ProgramRep ctx.program c.prog ∧ AnnRep ctx.annotations c.prog c.ann ∧
    RequestRep heap.cells.val ctx.request c.req

/-! ## Well formed data -/

/-- The ids of the heap that a requirement holds. -/
def reqParts : eval.heap.Req → List Nat
  | .StepPositive u => [u.val]
  | .InsideDomain _ vs => ids vs
  | .PrecisionEnough _ vs => ids vs
  | .CountWhole u => [u.val]
  | .Match vs => ids vs
  | .KeyContainsValue u => [u.val]
  | .KeysDistinct a b => ids a ++ ids b
  | .Stated _ vs => ids vs
  | _ => []

/-- The ids of the heap that a cell holds. -/
def cellParts : eval.heap.Cell → List Nat
  | .PathPush p _ => [p.val]
  | .Range a b => [a.val, b.val]
  | .List v => ids v
  | .Inst j => [j.val]
  | .Keyed rows => rows.val.flatMap fun r => r.instance.val :: ids r.key
  | .Ready v => [v.val]
  | .Pending _ f => [f.val]
  | .Instance _ p args => p.val :: args.val.map (·.thunk.val)
  | .Frame j bs _ => j.val :: bs.val.map (·.thunk.val)
  | .Subject p _ _ => [p.val]
  | .Source s r => s.val :: reqParts r
  | _ => []

/-- The numbers that a cell holds are valid (`Rational.Valid`): the evaluating functions only make
cells of valid numbers, and `Heap::intern` compares every number of the heap with the number of a new
cell (`same_number`), which the functions of `math::rationals` do without a failure for valid numbers
only. -/
def CellValid : eval.heap.Cell → Prop
  | .Num r => Rational.Valid r
  | .Amount r _ => Rational.Valid r
  | .Source _ (.ScalePositive _ _ q) => Rational.Valid q
  | _ => True

/-- The expressions that a cell holds are nodes of the program, whose table has `n` nodes: a cell
stands for the same thing when the table is extended (`Ctx::new` adds the `sizeOf` nodes), and a
cell that holds the id of a node that the table has not yet is not a thunk of anything. -/
def CellInRange (n : Nat) : eval.heap.Cell → Prop
  | .Pending e _ => e.val < n
  | .Frame _ bs _ => ∀ b ∈ bs.val, b.operator.val < n
  | .Subject _ _ en => ∀ e ∈ en.val, e.operator.val < n
  | _ => True

/-- The heap is well formed, as the evaluating functions keep it: the empty key is the cell 0, a
cell holds ids of earlier cells, and no two ids stand for one path, value, thunk, instance, frame,
subject or source (the heap is hash-consed), the numbers of its cells are valid, and the
expressions that they hold are nodes of the program (`CellInRange`). -/
def WfHeap (nodes : List ir.program.Node) (cells : List eval.heap.Cell) : Prop :=
  cells[0]? = some .PathEnd ∧ (∀ i c, cells[i]? = some c → ∀ j ∈ cellParts c, j < i) ∧
    (∀ i j k, PathRep cells i k → PathRep cells j k → i = j) ∧
    (∀ i j v, ValueRep nodes cells i v → ValueRep nodes cells j v → i = j) ∧
    (∀ i j t, ThunkRep nodes cells i t → ThunkRep nodes cells j t → i = j) ∧
    (∀ i j I, InstanceRep nodes cells i I → InstanceRep nodes cells j I → i = j) ∧
    (∀ i j Φ, FrameRep nodes cells i Φ → FrameRep nodes cells j Φ → i = j) ∧
    (∀ i j s, SubjectRep nodes cells i s → SubjectRep nodes cells j s → i = j) ∧
    (∀ i j s, SourceRep nodes cells i s → SourceRep nodes cells j s → i = j) ∧
    (∀ (i : Nat) (c : eval.heap.Cell), cells[i]? = some c → CellValid c) ∧
    ∀ (i : Nat) (c : eval.heap.Cell), cells[i]? = some c → CellInRange nodes.length c

/-- The ids of the table of a request that a value holds. -/
def reqValParts : eval.request.ReqVal → List Nat
  | .Range a b => [a.val, b.val]
  | .List v => ids v
  | _ => []

/-- The request is well formed: the parts of a value are earlier values, and the entries are paths
of the heap and values of the table. -/
def WfRequest (cells : List eval.heap.Cell) (rq : eval.request.Request) : Prop :=
  (∀ i v, rq.values.val[i]? = some v → ∀ j ∈ reqValParts v, j < i) ∧
    ∀ e ∈ rq.entries.val, e.1.val < cells.length ∧ e.2.val < rq.values.val.length

/-- A context of the Rust and its heap are well formed. -/
def WfCtx (ctx : eval.context.Ctx) (heap : eval.heap.Heap) : Prop :=
  WfProgram ctx.program ∧ WfAnnotations ctx.annotations ∧
    WfHeap ctx.program.exprs.nodes.val heap.cells.val ∧ WfRequest heap.cells.val ctx.request

end Lemma.Link
