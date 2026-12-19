module
public import Specification.Link.Static

/-! The dynamic data of the Rust as the dynamic data of the specification.

The Rust holds the values, thunks, instances, frames, paths, subjects, requirements and sources of
an evaluation in one table, the heap, whose cells have a fixed size, hold ids of earlier cells and
ranges (`Span`) of the arrays of the heap, and which is hash-consed through an index
(`Heap::intern`). The arrays hold what has a variable length: the ids of lists, of the values of
tables and of requirements, the words of texts and of large numbers, the measures and exponents of
dimensions, the rows of tables, the arguments of instances and the enclosing elements of subjects.
An array is a list of chunks, and a range lies in one chunk: a cell has at most one range in each
array, which goes at the end of the last chunk when it fits there, or else into a new chunk. The
types of `Shape` requirements are a list of their own. A frame is a chain of cells, one for each
binder, nearest first. `ValueRep nodes heap i v` says that the cell `i` stands for the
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

/-! ## Ranges of the arrays of the heap -/

/-- The elements of an array (a list of chunks) in a range: a chunk, a start in it and a length. -/
def spanOf {α : Type} (xs : List (alloc.vec.Vec α)) (s : eval.heap.Span) : List α :=
  match xs[s.chunk.val]? with
  | some c => (c.val.drop s.start.val).take s.len.val
  | none => []

/-- A range lies within a chunk of an array. -/
def SpanIn {α : Type} (xs : List (alloc.vec.Vec α)) (s : eval.heap.Span) : Prop :=
  ∃ c, xs[s.chunk.val]? = some c ∧ s.start.val + s.len.val ≤ c.val.length

/-- The ids in a range of the array of ids. -/
def spanIds (heap : eval.heap.Heap) (s : eval.heap.Span) : List Nat :=
  (spanOf heap.ids.val s).map (·.val)

/-- An array extends another: every chunk keeps its elements, and may gain more at its end. -/
def ChunksExtend {α : Type} (xs ys : List (alloc.vec.Vec α)) : Prop :=
  ∀ (k : Nat) (c : alloc.vec.Vec α), xs[k]? = some c → ∃ c', ys[k]? = some c' ∧ c.val <+: c'.val

/-- No array of the heap has more chunks, and no more types, than the heap has cells: a cell starts
at most one chunk of each array and adds at most one type, so the room of the cells
(`HeapRoom`) is room for the chunks and the types. -/
def ChunksFew (heap : eval.heap.Heap) : Prop :=
  heap.ids.val.length ≤ heap.cells.val.length ∧ heap.words.val.length ≤ heap.cells.val.length ∧
    heap.dims.val.length ≤ heap.cells.val.length ∧ heap.rows.val.length ≤ heap.cells.val.length ∧
    heap.args.val.length ≤ heap.cells.val.length ∧
    heap.enclosings.val.length ≤ heap.cells.val.length ∧
    heap.types.val.length ≤ heap.cells.val.length

/-! ## Paths and keys -/

/-- A segment of a key. -/
def SegRep : eval.heap.Seg → Segment → Prop
  | .Label u, .label l => NatRep u l
  | .Application u, .application n => NatRep u n
  | .Position u, .position j => WordRep u j
  | _, _ => False

/-- The cell `i` is the key `k`: the empty key, or a key and a segment after it. -/
inductive PathRep (heap : eval.heap.Heap) : Nat → Key → Prop where
  | nil {i : Nat} (h : heap.cells.val[i]? = some .PathEnd) : PathRep heap i []
  | push {i : Nat} {p : Usize} {s : eval.heap.Seg} {k : Key} {g : Segment}
      (h : heap.cells.val[i]? = some (.PathPush p s)) (hp : PathRep heap p.val k) (hs : SegRep s g) :
      PathRep heap i (k ++ [g])

/-- An optional number, as the member of a frame or of a subject. -/
def OptNatRep : Option Usize → Option Nat → Prop
  | none, none => True
  | some u, some n => NatRep u n
  | _, _ => False

/-! ## Numbers and measures in cells -/

/-- The number of a cell is the representation `r`: the small form is held in the cell, and the
limbs of the large form are a range of the words of the heap, the limbs of the numerator (as many
as the cell says) and then those of the denominator. -/
def NumberRep (heap : eval.heap.Heap) : eval.heap.Number → math.rationals.Rational → Prop
  | .Small x, r => r = .Small x
  | .Large neg s n, r => ∃ p : math.rationals.Parts, r = .Large p ∧ p.negative = neg ∧
      SpanIn heap.words.val s ∧ n.val ≤ s.len.val ∧
      p.numerator.limbs.val = (spanOf heap.words.val s).take n.val ∧
      p.denominator.limbs.val = (spanOf heap.words.val s).drop n.val

/-- The measure of an amount in a cell: a ratio, or a dimension whose measures and exponents are a
range of the dimensions of the heap. -/
def CellMeasRep (heap : eval.heap.Heap) : eval.heap.Measure → Meas → Prop
  | .Ratio, .ratio => True
  | .Dimension s, .dimension d => SpanIn heap.dims.val s ∧ DimListRep (spanOf heap.dims.val s) d
  | _, _ => False

/-! ## Values, thunks, instances and frames -/

mutual

/-- The cell `i` is the value `v`. -/
inductive ValueRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    Nat → Value → Prop where
  | bool {i : Nat} {b : Bool} (h : heap.cells.val[i]? = some (.Bool b)) : ValueRep nodes heap i (.bool b)
  | num {i : Nat} {x : eval.heap.Number} {r : math.rationals.Rational} {q : ℚ}
      (h : heap.cells.val[i]? = some (.Num x)) (hr : NumberRep heap x r)
      (hv : Rational.Valid r) (hq : Rational.toQ r = q) : ValueRep nodes heap i (.num q)
  | amt {i : Nat} {x : eval.heap.Number} {r : math.rationals.Rational} {m : eval.heap.Measure}
      {q : ℚ} {n : Meas} (h : heap.cells.val[i]? = some (.Amount x m)) (hr : NumberRep heap x r)
      (hv : Rational.Valid r) (hq : Rational.toQ r = q) (hm : CellMeasRep heap m n) :
      ValueRep nodes heap i (.amt q n)
  | radical {i : Nat} {id : eval.exact.StoredQuadratic} {s : eval.heap.Span} {d : ℚ} {a : Quadratic d} {D : Dimension}
      (h : heap.cells.val[i]? = some (.Radical id s))
      (hm : CellMeasRep heap (.Dimension s) (.dimension D))
      (hd : 0 ≤ d)
      (v0 : ValueRep nodes heap id.constant.val (.num a.constant))
      (v1 : ValueRep nodes heap id.coefficient.val (.num a.coefficient))
      (v2 : ValueRep nodes heap id.radicand.val (.num d))
      : ValueRep nodes heap i (.radical (.single d a) D)
  | pair {i : Nat} {id : eval.exact.StoredPair} {s : eval.heap.Span} {d e : ℚ} {a : Biquadratic d e} {D : Dimension}
      (h : heap.cells.val[i]? = some (.Pair id s))
      (hm : CellMeasRep heap (.Dimension s) (.dimension D))
      (hd : 0 ≤ d) (he : 0 ≤ e)
      (v0 : ValueRep nodes heap id.base.constant.val (.num a.constant.constant))
      (v1 : ValueRep nodes heap id.base.coefficient.val (.num a.constant.coefficient))
      (v2 : ValueRep nodes heap id.base.radicand.val (.num d))
      (v3 : ValueRep nodes heap id.coefficient.val (.num a.coefficient.constant))
      (v4 : ValueRep nodes heap id.mixed.val (.num a.coefficient.coefficient))
      (v5 : ValueRep nodes heap id.radicand.val (.num e))
      : ValueRep nodes heap i (.radical (.pair d e a) D)
  | text {i : Nat} {s : eval.heap.Span} {ps : List Nat} (h : heap.cells.val[i]? = some (.Text s))
      (hs : SpanIn heap.words.val s) (hp : (spanOf heap.words.val s).map (·.val) = ps) :
      ValueRep nodes heap i (.text ps)
  | range {i : Nat} {a b : Usize} {x y : Value} (h : heap.cells.val[i]? = some (.Range a b))
      (hx : ValueRep nodes heap a.val x) (hy : ValueRep nodes heap b.val y) :
      ValueRep nodes heap i (.range x y)
  | list {i : Nat} {s : eval.heap.Span} {ts : List Thunk} (h : heap.cells.val[i]? = some (.List s))
      (hs : SpanIn heap.ids.val s) (ht : List.Forall₂ (ThunkRep nodes heap) (spanIds heap s) ts) :
      ValueRep nodes heap i (.list ts)
  | inst {i : Nat} {j : Usize} {I : Instance} (h : heap.cells.val[i]? = some (.Inst j))
      (hj : InstanceRep nodes heap j.val I) : ValueRep nodes heap i (.inst I)
  | keyed {i : Nat} {s v : eval.heap.Span} {rl : List (Instance × List Value)}
      (h : heap.cells.val[i]? = some (.Keyed s v)) (hs : SpanIn heap.rows.val s)
      (hv : SpanIn heap.ids.val v)
      (hr : RowsRep nodes heap (spanIds heap v) (spanOf heap.rows.val s) rl) :
      ValueRep nodes heap i (.keyed rl)

/-- The cell `i` is the thunk `t`: a ready value, or an expression of the program in a frame. -/
inductive ThunkRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    Nat → Thunk → Prop where
  | ready {i : Nat} {v : Usize} {x : Value} (h : heap.cells.val[i]? = some (.Ready v))
      (hv : ValueRep nodes heap v.val x) : ThunkRep nodes heap i (.ready x)
  | pending {i : Nat} {e f : Usize} {x : Expr} {Φ : Frame} (h : heap.cells.val[i]? = some (.Pending e f))
      (he : ExprRep nodes e.val x) (hf : FrameRep nodes heap f.val Φ) :
      ThunkRep nodes heap i (.pending x Φ)

/-- The cell `i` is the instance `I`: its definition, its path and its arguments. -/
inductive InstanceRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    Nat → Instance → Prop where
  | mk {i : Nat} {d p : Usize} {s : eval.heap.Span} {dl : Nat} {k : Key}
      {al : List (Nat × Thunk)} (h : heap.cells.val[i]? = some (.Instance d p s)) (hd : NatRep d dl)
      (hp : PathRep heap p.val k) (hs : SpanIn heap.args.val s)
      (ha : InstArgsRep nodes heap (spanOf heap.args.val s) al) :
      InstanceRep nodes heap i (.mk dl k al)

/-- The cell `i` is the frame `Φ`: an instance, the binders, nearest first, and the member. A frame
without binders holds the instance and the member; a frame with binders holds them too, the
nearest binder (the thunk, its position and the list operator) and the cell of the frame of the
binders after it, which has the same instance and member. -/
inductive FrameRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    Nat → Frame → Prop where
  | root {i : Nat} {j : Usize} {o : Option Usize} {I : Instance} {ol : Option Nat}
      (h : heap.cells.val[i]? = some (.FrameRoot j o)) (hj : InstanceRep nodes heap j.val I)
      (ho : OptNatRep o ol) : FrameRep nodes heap i (.mk I [] ol)
  | cons {i : Nat} {j p : Usize} {o : Option Usize} {b : eval.heap.Bind} {I : Instance}
      {bl : List ((Thunk × Nat) × Expr)} {ol : Option Nat} {t : Thunk} {n : Nat} {e : Expr}
      (h : heap.cells.val[i]? = some (.Frame j o b p)) (hj : InstanceRep nodes heap j.val I)
      (ho : OptNatRep o ol) (ht : ThunkRep nodes heap b.thunk.val t) (hn : WordRep b.position n)
      (he : ExprRep nodes b.operator.val e) (hp : FrameRep nodes heap p.val (.mk I bl ol)) :
      FrameRep nodes heap i (.mk I (((t, n), e) :: bl) ol)

/-- The arguments of an instance: the label of the member and the thunk. -/
inductive InstArgsRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    List eval.heap.Arg → List (Nat × Thunk) → Prop where
  | nil : InstArgsRep nodes heap [] []
  | cons {a : eval.heap.Arg} {xs : List eval.heap.Arg} {l : Nat} {t : Thunk}
      {rest : List (Nat × Thunk)} (hl : NatRep a.label l) (ht : ThunkRep nodes heap a.thunk.val t)
      (hr : InstArgsRep nodes heap xs rest) : InstArgsRep nodes heap (a :: xs) ((l, t) :: rest)

/-- The rows of a table with keys: an instance and the parts of its key, which are the ids `vs` from
the start of the key of the row, as many as the key of the row has. -/
inductive RowsRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    List Nat → List eval.heap.Row → List (Instance × List Value) → Prop where
  | nil {vs : List Nat} : RowsRep nodes heap vs [] []
  | cons {vs : List Nat} {r : eval.heap.Row} {xs : List eval.heap.Row} {I : Instance}
      {ks : List Value} {rest : List (Instance × List Value)}
      (hi : InstanceRep nodes heap r.instance.val I)
      (hs : r.key_start.val + r.key_len.val ≤ vs.length)
      (hk : List.Forall₂ (ValueRep nodes heap) ((vs.drop r.key_start.val).take r.key_len.val) ks)
      (hr : RowsRep nodes heap vs xs rest) :
      RowsRep nodes heap vs (r :: xs) ((I, ks) :: rest)

end

/-! ## Subjects, requirements, sources and outcomes -/

/-- A list element that encloses a violation: the list operator and its position. -/
def EnclosingRep (nodes : List ir.program.Node) (e : eval.heap.Enclosing) (p : Expr × Nat) :
    Prop :=
  ExprRep nodes e.operator.val p.1 ∧ WordRep e.position p.2

/-- The cell `i` is the subject `s`. -/
inductive SubjectRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    Nat → Subject → Prop where
  | mk {i : Nat} {p : Usize} {m : Option Usize} {en : eval.heap.Span}
      {k : Key} {ml : Option Nat} {bl : List (Expr × Nat)}
      (h : heap.cells.val[i]? = some (.Subject p m en)) (hp : PathRep heap p.val k) (hm : OptNatRep m ml)
      (hs : SpanIn heap.enclosings.val en)
      (hb : List.Forall₂ (EnclosingRep nodes) (spanOf heap.enclosings.val en) bl) :
      SubjectRep nodes heap i ⟨k, ml, bl⟩

/-- The requirement of a source. -/
def ReqRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    eval.heap.Req → Requirement → Prop
  | .Present, .present => True
  | .Shape u, .shape T => ∃ t, heap.types.val[u.val]? = some t ∧ TyRep t T
  | .DivisorNotZero, .divisorNotZero => True
  | .StepPositive u, .stepPositive v => ValueRep nodes heap u.val v
  | .InsideDomain o vs, .insideDomain op ws =>
    opIr o = op ∧ SpanIn heap.ids.val vs ∧
      List.Forall₂ (ValueRep nodes heap) (spanIds heap vs) ws
  | .WithinExactLimit o, .withinExactLimit op => opIr o = op
  | .PrecisionEnough o vs, .precisionEnough op ws =>
    opIr o = op ∧ SpanIn heap.ids.val vs ∧
      List.Forall₂ (ValueRep nodes heap) (spanIds heap vs) ws
  | .ScalePositive m u x, .scalePositive m' u' s =>
    NatRep m m' ∧ NatRep u u' ∧ ∃ q, NumberRep heap x q ∧ Rational.Valid q ∧ Rational.toQ q = s
  | .ListNotEmpty, .listNotEmpty => True
  | .ExactScalePositive m u x, .exactScalePositive m' u' v =>
    NatRep m m' ∧ NatRep u u' ∧ ValueRep nodes heap x.val v
  | .CountWhole u, .countWhole v => ValueRep nodes heap u.val v
  | .Match vs, .match_ ws => SpanIn heap.ids.val vs ∧
      List.Forall₂ (ValueRep nodes heap) (spanIds heap vs) ws
  | .KeyContainsValue u, .keyContainsValue v => ValueRep nodes heap u.val v
  | .KeysDistinct s, .keysDistinct x => SpanIn heap.ids.val s ∧
      List.Forall₂ (ValueRep nodes heap) (spanIds heap s) x
  | .Stated g vs, .stated g' ws => NatRep g g' ∧ SpanIn heap.ids.val vs ∧
      List.Forall₂ (ValueRep nodes heap) (spanIds heap vs) ws
  | _, _ => False

/-- The cell `i` is the source `s`: a subject and a requirement. -/
inductive SourceRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    Nat → Source → Prop where
  | mk {i : Nat} {j : Usize} {r : eval.heap.Req} {s : Subject} {q : Requirement}
      (h : heap.cells.val[i]? = some (.Source j r)) (hs : SubjectRep nodes heap j.val s)
      (hr : ReqRep nodes heap r q) : SourceRep nodes heap i ⟨s, q⟩

/-- The cell `i` is a violation of the sources `ss`, in order: a range of source ids. -/
def SourcesRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (i : Nat)
    (ss : List Source) : Prop :=
  ∃ s, heap.cells.val[i]? = some (.Violation s) ∧ SpanIn heap.ids.val s ∧
    List.Forall₂ (SourceRep nodes heap) (spanIds heap s) ss

/-- The outcome of a place: a value, or the id of a violation cell of the sources in order, which
are not none. -/
inductive OutcomeRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    eval.outcome.Outcome → Outcome → Prop where
  | val {v : Usize} {x : Value} (h : ValueRep nodes heap v.val x) :
      OutcomeRep nodes heap (.Val v) (.val x)
  | violation {v : Usize} {ss : List Source} (hne : ss ≠ [])
      (h : SourcesRep nodes heap v.val ss) :
      OutcomeRep nodes heap (.Violation v) (.violation ss hne)

/-! ## Places, entries and the memo -/

/-- A place: a frame of the heap and an expression of the table of the program. -/
def PlaceRep (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (p : eval.outcome.Place) (π : Place) : Prop :=
  FrameRep nodes heap p.frame.val π.frame ∧ ExprRep nodes p.expr.val π.expr

/-- An entry of the memo stands for an entry of an answer by its place and its outcome (the memo
keeps no reads). -/
def EntryRep (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (e : eval.outcome.Entry) (x : Entry) : Prop :=
  PlaceRep nodes heap e.place x.place ∧ OutcomeRep nodes heap e.outcome x.outcome

/-- An entry of an explanation: a place, its outcome and the places its rule reads. -/
def ExplainedRep (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (e : eval.outcome.Explained) (x : Entry) : Prop :=
  PlaceRep nodes heap e.place x.place ∧ OutcomeRep nodes heap e.outcome x.outcome ∧
    List.Forall₂ (PlaceRep nodes heap) e.reads.val x.reads

/-- The index of the memo agrees with its entries: its slots are more than the entries, a slot holds
none (0) or an index plus one, no index is in two slots, and the index of every entry is in the slot
of the hash of its place (`hash_place`) or in a later one (cyclically), with no empty slot between.
`Memo::index_of` probes from the slot of the hash of a place to the first empty slot. -/
def MemoIndexAgrees (m : eval.outcome.Memo) : Prop :=
  m.entries.val.length < m.slots.val.length ∧
  (∀ (k : Nat) (x : Usize), m.slots.val[k]? = some x → x.val ≤ m.entries.val.length) ∧
  (∀ (k k' : Nat) (x : Usize), m.slots.val[k]? = some x → m.slots.val[k']? = some x →
    x.val ≠ 0 → k = k') ∧
  ∀ (i : Nat) (e : eval.outcome.Entry), m.entries.val[i]? = some e →
    ∃ h : Usize, eval.outcome.hash_place e.place = .ok h ∧
      ∃ (d : Nat) (x : Usize), d < m.slots.val.length ∧
        m.slots.val[(h.val + d) % m.slots.val.length]? = some x ∧ x.val = i + 1 ∧
        ∀ d' < d, ∀ y : Usize,
          m.slots.val[(h.val + d') % m.slots.val.length]? = some y → y.val ≠ 0

/-- The entries of a memo, in order, stand for the entries `es` of an answer of the context `c`, by
place and outcome, and the reads of each entry are those that its rule gives on the memo of the
entries before it; the index agrees with the entries. -/
def MemoRep (c : Ctx) (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (m : eval.outcome.Memo) (es : List Entry) : Prop :=
  List.Forall₂ (EntryRep nodes heap) m.entries.val es ∧
    (∀ i e, es[i]? = some e → Step c (Memo.ofEntries (es.take i)) e.place e.reads e.outcome) ∧
    MemoIndexAgrees m

/-! ## The request -/

def ratioUnitIr : eval.request.RatioUnit → RatioUnit
  | .Percent => .percent
  | .Permille => .permille

/-- A factor of an amount that a request gives: the key of an instance, a measure, a unit and an
exponent. -/
def ReqFactorRep (heap : eval.heap.Heap) (f : eval.request.ReqFactor)
    (p : Key × Nat × Nat × Int) : Prop :=
  PathRep heap f.path.val p.1 ∧ NatRep f.measure p.2.1 ∧ NatRep f.unit p.2.2.1 ∧
    IntRep f.exponent p.2.2.2

/-- The value `i` of the table of a request is the request value `x`. -/
inductive ReqValRep (vals : List eval.request.ReqVal) (heap : eval.heap.Heap) :
    Nat → Ir.ReqVal → Prop where
  | bool {i : Nat} {b : Bool} (h : vals[i]? = some (.Bool b)) : ReqValRep vals heap i (.bool b)
  | num {i : Nat} {r : math.rationals.Rational} {q : ℚ} (h : vals[i]? = some (.Num r))
      (hv : Rational.Wf r) (hq : Rational.toQ r = q) : ReqValRep vals heap i (.num q)
  | text {i : Nat} {v : alloc.vec.Vec U32} {ps : List Nat} (h : vals[i]? = some (.Text v))
      (hp : v.val.map (·.val) = ps) : ReqValRep vals heap i (.text ps)
  | amount {i : Nat} {r : math.rationals.Rational} {v : alloc.vec.Vec eval.request.ReqFactor}
      {n : ℚ} {fs : List (Key × Nat × Nat × Int)} (h : vals[i]? = some (.Amount r v))
      (hv : Rational.Wf r) (hq : Rational.toQ r = n)
      (hf : List.Forall₂ (ReqFactorRep heap) v.val fs) : ReqValRep vals heap i (.amount n fs)
  | ratio {i : Nat} {r : math.rationals.Rational} {u : eval.request.RatioUnit} {n : ℚ}
      (h : vals[i]? = some (.Ratio r u)) (hv : Rational.Wf r) (hq : Rational.toQ r = n) :
      ReqValRep vals heap i (.ratio n (ratioUnitIr u))
  | range {i : Nat} {a b : Usize} {x y : Ir.ReqVal} (h : vals[i]? = some (.Range a b))
      (hx : ReqValRep vals heap a.val x) (hy : ReqValRep vals heap b.val y) :
      ReqValRep vals heap i (.range x y)
  | list {i : Nat} {v : alloc.vec.Vec Usize} {items : List Ir.ReqVal}
      (h : vals[i]? = some (.List v)) (hi : List.Forall₂ (ReqValRep vals heap) (ids v) items) :
      ReqValRep vals heap i (.list items)
  | rows {i : Nat} {n : Usize} {nl : Nat} (h : vals[i]? = some (.Rows n)) (hn : NatRep n nl) :
      ReqValRep vals heap i (.rows nl)

/-- The index of the first entry of a key id, as the index of the request holds it
(`Request::first_entry`): the slot of the key holds the index plus one, and 0, or no slot, for
none. -/
def firstEntry (rq : eval.request.Request) (k : Nat) : Option Nat :=
  match rq.first.val[k]? with
  | some x => if x.val = 0 then none else some (x.val - 1)
  | none => none

/-- The request of the Rust is the function `f` of keys: the value of the first entry whose path is
the key, and none when no entry has it. Every entry has a key and a value. The index agrees with
the entries: for every key id it gives the first entry with that id, and none when no entry has
it. -/
def RequestRep (heap : eval.heap.Heap) (rq : eval.request.Request) (f : Key → Option Ir.ReqVal) :
    Prop :=
  (∀ e ∈ rq.entries.val, ∃ k x, PathRep heap e.1.val k ∧ ReqValRep rq.values.val heap e.2.val x) ∧
  (∀ k x, f k = some x ↔ ∃ (i : Nat) (e : Usize × Usize), rq.entries.val[i]? = some e ∧ PathRep heap e.1.val k ∧
    (∀ (j : Nat) (e' : Usize × Usize), j < i → rq.entries.val[j]? = some e' → ¬ PathRep heap e'.1.val k) ∧
    ReqValRep rq.values.val heap e.2.val x) ∧
  ∀ k : Nat, firstEntry rq k = rq.entries.val.findIdx? (fun e => e.1.val == k)

/-! ## The context -/

/-- The context of the Rust, after `Ctx::new`, stands for the context of the Lean but for the working
precision, which the Rust decides: the program, the annotations of the plan and the request, whose
keys are paths of the heap. -/
def CtxRep (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) : Prop :=
  ProgramRep ctx.program c.prog ∧ AnnRep ctx.annotations c.prog c.ann ∧
    RequestRep heap ctx.request c.req

/-! ## Well formed data -/

/-- The ids of the heap that a requirement holds. -/
def reqParts (heap : eval.heap.Heap) : eval.heap.Req → List Nat
  | .StepPositive u => [u.val]
  | .InsideDomain _ vs => spanIds heap vs
  | .PrecisionEnough _ vs => spanIds heap vs
  | .ExactScalePositive _ _ u | .CountWhole u => [u.val]
  | .Match vs => spanIds heap vs
  | .KeyContainsValue u => [u.val]
  | .KeysDistinct s => spanIds heap s
  | .Stated _ vs => spanIds heap vs
  | _ => []

/-- The ids of the heap that a cell holds. -/
def cellParts (heap : eval.heap.Heap) : eval.heap.Cell → List Nat
  | .Radical id _ => [id.constant.val, id.coefficient.val, id.radicand.val]
  | .Pair id _ => [id.base.constant.val, id.base.coefficient.val, id.base.radicand.val, id.coefficient.val, id.mixed.val, id.radicand.val]
  | .PathPush p _ => [p.val]
  | .Range a b => [a.val, b.val]
  | .List s => spanIds heap s
  | .Inst j => [j.val]
  | .Keyed s v => (spanOf heap.rows.val s).map (·.instance.val) ++ spanIds heap v
  | .Ready v => [v.val]
  | .Pending _ f => [f.val]
  | .Instance _ p s => p.val :: (spanOf heap.args.val s).map (·.thunk.val)
  | .FrameRoot j _ => [j.val]
  | .Frame j _ b p => [j.val, b.thunk.val, p.val]
  | .Subject p _ _ => [p.val]
  | .Source s r => s.val :: reqParts heap r
  | .Violation s => spanIds heap s
  | _ => []

/-- The values of a table are its rows one after the other: the id of a cell `Inst` of the
instance of the row, then the parts of its key; `o` is the position of the row in the values. -/
def KeyedLayout (heap : eval.heap.Heap) : Nat → List eval.heap.Row → List Nat → Prop
  | _, [], vs => vs = []
  | o, r :: rs, v :: vs => heap.cells.val[v]? = some (.Inst r.instance) ∧ r.key_start.val = o + 1 ∧
      r.key_len.val ≤ vs.length ∧ KeyedLayout heap (o + 1 + r.key_len.val) rs (vs.drop r.key_len.val)
  | _, _ :: _, [] => False

/-- The numbers that a cell holds are valid (`Rational.Valid`), and the values of a table are laid
out by its rows (`KeyedLayout`): the evaluating functions only make such cells, and `Heap::intern`
finds a cell equal to a new one by comparing their representations, which are the same exactly
when the numbers are for valid numbers and the tables for tables so laid out only. -/
def CellValid (heap : eval.heap.Heap) : eval.heap.Cell → Prop
  | .Num x => ∃ r, NumberRep heap x r ∧ Rational.Valid r
  | .Amount x _ => ∃ r, NumberRep heap x r ∧ Rational.Valid r
  | .Keyed s v => KeyedLayout heap 0 (spanOf heap.rows.val s) (spanIds heap v)
  | .Source _ (.ScalePositive _ _ x) => ∃ r, NumberRep heap x r ∧ Rational.Valid r
  | _ => True

/-- The expressions that a cell holds are nodes of the program, whose table has `n` nodes: a cell
stands for the same thing when the table is extended (`Prepared::new` adds the `sizeOf` nodes), and a
cell that holds the id of a node that the table has not yet is not a thunk of anything. -/
def CellInRange (heap : eval.heap.Heap) (n : Nat) : eval.heap.Cell → Prop
  | .Pending e _ => e.val < n
  | .Frame _ _ b _ => b.operator.val < n
  | .Subject _ _ en => ∀ e ∈ spanOf heap.enclosings.val en, e.operator.val < n
  | _ => True

/-- The index of the heap agrees with its cells: its slots are more than the cells, a slot holds
none (0) or an id plus one, no id is in two slots (so a probe meets an empty slot), and the id of
every cell is in the slot of its hash (`hash_cell`) or in a later one (cyclically), with no empty
slot between. `Heap::find` probes from the slot of the hash of a cell to the first empty slot. -/
def IndexAgrees (heap : eval.heap.Heap) : Prop :=
  heap.cells.val.length < heap.index.slots.val.length ∧
  (∀ (k : Nat) (x : Usize), heap.index.slots.val[k]? = some x → x.val ≤ heap.cells.val.length) ∧
  (∀ (k k' : Nat) (x : Usize), heap.index.slots.val[k]? = some x →
    heap.index.slots.val[k']? = some x → x.val ≠ 0 → k = k') ∧
  ∀ (i : Nat) (c : eval.heap.Cell), heap.cells.val[i]? = some c →
    ∃ h : Usize, eval.heap.hash_cell heap c = .ok h ∧
      ∃ (d : Nat) (x : Usize), d < heap.index.slots.val.length ∧
        heap.index.slots.val[(h.val + d) % heap.index.slots.val.length]? = some x ∧ x.val = i + 1 ∧
        ∀ d' < d, ∀ y : Usize,
          heap.index.slots.val[(h.val + d') % heap.index.slots.val.length]? = some y → y.val ≠ 0

/-- The value of a key in a table of the Rust (`KeyTable::get`): that of the entry of the key. -/
def keyGet (t : eval.table.KeyTable) (a b c : Nat) : Option Nat :=
  (t.entries.val.find? fun e => e.key.1.val == a && e.key.2.1.val == b && e.key.2.2.val == c).map
    (·.value.val)

/-- A table of the Rust is well formed: no key has two entries, and the index agrees with the
entries (as `IndexAgrees` for the heap): it has a slot and its slots are at least the entries (a
table whose slots are all full is well formed: `KeyTable::position` probes every slot at most once),
a slot holds none (0) or the index of an entry plus one, no index is in two slots, and every entry
is in the slot of the hash of its key (`hash_key`) or in a later one (cyclically), with no empty slot
between. -/
def WfKeyTable (t : eval.table.KeyTable) : Prop :=
  (t.entries.val.map fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)).Nodup ∧
  (0 < t.slots.val.length ∧ t.entries.val.length ≤ t.slots.val.length) ∧
  (∀ (k : Nat) (x : Usize), t.slots.val[k]? = some x → x.val ≤ t.entries.val.length) ∧
  (∀ (k k' : Nat) (x : Usize), t.slots.val[k]? = some x → t.slots.val[k']? = some x →
    x.val ≠ 0 → k = k') ∧
  ∀ (i : Nat) (e : eval.table.KeyEntry), t.entries.val[i]? = some e →
    ∃ h : Usize, eval.table.hash_key e.key = .ok h ∧
      ∃ (d : Nat) (x : Usize), d < t.slots.val.length ∧
        t.slots.val[(h.val + d) % t.slots.val.length]? = some x ∧ x.val = i + 1 ∧
        ∀ d' < d, ∀ y : Usize,
          t.slots.val[(h.val + d') % t.slots.val.length]? = some y → y.val ≠ 0

/-- The index of every table with keys agrees with the table: `lookup_of` is a well formed table
(`WfKeyTable`) that gives the id of every table cell the position in `lookups` of the index that
`keyed_index` makes of its rows and values (`lookup_out` finds a row through it, and `keyed_index`
reads only cells before the table cell); there are no more indexes, nor entries of `lookup_of`,
than cells, and every key of `lookup_of` is the id of a cell. -/
def LookupsAgree (heap : eval.heap.Heap) : Prop :=
  WfKeyTable heap.lookup_of ∧
  (heap.lookups.val.length ≤ heap.cells.val.length ∧
    heap.lookup_of.entries.val.length ≤ heap.cells.val.length ∧
    ∀ (i b c j : Nat), keyGet heap.lookup_of i b c = some j → i < heap.cells.val.length) ∧
  ∀ (i : Nat) (r v : eval.heap.Span), heap.cells.val[i]? = some (.Keyed r v) →
    ∃ (j : Nat) (L : eval.keyed.KeyedIndex) (rs : Slice eval.heap.Row) (vs : Slice Usize),
      keyGet heap.lookup_of i 0 0 = some j ∧ heap.lookups.val[j]? = some L ∧
      eval.heap.Heap.rows_of heap r = .ok rs ∧ eval.heap.Heap.ids_of heap v = .ok vs ∧
      eval.keyed.keyed_index heap rs vs = .ok L

/-- The lengths of the ranges of the array of words that a number holds: the limbs of a large
number. -/
def numberWordLens : eval.heap.Number → List Nat
  | .Large _ s _ => [s.len.val]
  | _ => []

/-- The lengths of the ranges of the array of dimensions that a measure holds. -/
def measDimLens : eval.heap.Measure → List Nat
  | .Dimension s => [s.len.val]
  | _ => []

/-- The lengths of the ranges of the array of ids that a requirement holds. -/
def reqIdLens : eval.heap.Req → List Nat
  | .InsideDomain _ s => [s.len.val]
  | .PrecisionEnough _ s => [s.len.val]
  | .Match s => [s.len.val]
  | .KeysDistinct s => [s.len.val]
  | .Stated _ s => [s.len.val]
  | _ => []

/-- The lengths of the ranges of the array of words that a requirement holds. -/
def reqWordLens : eval.heap.Req → List Nat
  | .ScalePositive _ _ x => numberWordLens x
  | _ => []

/-- The lengths of the ranges of the array of ids that a cell holds. -/
def idLens : eval.heap.Cell → List Nat
  | .List s => [s.len.val]
  | .Keyed _ v => [v.len.val]
  | .Violation s => [s.len.val]
  | .Source _ r => reqIdLens r
  | _ => []

/-- The lengths of the ranges of the array of words that a cell holds. -/
def wordLens : eval.heap.Cell → List Nat
  | .Num x => numberWordLens x
  | .Amount x _ => numberWordLens x
  | .Text s => [s.len.val]
  | .Source _ r => reqWordLens r
  | _ => []

/-- The lengths of the ranges of the array of dimensions that a cell holds. -/
def dimLens : eval.heap.Cell → List Nat
  | .Radical _ s | .Pair _ s => [s.len.val]
  | .Amount _ m => measDimLens m
  | _ => []

/-- The lengths of the ranges of the array of rows that a cell holds. -/
def rowLens : eval.heap.Cell → List Nat
  | .Keyed r _ => [r.len.val]
  | _ => []

/-- The lengths of the ranges of the array of arguments that a cell holds. -/
def argLens : eval.heap.Cell → List Nat
  | .Instance _ _ s => [s.len.val]
  | _ => []

/-- The lengths of the ranges of the array of enclosings that a cell holds. -/
def enclosingLens : eval.heap.Cell → List Nat
  | .Subject _ _ s => [s.len.val]
  | _ => []

/-- Every chunk of an array has at most `CHUNK = 65536` elements, or at most as many as a range
(`lens`) of a cell: `put` appends a range to the last chunk only when that stays within `CHUNK`,
and otherwise starts a chunk with the range alone. -/
def ChunksSized {α : Type} (chunks : List (alloc.vec.Vec α)) (cells : List eval.heap.Cell)
    (lens : eval.heap.Cell → List Nat) : Prop :=
  ∀ w ∈ chunks, w.val.length ≤ 65536 ∨ ∃ c ∈ cells, ∃ n ∈ lens c, w.val.length ≤ n

/-- The vectors of an index that `keyed_index` makes of `n` rows are no longer than the rows
need: at most one group, one link of a chain and one place of a range per row, every group at most
the rows, the first groups of the keys (`firsts`) and the places of the ranges (`place_index`) at
most one entry per row, and their indexes at most 16 slots or four times their entries
(`KeyTable::insert`). -/
def KeyedIndexSized (L : eval.keyed.KeyedIndex) (n : Nat) : Prop :=
  L.groups.val.length ≤ n ∧ (∀ g ∈ L.groups.val, g.val.length ≤ n) ∧ L.next.val.length ≤ n ∧
    L.places.val.length ≤ n ∧ L.firsts.entries.val.length ≤ n ∧
    L.firsts.slots.val.length ≤ max 16 (4 * L.firsts.entries.val.length) ∧
    L.place_index.entries.val.length ≤ n ∧
    L.place_index.slots.val.length ≤ max 16 (4 * L.place_index.entries.val.length)

/-- Every index of the tables with keys is that of a table cell of the heap, sized by the rows of
the table (`KeyedIndexSized`): `intern_table` pushes an index only for a new table cell. -/
def LookupsSized (heap : eval.heap.Heap) : Prop :=
  ∀ L ∈ heap.lookups.val, ∃ (i : Nat) (r v : eval.heap.Span),
    heap.cells.val[i]? = some (.Keyed r v) ∧ KeyedIndexSized L r.len.val

/-- The vectors of the heap are no longer than its contents need: the index has at most 16 slots
or four times as many as cells (`Heap::intern` doubles it when the cells would fill more than
half of it), the index of the tables with keys at most 16 or four times its entries
(`KeyTable::insert`), every index of a table with keys is sized by its rows (`LookupsSized`), and
every chunk of an array is sized (`ChunksSized`). -/
def HeapSized (heap : eval.heap.Heap) : Prop :=
  heap.index.slots.val.length ≤ max 16 (4 * heap.cells.val.length) ∧
    heap.lookup_of.slots.val.length ≤ max 16 (4 * heap.lookup_of.entries.val.length) ∧
    LookupsSized heap ∧
    ChunksSized heap.ids.val heap.cells.val idLens ∧
    ChunksSized heap.words.val heap.cells.val wordLens ∧
    ChunksSized heap.dims.val heap.cells.val dimLens ∧
    ChunksSized heap.rows.val heap.cells.val rowLens ∧
    ChunksSized heap.args.val heap.cells.val argLens ∧
    ChunksSized heap.enclosings.val heap.cells.val enclosingLens

/-- The heap is well formed, as the evaluating functions keep it: the empty key is the cell 0, a
cell holds ids of earlier cells, and no two ids stand for one path, value, thunk, instance, frame,
subject or source (the heap is hash-consed), the numbers of its cells are valid,
the expressions that they hold are nodes of the program (`CellInRange`), the index agrees with the
cells (`IndexAgrees`), the arrays have no more chunks than the heap has cells (`ChunksFew`),
no two cells have the same view, every table with keys has its index (`LookupsAgree`), and its
vectors are no longer than its contents need (`HeapSized`). -/
def WfHeap (nodes : List ir.program.Node) (heap : eval.heap.Heap) : Prop :=
  heap.cells.val[0]? = some .PathEnd ∧
    (∀ i c, heap.cells.val[i]? = some c → ∀ j ∈ cellParts heap c, j < i) ∧
    (∀ i j k, PathRep heap i k → PathRep heap j k → i = j) ∧
    (∀ i j v, ValueRep nodes heap i v → ValueRep nodes heap j v → i = j) ∧
    (∀ i j t, ThunkRep nodes heap i t → ThunkRep nodes heap j t → i = j) ∧
    (∀ i j I, InstanceRep nodes heap i I → InstanceRep nodes heap j I → i = j) ∧
    (∀ i j Φ, FrameRep nodes heap i Φ → FrameRep nodes heap j Φ → i = j) ∧
    (∀ i j s, SubjectRep nodes heap i s → SubjectRep nodes heap j s → i = j) ∧
    (∀ i j s, SourceRep nodes heap i s → SourceRep nodes heap j s → i = j) ∧
    (∀ i j ss, SourcesRep nodes heap i ss → SourcesRep nodes heap j ss → i = j) ∧
    (∀ (i : Nat) (c : eval.heap.Cell), heap.cells.val[i]? = some c → CellValid heap c) ∧
    (∀ (i : Nat) (c : eval.heap.Cell), heap.cells.val[i]? = some c →
      CellInRange heap nodes.length c) ∧
    IndexAgrees heap ∧ ChunksFew heap ∧
    (∀ (i j : Nat) (ci cj : eval.heap.Cell), heap.cells.val[i]? = some ci →
      heap.cells.val[j]? = some cj → eval.heap.view heap ci = eval.heap.view heap cj → i = j) ∧
    LookupsAgree heap ∧ HeapSized heap

/-- The ids of the table of a request that a value holds. -/
def reqValParts : eval.request.ReqVal → List Nat
  | .Range a b => [a.val, b.val]
  | .List v => ids v
  | _ => []

/-- The request is well formed: the parts of a value are earlier values, and the entries are paths
of the heap and values of the table. -/
def WfRequest (heap : eval.heap.Heap) (rq : eval.request.Request) : Prop :=
  (∀ i v, rq.values.val[i]? = some v → ∀ j ∈ reqValParts v, j < i) ∧
    ∀ e ∈ rq.entries.val, e.1.val < heap.cells.val.length ∧ e.2.val < rq.values.val.length

/-! ## The tables of the context -/

/-- A table of the Rust holds the function `f` of keys, and is well formed. -/
def KeyTableRep (t : eval.table.KeyTable) (f : Nat → Nat → Nat → Option Nat) : Prop :=
  WfKeyTable t ∧ ∀ a b c, keyGet t a b c = f a b c

/-- A function of keys of two parts, as one of keys of three whose last part is 0. -/
def onTwo (g : Nat → Nat → Option Nat) (a b c : Nat) : Option Nat :=
  if c = 0 then g a b else none

/-- The position of the first member of the definition `d` with the label `l`. -/
def memberAt (rp : ir.program.Program) (d l : Nat) : Option Nat :=
  rp.definitions.val[d]?.bind fun D => D.members.val.findIdx? (·.label.val == l)

/-- The position of the first table of the definition `d` of the measure `m`. -/
def measureTableAt (rp : ir.program.Program) (d m : Nat) : Option Nat :=
  rp.definitions.val[d]?.bind fun D => D.tables.val.findIdx? (·.measure.val == m)

/-- The position of the first row with the unit `u` of the table at the position `t` of the
definition `d`. -/
def unitRowAt (rp : ir.program.Program) (d t u : Nat) : Option Nat :=
  rp.definitions.val[d]?.bind fun D =>
    D.tables.val[t]?.bind fun T => T.rows.val.findIdx? (·.name.val == u)

/-- A node is `sizeOf m u`. -/
def isSizeOf (m u : Nat) : ir.program.Node → Bool
  | .SizeOf a b => a.val == m && b.val == u
  | _ => false

/-- The id of the first node `sizeOf m u` of the program. -/
def sizeOfAt (rp : ir.program.Program) (m u : Nat) : Option Nat :=
  rp.exprs.nodes.val.findIdx? (isSizeOf m u)

/-- The position of the first annotation of the member `l` of the definition `d`. -/
def memberAnnAt (ra : ir.annotations.Annotations) (d l : Nat) : Option Nat :=
  ra.members.val.findIdx? fun x => x.definition.val == d && x.label.val == l

/-- The position of the first rank of the unit `u` of the measure `m` of the definition `d`. -/
def unitRankAt (ra : ir.annotations.Annotations) (d m u : Nat) : Option Nat :=
  ra.unit_ranks.val.findIdx? fun x =>
    x.definition.val == d && x.measure.val == m && x.unit.val == u

/-- The ids that a node has outside the bodies of list operators (`parts_outside_bodies`): the
operand of a list operator with a body, and the parts of any other node. -/
def partsOutside : ir.program.Node → List Nat
  | .Given _ (some j) => [j.val]
  | .Project e _ _ _ => [e.val]
  | .Apply _ _ args => args.val.map (·.expr.val)
  | .Unit fs => fs.val.map (·.instance.val)
  | .Prim _ es => ids es
  | .Range a b => [a.val, b.val]
  | .Lower e => [e.val]
  | .Upper e => [e.val]
  | .Member a b => [a.val, b.val]
  | .And es => ids es
  | .Or es => ids es
  | .Choose d bs _ => d.val :: bs.val.flatMap fun b => [b.condition.val, b.value.val]
  | .Violate _ es _ => ids es
  | .List es _ => ids es
  | .Append a b => [a.val, b.val]
  | .Map l _ => [l.val]
  | .Filter l _ => [l.val]
  | .Sort l _ _ => [l.val]
  | .Find l _ => [l.val]
  | .Any l _ => [l.val]
  | .All l _ => [l.val]
  | .Sum l _ _ => [l.val]
  | .Product l _ => [l.val]
  | .Top a b => [a.val, b.val]
  | .First e => [e.val]
  | .Last e => [e.val]
  | .Unique e => [e.val]
  | .Index e => [e.val]
  | .Lookup t ks => t.val :: ids ks
  | _ => []

/-- The nodes that a node reaches through the parts outside the bodies of list operators. -/
inductive ReachesOutside (nodes : List ir.program.Node) : Nat → Nat → Prop where
  | refl (i : Nat) : ReachesOutside nodes i i
  | step {i j k : Nat} {n : ir.program.Node} (h : nodes[i]? = some n) (hj : j ∈ partsOutside n)
      (hr : ReachesOutside nodes j k) : ReachesOutside nodes i k

/-- The node `e` is an application with the name `n` that the node `root` reaches. -/
def ApplicationFrom (nodes : List ir.program.Node) (n root e : Nat) : Prop :=
  ReachesOutside nodes root e ∧
    ∃ (f n' : Usize) (args : alloc.vec.Vec ir.program.Argument),
      nodes[e]? = some (.Apply f n' args) ∧ n'.val = n

/-- The nodes that the node `i` reaches outside the bodies of list operators, in the order of a
search that takes a node before its parts and the parts in their order (`partsOutside`), a node
once for each way it is reached. The fuel bounds the depth; a part has a lower number than its node
(`WfExprs`), so `outsideOrder` gives the node `i` the fuel `i + 1`, which reaches every node. -/
def outsideOrderF (nodes : List ir.program.Node) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, i => i :: match nodes[i]? with
    | some n => (partsOutside n).flatMap (outsideOrderF nodes fuel)
    | none => []

/-- The nodes that the node `i` reaches outside bodies, in the order of the search
(`outsideOrderF`). -/
def outsideOrder (nodes : List ir.program.Node) (i : Nat) : List Nat := outsideOrderF nodes (i + 1) i

/-- Whether the node `e` is an application with the name `n`. -/
def isApplicationNamed (nodes : List ir.program.Node) (n e : Nat) : Bool :=
  match nodes[e]? with
  | some (.Apply _ n' _) => n'.val == n
  | _ => false

/-- The roots of a definition, in the order of the search for its applications: the expressions of
its members, each with its label, then the sizes of the units of its tables, with none. -/
def defRoots (D : ir.program.Definition) : List (Option Usize × Usize) :=
  D.members.val.map (fun m => (some m.label, m.expr)) ++
    D.tables.val.flatMap fun t => t.rows.val.map fun r => (none, r.size)

/-- The table of applications agrees with the program (Lean `Program.application`): the application
with the name `n` in the definition `d` is reached from the first root of `d` that reaches an
application with that name, is the first application with that name in the order of the search from
that root (`outsideOrder`), and has the label of that root; there is none when no root of `d`
reaches one. -/
def ApplicationsRep (rp : ir.program.Program) (t : eval.context.Tables) : Prop :=
  WfKeyTable t.application_of ∧ ∀ d n c,
    match keyGet t.application_of d n c with
    | some k => c = 0 ∧ ∃ (D : ir.program.Definition) (a : eval.context.Application) (i : Nat)
        (r : Option Usize × Usize), rp.definitions.val[d]? = some D ∧
        t.applications.val[k]? = some a ∧ (defRoots D)[i]? = some r ∧ a.owner = r.1 ∧
        ApplicationFrom rp.exprs.nodes.val n r.2.val a.expr.val ∧
        (∀ (j : Nat) (r' : Option Usize × Usize), j < i → (defRoots D)[j]? = some r' →
          ∀ e, ¬ ApplicationFrom rp.exprs.nodes.val n r'.2.val e) ∧
        (outsideOrder rp.exprs.nodes.val r.2.val).find? (isApplicationNamed rp.exprs.nodes.val n) =
          some a.expr.val
    | none => c = 0 → ∀ D, rp.definitions.val[d]? = some D → ∀ r ∈ defRoots D,
        ∀ e, ¬ ApplicationFrom rp.exprs.nodes.val n r.2.val e

/-- The tables of a context agree with its program and annotations: each gives the first match of
the search it stands for (`Ctx::member_index`, `size_row`, `size_of_expr`, `application`,
`member_rank`, `unit_rank`). -/
def TablesRep (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (t : eval.context.Tables) : Prop :=
  KeyTableRep t.members (onTwo (memberAt rp)) ∧
  KeyTableRep t.measure_tables (onTwo (measureTableAt rp)) ∧
  KeyTableRep t.unit_rows (unitRowAt rp) ∧
  KeyTableRep t.size_of (onTwo (sizeOfAt rp)) ∧
  ApplicationsRep rp t ∧
  KeyTableRep t.member_anns (onTwo (memberAnnAt ra)) ∧
  KeyTableRep t.unit_ranks (unitRankAt ra)

/-- A context of the Rust and its heap are well formed, and the tables of the context agree with
its program and annotations. -/
def WfCtx (ctx : eval.context.Ctx) (heap : eval.heap.Heap) : Prop :=
  WfProgram ctx.program ∧ WfAnnotations ctx.annotations ∧
    WfHeap ctx.program.exprs.nodes.val heap ∧ WfRequest heap ctx.request ∧
    TablesRep ctx.program ctx.annotations ctx.tables

end Lemma.Link
