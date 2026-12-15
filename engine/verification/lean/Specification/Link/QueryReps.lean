module
public import Specification.Link.Heap
public import Specification.Ir.QueryAbs
public import Specification.Link.Query

/-! The data of the query of the Rust (`engine/src/core/eval/query/table.rs`, `machine.rs`) as the Lean
models of `QueryAbs.lean` (design q5, proof plan 1.3). The nodes are those of the table of the
program of the context, `ctx.program.exprs.nodes.val`. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- A set of ids: its items, in order, each once, and an index that finds each. -/
def IdSetRep (s : eval.query.table.IdSet) (xs : List Nat) : Prop :=
  s.items.val.map (·.val) = xs ∧ xs.Nodup ∧ WfKeyTable s.index ∧
    ∀ a b c, keyGet s.index a b c ≠ none ↔ (a ∈ xs ∧ b = 0 ∧ c = 0)

/-- The parts of a rep: the cells of its list values, of its instances and of its other values. -/
def PartsRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (p : eval.query.table.Parts)
    (q : AParts) : Prop :=
  (∃ ls, IdSetRep p.lists ls ∧ List.Forall₂ (fun i v => ValueRep nodes heap i v) ls q.lists) ∧
  (∃ is, IdSetRep p.insts is ∧
    List.Forall₂ (fun i j => ValueRep nodes heap i (.inst j)) is q.insts) ∧
  (∃ os, IdSetRep p.other os ∧ List.Forall₂ (fun i v => ValueRep nodes heap i v) os q.other)

/-- A rep of the Rust is the rep of its parts, or of the value of its cell. -/
def RepRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    eval.query.table.Rep → ARep → Prop
  | .Top p, .top q => PartsRep nodes heap p q
  | .Single v, .single r => ValueRep nodes heap v.val r
  | .Plain f p, .plain g q => f = g ∧ PartsRep nodes heap p q
  | _, _ => False

/-- The places of the table, by id: each once, a record for each, and an index that finds each and
finds only them. -/
def PlaceTableRep (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (t : eval.query.table.PlaceTable) (ps : List Place) : Prop :=
  List.Forall₂ (PlaceRep nodes heap) t.places.val ps ∧ ps.Nodup ∧
    t.records.val.length = ps.length ∧ WfKeyTable t.index ∧
    (∀ i (p : eval.outcome.Place), t.places.val[i]? = some p →
      keyGet t.index p.frame.val p.expr.val 0 = some i) ∧
    ∀ a b c i, keyGet t.index a b c = some i → c = 0 ∧
      ∃ p : eval.outcome.Place, t.places.val[i]? = some p ∧ p.frame.val = a ∧ p.expr.val = b

/-- A record of the Rust is the Lean record: its rep, the cells of its elements, and the places of
its families and of its reads by their ids in the table of places `ps`. -/
def RecordRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ps : List Place)
    (r : eval.query.table.Record) (a : ARec) : Prop :=
  RepRep nodes heap r.rep a.rep ∧
  (∃ ts, IdSetRep r.elems ts ∧ List.Forall₂ (fun i t => ThunkRep nodes heap i t) ts a.elems) ∧
  (∃ fs, IdSetRep r.families fs ∧ List.Forall₂ (fun i π => ps[i]? = some π) fs a.families) ∧
  (∃ rs, IdSetRep r.reads rs ∧ List.Forall₂ (fun i π => ps[i]? = some π) rs a.reads) ∧
  r.global = a.global

/-- The cell `i` nests at most `n` deep (`DepthLE`), as the value, thunk, instance or frame that it
stands for. -/
def CellDepthLE (nodes : List ir.program.Node) (heap : eval.heap.Heap) (i n : Nat) : Prop :=
  (∃ v, ValueRep nodes heap i v ∧ Value.DepthLE n v) ∨
  (∃ t, ThunkRep nodes heap i t ∧ Thunk.DepthLE n t) ∨
  (∃ I, InstanceRep nodes heap i I ∧ Instance.DepthLE n I) ∨
  (∃ Φ, FrameRep nodes heap i Φ ∧ Frame.DepthLE n Φ)

/-- A cell that stands for no value, thunk, instance or frame, and so has no depth: a cell of a
path, a subject, a source or a violation. -/
def NoDepthCell : eval.heap.Cell → Prop
  | .PathEnd => True
  | .PathPush _ _ => True
  | .Subject _ _ _ => True
  | .Source _ _ => True
  | .Violation _ => True
  | _ => False

/-- The table of depths (`DepthTable`) holds the depths it has made: an entry `some n` of a cell
is the least `n` with which the cell nests at most `n` deep (`CellDepthLE`), so the cell stands for
a value, a thunk, an instance or a frame. An entry `none` says nothing: the table has not made that
depth. -/
def DepthRep (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (d : eval.query.table.DepthTable) : Prop :=
  ∀ (i : Nat) (n : Usize), d.depths.val[i]? = some (some n) →
    CellDepthLE nodes heap i n.val ∧ ∀ m, CellDepthLE nodes heap i m → n.val ≤ m

/-- A set of keys of `must`: every key, or the keys that the path ids of a set stand for. -/
inductive KeySetRep (heap : eval.heap.Heap) : eval.query.machine.KeySet → (Key → Prop) → Prop where
  | all : KeySetRep heap .All (fun _ => True)
  | keys {s : eval.query.table.IdSet} {xs : List Nat} (hs : IdSetRep s xs)
      (hk : ∀ i ∈ xs, ∃ k, PathRep heap i k) :
      KeySetRep heap (.Keys s) (fun k => ∃ i ∈ xs, PathRep heap i k)

/-! ## Key graphs (part C5)

A Rust key graph stands for the Lean key graph of its numbers (`decodeGraph`) when its edges and
ends are between its nodes. A builder (`GraphBuilder`) stands for what it has been given (`Built`):
runs of parts from a node to a node (an edge is a run of one part, a chain the parts of its key) and
the nodes where a key may end. The nodes of the keys of the kind `NODE_SUFFIX` (0) are the nodes of
suffixes of chains: each has exactly one edge out, to a lower node, and is no end; a run of the
graph of a builder is an edge from a node that is not of a suffix, then edges through nodes of
suffixes. The runs of the graph of a builder are exactly the runs it has been given. -/

/-- A Rust key graph is well formed: its edges and its ends are between its nodes. -/
def GraphWf (g : eval.query.graph.KeyGraph) : Prop :=
  (∀ e ∈ g.edges.val, e.1.val < g.nodes.val ∧ e.2.2.val < g.nodes.val) ∧
    ∀ n ∈ g.ends.val, n.val < g.nodes.val

/-- A Rust key graph stands for a Lean key graph: it is well formed and the Lean graph is that of
its numbers. -/
def GraphRep (g : eval.query.graph.KeyGraph) (G : KeyGraph) : Prop :=
  GraphWf g ∧ decodeGraph g = G

/-- The numbers by which a builder finds a part of a key graph (`pat_key`). -/
def patKey : eval.query.graph.SegPat → Nat × Nat × Nat
  | .Label l => (0, l.val, 0)
  | .Application n => (1, n.val, 0)
  | .Positions lo hi => (2, lo.val, hi.val)
  | .AnyPosition => (3, 0, 0)

/-- The Lean key graph of a builder: its nodes, its edges with their parts by their positions in
`pats`, and its ends. -/
def builderGraph (b : eval.query.graph.GraphBuilder) : KeyGraph where
  nodes := b.nodes.val
  edges := b.edges.val.filterMap fun e =>
    (b.pats.val[e.2.1.val]?).map fun p => (e.1.val, decodeSegPat p, e.2.2.val)
  ends := b.ends.items.val.map (·.val)

/-- A node of a builder is the node of a suffix of a chain (`chain_to`): the node of a key of the
kind `NODE_SUFFIX`. -/
def IsSuffix (b : eval.query.graph.GraphBuilder) (n : Nat) : Prop :=
  ∃ a c, keyGet b.keys 0 a c = some n

/-- The parts spelled from a node through nodes of `S`, one edge each, to the first node not of
`S`. -/
inductive SuffixPath (g : KeyGraph) (S : Nat → Prop) : Nat → List SegPat → Nat → Prop where
  | stop {z : Nat} (h : ¬ S z) : SuffixPath g S z [] z
  | step {y y' z : Nat} {p : SegPat} {ps : List SegPat} (hs : S y) (he : (y, p, y') ∈ g.edges)
      (hr : SuffixPath g S y' ps z) : SuffixPath g S y (p :: ps) z

/-- A run of a graph from a node: an edge, then the nodes of `S` after it, to the first node not
of `S`. -/
def Run (g : KeyGraph) (S : Nat → Prop) (x : Nat) (ps : List SegPat) (z : Nat) : Prop :=
  ∃ p y ps', (x, p, y) ∈ g.edges ∧ SuffixPath g S y ps' z ∧ ps = p :: ps'

/-- What a builder has been given: runs of parts from a node to a node, and the nodes where a key
may end. -/
structure Built where
  runs : List (Nat × List SegPat × Nat)
  ends : List Nat

/-- The keys spelled from a node of what a builder has been given: none at an end, or the parts of
a run and a key from its end. -/
inductive Built.From (A : Built) : Nat → Key → Prop where
  | stop {n : Nat} (h : n ∈ A.ends) : A.From n []
  | run {n m : Nat} {ps : List SegPat} {a k : Key} (h : (n, ps, m) ∈ A.runs)
      (ha : List.Forall₂ SegPat.Spells ps a) (hk : A.From m k) : A.From n (a ++ k)

/-- The keys that what a builder has been given spells: from the start `0`. -/
def Built.Spells (A : Built) (k : Key) : Prop := A.From 0 k

/-- A builder stands for what it has been given: its tables are well formed and find exactly its
parts, its edges and its nodes of keys; its edges and ends are between its nodes; the node of a key
of the kind `NODE_SUFFIX` `(0, a, c)` is above `a`, no end, and has exactly the edge to `a` that
spells the part `c`; the node of a key of another kind and the start are not of a suffix; and the
runs of its graph from the nodes not of a suffix are exactly the runs it has been given. -/
structure BuilderRep (b : eval.query.graph.GraphBuilder) (A : Built) : Prop where
  start : 0 < b.nodes.val ∧ ¬ IsSuffix b 0
  keys : WfKeyTable b.keys
  keys_lt : ∀ a c d n, keyGet b.keys a c d = some n → n < b.nodes.val
  keys_apart : ∀ a c d n, keyGet b.keys a c d = some n → a ≠ 0 → ¬ IsSuffix b n
  suffix : ∀ a c n, keyGet b.keys 0 a c = some n → a < n ∧ n ∉ A.ends ∧
    ∃ p, b.pats.val[c]? = some p ∧
      ∀ q y, (n, q, y) ∈ (builderGraph b).edges ↔ q = decodeSegPat p ∧ y = a
  pat_index : WfKeyTable b.pat_index
  pats_find : ∀ i p, b.pats.val[i]? = some p →
    keyGet b.pat_index (patKey p).1 (patKey p).2.1 (patKey p).2.2 = some i
  pats_index : ∀ a c d i, keyGet b.pat_index a c d = some i →
    ∃ p, b.pats.val[i]? = some p ∧ patKey p = (a, c, d)
  edge_index : WfKeyTable b.edge_index
  edges_find : ∀ a i c, keyGet b.edge_index a i c ≠ none ↔
    ∃ e ∈ b.edges.val, e.1.val = a ∧ e.2.1.val = i ∧ e.2.2.val = c
  edges_lt : ∀ e ∈ b.edges.val,
    e.1.val < b.nodes.val ∧ e.2.1.val < b.pats.val.length ∧ e.2.2.val < b.nodes.val
  ends : IdSetRep b.ends A.ends
  ends_lt : ∀ n ∈ A.ends, n < b.nodes.val
  runs_lt : ∀ r ∈ A.runs, r.1 < b.nodes.val ∧ r.2.2 < b.nodes.val ∧ ¬ IsSuffix b r.1 ∧
    ¬ IsSuffix b r.2.2
  runs : ∀ x, ¬ IsSuffix b x → ∀ ps z,
    Run (builderGraph b) (IsSuffix b) x ps z ↔ (x, ps, z) ∈ A.runs

end Lemma.Link
