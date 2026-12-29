module
public import Specification.Link.Heap
public import Specification.Ir.QueryAbs
public import Specification.Link.Query

/-! The data of the query of the Rust (`engine/src/core/eval/query/table.rs`, `machine.rs`) as the Lean
models of `QueryAbs.lean`. The nodes are those of the table of the
program of the context, `ctx.program.exprs.nodes.val`. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The key table covers the indexed ids and no other keys. -/
def IdIndex (t : eval.table.KeyTable) (xs : List Nat) : Prop :=
  WfKeyTable t ∧ ∀ a b c, keyGet t a b c ≠ none ↔ (a ∈ xs ∧ b = 0 ∧ c = 0)

/-- Small sets are searched in encounter order. The first insertion beyond
eight entries builds a complete index before publishing the new id. -/
def IdSetRep (s : eval.query.table.IdSet) (xs : List Nat) : Prop :=
  s.items.val.map (·.val) = xs ∧ xs.Nodup ∧
  if xs.length ≤ 8 then s.index.entries.val = [] ∧ s.index.slots.val = []
  else IdIndex s.index xs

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

/-- The places that a way reads, by their ids in the table of places (`Ways::places`): its own,
and those of the ways before it. -/
inductive WayReads (ws : eval.query.ways.Ways) : Nat → Nat → Prop where
  | own {k i : Nat} {wy : eval.query.ways.Way} (hk : ws.ways.val[k]? = some wy)
      (hi : i ∈ wy.own.items.val.map (·.val)) : WayReads ws k i
  | before {k j i : Nat} {wy : eval.query.ways.Way} (hk : ws.ways.val[k]? = some wy)
      (hj : j ∈ wy.before.items.val.map (·.val)) (h : WayReads ws j i) : WayReads ws k i

/-- The ways are well formed for a table of `n` places: the own places of each are ids of the table,
and the ways before it come before it (`Ways::add`). -/
def WaysWf (ws : eval.query.ways.Ways) (n : Nat) : Prop :=
  ∀ k (wy : eval.query.ways.Way), ws.ways.val[k]? = some wy →
    (∃ xs, IdSetRep wy.own xs ∧ ∀ i ∈ xs, i < n) ∧ ∃ ys, IdSetRep wy.before ys ∧ ∀ j ∈ ys, j < k

/-- A record of the Rust is the Lean record: its rep, the cells of its elements, and the places of
its families and of its reads by their ids in the table of places `ps`. Its reads are its own and
those along its ways (`World::reads_of`), so they are a set: what stands for them is which places
they hold. -/
def RecordRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ps : List Place)
    (ws : eval.query.ways.Ways) (r : eval.query.table.Record) (a : ARec) : Prop :=
  RepRep nodes heap r.rep a.rep ∧
  (∃ ts, IdSetRep r.elems ts ∧ List.Forall₂ (fun i t => ThunkRep nodes heap i t) ts a.elems) ∧
  (∃ fs, IdSetRep r.families fs ∧ List.Forall₂ (fun i π => ps[i]? = some π) fs a.families) ∧
  (∃ rs ys, IdSetRep r.reads rs ∧ IdSetRep r.ways ys ∧ (∀ i ∈ rs, i < ps.length) ∧
    ∀ π, π ∈ a.reads ↔ ∃ i, ps[i]? = some π ∧ (i ∈ rs ∨ ∃ k ∈ ys, WayReads ws k i)) ∧
  r.global = a.global

/-- A set of keys of `required`: every key, or the keys that the path ids of a set stand for. -/
inductive KeySetRep (heap : eval.heap.Heap) : eval.query.machine.KeySet → (Key → Prop) → Prop where
  | all : KeySetRep heap .All (fun _ => True)
  | keys {s : eval.query.table.IdSet} {xs : List Nat} (hs : IdSetRep s xs)
      (hk : ∀ i ∈ xs, ∃ k, PathRep heap i k) :
      KeySetRep heap (.Keys s) (fun k => ∃ i ∈ xs, PathRep heap i k)

/-! ## Key graphs

A Rust key graph stands for the Lean key graph of its numbers (`decodeGraph`) when its edges and
ends are between its nodes. The graph of a builder (`GraphBuilder`) is that of its nodes, its edges
with their parts, and its ends (`builderGraph`). -/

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

end Lemma.Link
