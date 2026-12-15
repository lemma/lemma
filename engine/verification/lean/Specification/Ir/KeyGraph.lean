module
public import Specification.Ir.Values

/-! Key graphs: finite graphs whose paths from the start spell keys of requests. `query` gives the
keys that the answer for a place may still need and those it knows as key graphs (`KeyGraphs`,
`Query.lean`). A key with the position `0` of the world (`Key.Matches`) is the chain of its parts
(`KeyGraph.chain`), so a key graph stands for every set of keys that a list of such keys stands
for. -/

@[expose] public section

namespace Lemma.Ir

/-- A part of a key that an edge of a key graph spells: a label, an application, a position in
`[lo, hi]` (both at least 1), or every position of at least 1. -/
inductive SegPat where
  | label (l : Nat)
  | application (n : Nat)
  | positions (lo hi : Nat)
  | anyPosition

/-- The parts of keys that a part of a key graph spells. -/
def SegPat.Spells : SegPat → Segment → Prop
  | .label l, s => s = .label l
  | .application n, s => s = .application n
  | .positions lo hi, s => ∃ j, s = .position j ∧ 1 ≤ lo ∧ lo ≤ j ∧ j ≤ hi
  | .anyPosition, s => ∃ j, s = .position j ∧ 1 ≤ j

/-- A key graph: nodes `0 .. nodes - 1`, the start `0`, edges each spelling one part of a key, and
the nodes where a key may end. -/
structure KeyGraph where
  nodes : Nat
  edges : List (Nat × SegPat × Nat)
  ends : List Nat

/-- The keys spelled from a node: none at an end, or a part along an edge and a key from its end. -/
inductive KeyGraph.From (g : KeyGraph) : Nat → Key → Prop where
  | stop {n : Nat} (h : n ∈ g.ends) : g.From n []
  | edge {n m : Nat} {p : SegPat} {s : Segment} {k : Key} (he : (n, p, m) ∈ g.edges)
      (hs : p.Spells s) (hk : g.From m k) : g.From n (s :: k)

/-- The keys that a key graph spells: from the start. -/
def KeyGraph.Spells (g : KeyGraph) (k : Key) : Prop := g.From 0 k

/-- The size of a key graph: its nodes and its edges. -/
def KeyGraph.size (g : KeyGraph) : Nat := g.nodes + g.edges.length

/-- The part of a key graph that a part of a key of the world spells: the position `0` every
position of at least 1, a position of at least 1 itself, and a label or an application itself. -/
def SegPat.ofSegment : Segment → SegPat
  | .label l => .label l
  | .application n => .application n
  | .position 0 => .anyPosition
  | .position (j + 1) => .positions (j + 1) (j + 1)

/-- The chain of a key of the world: nodes `0 .. κ.length`, an edge from each node to the next that
spells its part, and the end at the last node. -/
def KeyGraph.chain (κ : Key) : KeyGraph where
  nodes := κ.length + 1
  edges := κ.zipIdx.map fun p => (p.2, SegPat.ofSegment p.1, p.2 + 1)
  ends := [κ.length]

end Lemma.Ir
