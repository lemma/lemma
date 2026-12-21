module
public import Specification.Ir.Roots
public import Specification.Ir.IndexStorage
public import Specification.Ir.VectorGrowth
public import Specification.Ir.Evidence

@[expose] public section

namespace Lemma.Ir.Execution

/-- The first index after the first n roots. Repeated declaration labels and
unit names keep their own positions in declaration order. -/
noncomputable def rootOffset (rs : List (Option Nat × Expr × Ann)) (n : Nat) : Nat :=
  ((rs.take n).flatMap fun r => Expr.occ r.2.2 r.2.1).length

/-- A completed directory records the exclusive end of every root. -/
def RootEnds (rs : List (Option Nat × Expr × Ann)) (ends : List Nat) : Prop :=
  ends.length = rs.length ∧ ∀ i, i < rs.length → ends[i]? = some (rootOffset rs (i + 1))

/-- Each definition keeps one output vector. Each root starts a new stack.
The allocation policy can vary between roots and between definitions. -/
structure WalkGrowth where
  output : Growth
  stack : Nat → Growth

/-- A visit appends the current occurrence, pops the stack and pushes its
children. Only children beyond the stack's previous high water mark need
new slots. Missing annotations truncate the children as in the language. -/
def WalkGrowth.visits (g : WalkGrowth) (stride root : Nat) :
    Nat → Nat → Nat → List (Expr × Bool × Ann) → List Event
  | _, _, _, [] => []
  | written, top, high, (e,b,a) :: tail =>
    let next := top - 1 + (Expr.children b a e).length
    g.output.push stride written ++
      (g.stack root).writes stride high (next - high) ++
      g.visits stride root (written + 1) next (max high next) tail

noncomputable def WalkGrowth.roots (g : WalkGrowth) (stride : Nat) :
    Nat → Nat → List (Option Nat × Expr × Ann) → List Event
  | _, _, [] => []
  | index, written, (_,e,a) :: tail =>
    let items := Expr.occ a e
    (g.stack index).push stride 0 ++
      g.visits stride index written 1 1 items ++
      g.roots stride (index + 1) (written + items.length) tail

structure CollectionGrowth where
  row : Nat → WalkGrowth

/-- The name index lives only during the check of one definition. A
singleton cannot repeat a name, so it needs no index. -/
def nameEvents (count word entry : Nat) : List Event :=
  if count < 2 then [] else indexEvents count word entry

/-- Allocations made in definition order. Each definition starts with its
roots and then appends to one output vector across all its walks. -/
noncomputable def CollectionGrowth.definitions (g : CollectionGrowth) (A : Annotations)
    (root stride word entry : Nat) : Nat → List Definition → List Event
  | _, [] => []
  | i, d :: ds =>
    let rs := d.rootsOf A i
    freshEvents rs.length root ++ (g.row i).roots stride 0 0 rs ++
      nameEvents (d.names A i).length word entry ++
      g.definitions A root stride word entry (i + 1) ds

/-- A capacity observation concerns a particular insertion at a particular
point in the grant history. Writes into an existing stack slot have no
observation. -/
abbrev Occurrences := List (Expr × Bool × Ann)

/-- The output and pending stack are distinct even at the same grant prefix
with the same represented elements. True selects the pending stack. -/
abbrev Observation := Bool → Growth → List Event → Nat → Occurrences → Prop

def Growth.observedWrites (g : Growth) (atWrite : Observation) (stride : Nat)
    (contents : Occurrences) : List Event → Nat → Nat → Prop
  | _, _, 0 => True
  | prior, start, n + 1 =>
    atWrite true g prior start (contents.take start) ∧
      g.observedWrites atWrite stride contents (prior ++ g.push stride start) (start + 1) n

def WalkGrowth.observedVisits (g : WalkGrowth) (atWrite : Observation) (stride root : Nat) :
    List Event → Occurrences → Occurrences → Nat → Nat → Nat → Occurrences → Prop
  | _, _, _, _, _, _, [] => True
  | prior, out, stack, written, top, high, (e,b,a) :: tail =>
    let next := top - 1 + (Expr.children b a e).length
    let after := prior ++ g.output.push stride written
    let pending := stack.dropLast ++ ((Expr.children b a e).map fun c => (c.1, c.2.2, c.2.1)).reverse
    atWrite false g.output prior written out ∧
      (g.stack root).observedWrites atWrite stride pending after high (next - high) ∧
      g.observedVisits atWrite stride root
        (after ++ (g.stack root).writes stride high (next - high))
        (out ++ [(e,b,a)]) pending (written + 1) next (max high next) tail

def WalkGrowth.observedRoots (g : WalkGrowth) (atWrite : Observation) (stride : Nat) :
    List Event → Nat → Occurrences → List (Option Nat × Expr × Ann) → Prop
  | _, _, _, [] => True
  | prior, index, out, (_,e,a) :: tail =>
    let items := Expr.occ a e
    let after := prior ++ (g.stack index).push stride 0
    atWrite true (g.stack index) prior 0 [] ∧
      g.observedVisits atWrite stride index after out [(e,false,a)] out.length 1 1 items ∧
      g.observedRoots atWrite stride (after ++ g.visits stride index out.length 1 1 items)
        (index + 1) (out ++ items) tail

noncomputable def CollectionGrowth.observed (g : CollectionGrowth) (atWrite : Observation)
    (A : Annotations) (root stride word entry : Nat) : List Event → Nat → List Definition → Prop
  | _, _, [] => True
  | prior, i, d :: ds =>
    let rs := d.rootsOf A i
    let after := prior ++ freshEvents rs.length root
    (g.row i).observedRoots atWrite stride after 0 [] rs ∧
      g.observed atWrite A root stride word entry
        (after ++ (g.row i).roots stride 0 0 rs ++ nameEvents (d.names A i).length word entry)
        (i + 1) ds

end Lemma.Ir.Execution
