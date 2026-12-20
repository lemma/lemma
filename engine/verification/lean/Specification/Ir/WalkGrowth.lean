module
public import Specification.Ir.Roots
public import Specification.Ir.VectorGrowth
public import Specification.Ir.Evidence

@[expose] public section

namespace Lemma.Ir.Execution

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

/-- Allocations made in definition order. Each definition starts with its
roots and then appends to one output vector across all its walks. -/
noncomputable def WalkGrowth.definitions (g : WalkGrowth) (A : Annotations)
    (root stride : Nat) : Nat → List Definition → List Event
  | _, [] => []
  | i, d :: ds =>
    let rs := d.rootsOf A i
    freshEvents rs.length root ++ g.roots stride 0 0 rs ++
      g.definitions A root stride (i + 1) ds

end Lemma.Ir.Execution
