module
public import Specification.Ir.Typing

/-! The parts of an expression, and the evidence given with a program: the ranking and the lengths.

The evidence is a tree of annotations for every expression, of the shape of the expression: a rank,
a layer and a length for every part. It is no part of the program, and checking it is what makes
a program accepted. -/

@[expose] public section

namespace Lemma.Ir

/-! ## The parts of an expression -/

/-- The immediate parts of an expression, in a fixed order: a list operator has its operand and then
its body. -/
def Expr.parts : Expr → List Expr
  | .given _ fb => fb.toList
  | .project e .. => [e]
  | .apply _ _ args => args.map (·.2)
  | .unit fs => fs.map (·.1)
  | .prim _ es => es
  | .violate _ es _ => es
  | .range lo hi => [lo, hi]
  | .lower e => [e]
  | .upper e => [e]
  | .member x r => [x, r]
  | .and es => es
  | .or es => es
  | .choose d bs _ => d :: bs.flatMap fun b => [b.1, b.2]
  | .list es _ => es
  | .append a b => [a, b]
  | .map l b => [l, b]
  | .filter l c => [l, c]
  | .sort l k _ => [l, k]
  | .find l c => [l, c]
  | .any l c => [l, c]
  | .all l c => [l, c]
  | .sum l b _ => [l, b]
  | .product l b => [l, b]
  | .top l c => [l, c]
  | .first l => [l]
  | .last l => [l]
  | .unique l => [l]
  | .index l => [l]
  | .lookup t ks => t :: ks
  | _ => []

/-- The operands of an expression that `TooLarge` limits: the branches of a `choose`, the operands of any
other expression (its parts). -/
def Expr.operandCount : Expr → Nat
  | .choose _ bs _ => bs.length
  | e => e.parts.length

/-- A list operator with a body: its list operand and its body, in which a binder stands for an
element. -/
def Expr.bodyOp? : Expr → Option (Expr × Expr)
  | .map l b => some (l, b)
  | .filter l b => some (l, b)
  | .sort l b _ => some (l, b)
  | .find l b => some (l, b)
  | .any l b => some (l, b)
  | .all l b => some (l, b)
  | .sum l b _ => some (l, b)
  | .product l b => some (l, b)
  | _ => none

/-! ## Annotations -/

/-- An expression is below another: of a lower rank, or of an equal rank and a lower layer. -/
def Ann.Below (a b : Ann) : Prop :=
  a.rank < b.rank ∨ (a.rank = b.rank ∧ a.layer < b.layer)

/-- The evidence is of the shape of the expression: a tree of the same shape. -/
inductive Ann.Fits : Ann → Expr → Prop where
  | node {a : Ann} {e : Expr} (hl : a.parts.length = e.parts.length)
      (h : ∀ p ∈ a.parts.zip e.parts, Ann.Fits p.1 p.2) : Ann.Fits a e

/-! ## Occurrences -/

/-- The parts of an expression with their evidence, the number of frames of the scope each is in,
and whether it is in the body of a list operator. A body has as many frames as the operand has
elements in all the frames of the scope around it together, its total, and one more for each frame
of that scope: a body over a list that is not known yet is read at a position of its own. -/
def Expr.children (F : Nat) (b : Bool) (a : Ann) (e : Expr) : List (Expr × Ann × Nat × Bool) :=
  match e.bodyOp? with
  | some _ =>
    match e.parts, a.parts with
    | [l, body], [al, ab] => [(l, al, F, b), (body, ab, al.total + F, true)]
    | ps, as => (ps.zip as).map fun p => (p.1, p.2, F, b)
  | none => (e.parts.zip a.parts).map fun p => (p.1, p.2, F, b)

/-- Every occurrence of an expression and of its parts, with the number of frames it has, whether it
is in the body of a list operator, and its evidence. The fuel is the size of the expression. -/
def Expr.occFuel : Nat → Nat → Bool → Ann → Expr → List (Expr × Nat × Bool × Ann)
  | 0, _, _, _, _ => []
  | fuel + 1, F, b, a, e =>
    (e, F, b, a) :: (Expr.children F b a e).flatMap fun c =>
      Expr.occFuel fuel c.2.2.1 c.2.2.2 c.2.1 c.1

noncomputable def Expr.occ (F : Nat) (a : Ann) (e : Expr) : List (Expr × Nat × Bool × Ann) :=
  Expr.occFuel (SizeOf.sizeOf e + 1) F false a e

end Lemma.Ir
