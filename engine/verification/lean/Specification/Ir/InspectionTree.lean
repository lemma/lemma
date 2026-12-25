module
public import Specification.Ir.InspectionRequired

@[expose] public section

namespace Lemma.Ir

/-- Scalar expressions whose missing inputs propagate to inspection.
A primitive need not succeed on supplied operands. A stated violation
can itself have arguments and an inspection can inspect a probe.
Shared references may occur any number of times in the input list. -/
inductive InspectionTree (D : Definition) : Expr → List Nat → Prop where
  | literal (q : ℚ) : InspectionTree D (.number q) []
  | input {l m} (member : D.member l = some m) (data : m.expr = .given l none)
      (scalar : m.ty = .elem .boolean ∨ m.ty = .elem .number) :
      InspectionTree D (.given l none) [l]
  | reference {l m uses} (member : D.member l = some m)
      (child : InspectionTree D m.expr uses) : InspectionTree D (.name l) uses
  | primitive {op args} {parts : Expr → List Nat}
      (children : ∀ a ∈ args, InspectionTree D a (parts a)) :
      InspectionTree D (.prim op args) (args.flatMap parts)
  | stated {goal args ty} {parts : Expr → List Nat}
      (children : ∀ a ∈ args, InspectionTree D a (parts a)) :
      InspectionTree D (.violate goal args ty) (args.flatMap parts)
  | probe {expr uses} (child : InspectionTree D expr uses) :
      InspectionTree D (.isVeto expr) uses

end Lemma.Ir
