module
public import Specification.Ir.QuerySplit
public import Specification.Ir.ViableDemand

@[expose] public section

namespace Lemma.Ir

/-- Blockage under a single fixed guard result. Only the initial
impossibility predicate depends on the receiver analysis. A veto
inspection has no structural rule here, since it can return a Boolean
even when the inspected expression cannot return a value. -/
inductive SplitBlocked (P : Program) (seed : Place → Prop) (g : Place) (r : GuardResult) :
    Place → Prop where
  | base {π} (h : seed π) : SplitBlocked P seed g r π
  | strict {Φ e p} (part : p ∈ Expr.strictParts e)
      (h : SplitBlocked P seed g r ⟨Φ,p⟩) : SplitBlocked P seed g r ⟨Φ,e⟩
  | name {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl}
      (definition : P.definitions[Φ.instance.definition]? = some D)
      (member : D.member l = some m)
      (h : SplitBlocked P seed g r ⟨Φ.instance.frame l,m.expr⟩) :
      SplitBlocked P seed g r ⟨Φ,.name l⟩
  | guard {Φ test d body ty} (h : SplitBlocked P seed g r ⟨Φ,test⟩) :
      SplitBlocked P seed g r ⟨Φ,.choose d [(test,body)] ty⟩
  | ways {Φ test d body ty} (yes : SplitBlocked P seed g r ⟨Φ,body⟩)
      (no : SplitBlocked P seed g r ⟨Φ,d⟩) :
      SplitBlocked P seed g r ⟨Φ,.choose d [(test,body)] ty⟩
  | branch {Φ test d body ty} (guard : ConditionAt P g ⟨Φ,test⟩)
      (yes : r = .decision true → SplitBlocked P seed g r ⟨Φ,body⟩)
      (no : r = .decision false → SplitBlocked P seed g r ⟨Φ,d⟩) :
      SplitBlocked P seed g r ⟨Φ,.choose d [(test,body)] ty⟩

/-- Widening follows the projection receivers available under extensions
of this request. A failing guard or a failing selected arm blocks its
entire singleton choice. -/
abbrev WideSplit (c : Ctx) (A : Annotations) :=
  SplitBlocked c.prog (fun π => ¬ WideCan c A π)

end Lemma.Ir
