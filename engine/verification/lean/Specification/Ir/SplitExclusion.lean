module
public import Specification.Ir.QuerySplit

@[expose] public section

namespace Lemma.Ir

/-- A proof that a source cannot be on a path to a successful
completion under one fixed condition. For a choice, exclude sources
from its guard and every compatible arm. An unknown guard can become
either Boolean even though its current outcome is a violation. -/
inductive ExcludesSources (c : Ctx) (A : Annotations) (g : Place) (r : GuardResult)
    (source : Place → Prop) : Place → Prop where
  | absent {π} (h : ¬ source π) : ExcludesSources c A g r source π
  | blocked {π} (h : SplitMust (c.accepting A).ctx A g r π []) :
      ExcludesSources c A g r source π
  | prim {Φ op args} (all : ∀ p ∈ args, ExcludesSources c A g r source ⟨Φ,p⟩) :
      ExcludesSources c A g r source ⟨Φ,.prim op args⟩
  | name {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl}
      (definition : c.prog.definitions[Φ.instance.definition]? = some D)
      (member : D.member l = some m)
      (h : ExcludesSources c A g r source ⟨Φ.instance.frame l,m.expr⟩) :
      ExcludesSources c A g r source ⟨Φ,.name l⟩
  | branch {Φ test d body ty}
      (guard : ¬ source ⟨Φ,test⟩)
      (yes : (ConditionAt c.prog g ⟨Φ,test⟩ → r = .decision true) → ExcludesSources c A g r source ⟨Φ,body⟩)
      (no : (ConditionAt c.prog g ⟨Φ,test⟩ → r = .decision false) → ExcludesSources c A g r source ⟨Φ,d⟩) :
      ExcludesSources c A g r source ⟨Φ,.choose d [(test,body)] ty⟩

abbrev SplitExclusion (c : Ctx) (A : Annotations) (g : Place) (r : GuardResult) (k : Key) :=
  ExcludesSources c A g r (fun ρ => SourceDemand c A ρ k)

/-- The same set of concrete conditions indexes both analyses. -/
def splitQuery (c : Ctx) (A : Annotations) (π : Place) (guards : Set Place) : QuerySplit where
  conditions := guards
  needed g result k := ¬ SplitExclusion c A g result k π
  must g result k := SplitMust c A g result π k

end Lemma.Ir
