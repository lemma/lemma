module
public import Specification.Ir.QuerySplit

@[expose] public section

namespace Lemma.Ir

/-- A proof that a source cannot be on a path to a successful
completion under one fixed condition. For a choice, exclude sources
from its guard and every compatible arm. An unknown guard can become
either Boolean even though its current outcome is a violation. -/
inductive SourceExclusion (c : Ctx) (stop : Place → Prop) (g : Place) (r : GuardResult)
    (source : Place → Prop) : Place → Prop where
  | absent {π} (h : ¬ source π) : SourceExclusion c stop g r source π
  | blocked {π} (h : stop π) :
      SourceExclusion c stop g r source π
  | prim {Φ op args} (all : ∀ p ∈ args, SourceExclusion c stop g r source ⟨Φ,p⟩) :
      SourceExclusion c stop g r source ⟨Φ,.prim op args⟩
  | name {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl}
      (definition : c.prog.definitions[Φ.instance.definition]? = some D)
      (member : D.member l = some m)
      (h : SourceExclusion c stop g r source ⟨Φ.instance.frame l,m.expr⟩) :
      SourceExclusion c stop g r source ⟨Φ,.name l⟩
  | branch {Φ test d body ty}
      (guard : ¬ source ⟨Φ,test⟩)
      (yes : (ConditionAt c.prog g ⟨Φ,test⟩ → r = .decision true) → SourceExclusion c stop g r source ⟨Φ,body⟩)
      (no : (ConditionAt c.prog g ⟨Φ,test⟩ → r = .decision false) → SourceExclusion c stop g r source ⟨Φ,d⟩) :
      SourceExclusion c stop g r source ⟨Φ,.choose d [(test,body)] ty⟩

/-- The accepting world certifies impossibility independently of the current inputs. -/
abbrev ExcludesSources (c : Ctx) (A : Annotations) (g : Place) (r : GuardResult) :=
  SourceExclusion c (fun π => SplitRequired (c.accepting A).ctx A g r π []) g r

abbrev SplitExclusion (c : Ctx) (A : Annotations) (g : Place) (r : GuardResult) (k : Key) :=
  ExcludesSources c A g r (fun ρ => SourceDemand c A ρ k)

/-- The same set of concrete conditions indexes both analyses. -/
def splitQuery (c : Ctx) (A : Annotations) (π : Place) (guards : Set Place) : QuerySplit where
  conditions := guards
  needed g result k := ¬ SplitExclusion c A g result k π
  required g result k := SplitRequired c A g result π k

end Lemma.Ir
