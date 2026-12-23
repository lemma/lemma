module
public import Specification.Ir.ConditionalQuery
public import Proofs.Query.SplitIrrelevance

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {π : Place} {k : Key} {guards : Set Place}

/-- Both analyses preserve their ordinary guarantees. Must uses the
accepting world, including for a caller that has already supplied data. -/
theorem conditional_bounds (setup : Setup c A) (guards : Set Place) :
    (SemanticNeeded c A π k → RefinedNeeded c A π guards k) ∧
    (RefinedNeeded c A π guards k → SourceDemand c A π k) ∧
    (Must c A π k → RefinedMust c A π guards k) ∧
    (RefinedMust c A π guards k → SemanticMust c A π k) := by
  exact splitQuery_bounds setup (insert π guards)

theorem RefinedMust.of_all
    (all : ∀ r, SplitMust c A π r π k) :
    RefinedMust c A π guards k := .inr ⟨π,Set.mem_insert _ _,all⟩

theorem InspectionMust.refined {Φ : Frame} {x : Expr}
    (pending : InspectionMust c.prog ⟨Φ,x⟩ k) :
    RefinedMust c A ⟨Φ,.isVeto x⟩ guards k :=
  .of_all fun _ => .inspect pending

/-- If the default cannot yield a value, actual success requires the
alternative independently of the guard result. -/
theorem fallback_required {Φ : Frame} {x test y : Expr} {ty : Ty}
    (blocked : ¬ CanValue c A ⟨Φ,x⟩)
    (backup : Must c A ⟨Φ,y⟩ k) :
    RefinedMust c A ⟨Φ,.choose x [(test,y)] ty⟩ guards k :=
  .of_all fun _ => .ways (.base backup) (.base (.never blocked))

theorem conditional_inspection {D : Definition} {m price : MemberDecl}
    {l out p goal : Nat} {ty : Ty} (setup : Setup c.empty A)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (number : m.ty = .elem .number)
    (named : D.member p = some price) (stop : price.expr = .violate goal [] ty)
    (root : c.RootPlace ⟨c.rootInstance.frame out,.isVeto (.prim .mul [.name l,.name p])⟩) :
    let Φ := c.rootInstance.frame out
    let x := Expr.prim .mul [.name l,.name p]
    (∀ k, ¬ RefinedNeeded c.empty A ⟨Φ,x⟩ guards k) ∧
    RefinedNeeded c.empty A ⟨Φ,.isVeto x⟩ guards [.label l] ∧
    (∀ k, RefinedMust c.empty A ⟨Φ,.isVeto x⟩ guards k ↔ k = [.label l]) := by
  intro Φ x
  obtain ⟨_,need,must⟩ := discontinued_inspection setup definition member input number named stop root
  refine ⟨?_,(conditional_bounds setup guards).1 need,?_⟩
  · intro j demand
    exact stated_not_viable (Φ := Φ) (c := (c.empty.accepting A).ctx)
      definition named stop (demand.1.2.1.prim_arg (p := .name p) (by simp))
  · intro j
    refine ⟨fun h => (must j).mp ((conditional_bounds setup guards).2.2.2 h),?_⟩
    rintro rfl
    apply InspectionMust.refined
    apply InspectionMust.strict (x := .name l) (by simp [x,Expr.strictParts])
    apply InspectionMust.name definition member
    rw [input]
    exact .given rfl

end Lemma.Ir
