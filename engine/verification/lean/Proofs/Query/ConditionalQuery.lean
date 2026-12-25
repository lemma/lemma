module
public import Specification.Ir.ConditionalQuery
public import Proofs.Query.SplitIrrelevance

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {π : Place} {k : Key} {guards : Set Place}

/-- Both analyses preserve their ordinary guarantees. `required` uses the
accepting world, including for a caller that has already supplied data. -/
theorem conditional_bounds (setup : Setup c A) (guards : Set Place) :
    (SemanticOpen c A π k → RefinedOpen c A π guards k) ∧
    (RefinedOpen c A π guards k → SourceDemand c A π k) ∧
    (RequiredByForm c A π k → RefinedRequired c A π guards k) ∧
    (RefinedRequired c A π guards k → SemanticRequired c A π k) := by
  exact splitQuery_bounds setup (insert π guards)

theorem RefinedRequired.of_all
    (all : ∀ r, SplitRequired c A π r π k) :
    RefinedRequired c A π guards k := .inr ⟨π,Set.mem_insert _ _,all⟩

theorem InspectionRequired.refined {Φ : Frame} {x : Expr}
    (pending : InspectionRequired c.prog ⟨Φ,x⟩ k) :
    RefinedRequired c A ⟨Φ,.isVeto x⟩ guards k :=
  .of_all fun _ => .inspect pending

/-- If the default cannot yield a value, actual success requires the
alternative independently of the guard result. -/
theorem fallback_required {Φ : Frame} {x test y : Expr} {ty : Ty}
    (blocked : ¬ CanValue c A ⟨Φ,x⟩)
    (backup : RequiredByForm c A ⟨Φ,y⟩ k) :
    RefinedRequired c A ⟨Φ,.choose x [(test,y)] ty⟩ guards k :=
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
    (∀ k, ¬ RefinedOpen c.empty A ⟨Φ,x⟩ guards k) ∧
    RefinedOpen c.empty A ⟨Φ,.isVeto x⟩ guards [.label l] ∧
    (∀ k, RefinedRequired c.empty A ⟨Φ,.isVeto x⟩ guards k ↔ k = [.label l]) := by
  intro Φ x
  obtain ⟨_,need,required⟩ := discontinued_inspection setup definition member input number named stop root
  refine ⟨?_,(conditional_bounds setup guards).1 need,?_⟩
  · intro j demand
    exact stated_not_viable (Φ := Φ) (c := (c.empty.accepting A).ctx)
      definition named stop (demand.1.2.1.prim_arg (p := .name p) (by simp))
  · intro j
    refine ⟨fun h => (required j).mp ((conditional_bounds setup guards).2.2.2 h),?_⟩
    rintro rfl
    apply InspectionRequired.refined
    apply InspectionRequired.strict (x := .name l) (by simp [x,Expr.strictParts])
    apply InspectionRequired.name definition member
    rw [input]
    exact .given rfl

end Lemma.Ir
