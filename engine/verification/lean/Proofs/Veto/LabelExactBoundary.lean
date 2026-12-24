module
public import Proofs.Veto.LabelExactPartial
public import Proofs.Veto.ScalarBoundary

@[expose] public section

namespace Lemma.Ir.ScalarRoutes

variable {c : Ctx} {A : Annotations} {D : Definition} {owner l i : Nat}
  {m n : MemberDecl} {ty : Ty} {x y : Expr} {Φ : Frame}

private def Unblocked (c : Ctx) (A : Annotations) (π : Place) : Prop :=
  WideCan c A π ∧ ∀ g, ¬ WideSplit c A g (.decision false) π

private theorem input_unblocked (defn : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member i = some n) (input : n.expr = .given i none) :
    Unblocked c A ⟨c.rootInstance.frame owner,.name i⟩ := by
  have child : WideCan c A ⟨c.rootInstance.frame i,n.expr⟩ := by
    rw [input]
    exact .given fun e Ψ h => by cases h
  have can : WideCan c A ⟨c.rootInstance.frame owner,.name i⟩ := by
    apply CanValueFor.name
    intro d m hd hm
    cases Option.some.inj (defn.symm.trans hd)
    cases Option.some.inj (member.symm.trans hm)
    exact child
  refine ⟨can,?_⟩
  intro g blocked
  cases blocked with
  | base h => exact h can
  | strict part => simp [Expr.strictParts,Expr.bodyOp?] at part
  | «name» hd hm h =>
    cases Option.some.inj (defn.symm.trans hd)
    cases Option.some.inj (member.symm.trans hm)
    rw [input] at h child
    cases h with
    | base miss => exact miss child
    | strict part => simp [Expr.strictParts,Expr.bodyOp?] at part

private theorem div_unblocked (operand : Unblocked c A ⟨Φ,.name i⟩) :
    Unblocked c A ⟨Φ,.prim .div [.number 1,.name i]⟩ := by
  have one : WideCan c A ⟨Φ,.number 1⟩ := .strict trivial (by simp [Expr.strictParts,Expr.bodyOp?])
  have can : WideCan c A ⟨Φ,.prim .div [.number 1,.name i]⟩ := by
    refine .strict trivial ?_
    intro p hp
    simp [Expr.strictParts] at hp
    rcases hp with rfl | rfl
    · exact one
    · exact operand.1
  refine ⟨can,?_⟩
  intro g blocked
  cases blocked with
  | base h => exact h can
  | strict part h =>
    simp [Expr.strictParts] at part
    rcases part with rfl | rfl
    · cases h with
      | base miss => exact miss one
      | strict part => simp [Expr.strictParts,Expr.bodyOp?] at part
    · exact operand.2 g h

private theorem choice_unblocked (test : Unblocked c A ⟨Φ,.name l⟩)
    (left : Unblocked c A ⟨Φ,x⟩) :
    Unblocked c A ⟨Φ,.choose x [(.name l,y)] ty⟩ := by
  have can : WideCan c A ⟨Φ,.choose x [(.name l,y)] ty⟩ :=
    .choose (.rest test.1 (.default left.1))
  refine ⟨can,?_⟩
  intro g blocked
  cases blocked with
  | base h => exact h can
  | strict part => simp [Expr.strictParts,Expr.bodyOp?] at part
  | guard h => exact test.2 g h
  | ways _ h => exact left.2 g h
  | branch _ _ no => exact left.2 g (no rfl)

/-- A supplied zero cannot be changed in an extension. Label selection
still retains the missing guard because the division is structurally
viable and the other arm is a stated failure. -/
theorem supplied_zero_label {goal : Nat}
    (setup : Setup c A) (empty : Setup c.empty A) (root : RootGuard c D l m)
    (missing : c.req [.label l] = none)
    (member : D.member i = some n) (input : n.expr = .given i none)
    (number : n.ty = .elem .number) (zero : c.req [.label i] = some (.num 0))
    (target : c.RootPlace ⟨c.rootInstance.frame owner,
      .choose (.prim .div [.number 1,.name i]) [(.name l,.violate goal [] ty)] ty⟩)
    (guards : Set Place) :
    let π : Place := ⟨c.rootInstance.frame owner,
      .choose (.prim .div [.number 1,.name i]) [(.name l,.violate goal [] ty)] ty⟩
    GuardedDemand c A π guards [.label l] ∧ NoCompletion c A π ∧
      ∀ k, ¬ SemanticNeeded c A π k := by
  intro π
  obtain ⟨prior,_,fail,none⟩ :=
    supplied_zero_boundary setup empty root missing member input number zero target guards
  have src : SourceDemand c A π [.label l] := prior.1.1
  have key : i ≠ l := by
    rintro rfl
    cases missing.symm.trans zero
  have test := input_unblocked (A := A) (owner := owner) root.definition root.member root.input
  have possible : Unblocked c A π := choice_unblocked test
    (div_unblocked (input_unblocked root.definition member input))
  obtain ⟨Ψ,j,path,rest⟩ := src
  rcases path.first_edge with same | ⟨σ,edge,tail⟩
  · unfold π at same
    cases same
  have next : SourceDemand c A σ [.label l] := ⟨Ψ,j,tail,rest⟩
  rcases singleton_choice_read edge with rfl | rfl | rfl
  · refine ⟨⟨⟨prior.1.1,possible.1,fun _ => ⟨_,edge,test.1,next⟩⟩,?_⟩,fail,none⟩
    intro a last g _
    refine ⟨false,?_⟩
    intro drop
    unfold π at drop
    cases drop with
    | absent h => exact h fun free => free.absent last prior.1.1
    | blocked h => exact possible.2 g h
    | branch h => exact h fun free => free.absent last next
  · exact (LabelFree.absent (.stated (by simp)) rfl next).elim
  · have free : LabelFree c.prog (l,true) ⟨c.rootInstance.frame owner,
        .prim .div [.number 1,.name i]⟩ := by
      apply LabelFree.prim
      intro a ha
      simp at ha
      rcases ha with rfl | rfl
      · exact .number
      · refine .name root.definition member ?_
        rw [input]
        exact .input root.definition member rfl (.inr number) (fun eq => key (Prod.mk.inj eq).1)
    exact (free.absent rfl next).elim

end Lemma.Ir.ScalarRoutes
