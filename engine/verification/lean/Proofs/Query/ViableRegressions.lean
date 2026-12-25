module
public import Proofs.Query.ViableBranches

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {A : Annotations} {Φ : Frame} {D : Definition}
  {l : Nat} {m : MemberDecl} {k : Key} {R : Place → Instance → Prop}

theorem CanValueFor.prim_arg {args : List Expr} {op : Op} {p : Expr}
    (can : CanValueFor c R ⟨Φ,.prim op args⟩) (part : p ∈ args) :
    CanValueFor c R ⟨Φ,p⟩ := by
  cases can with
  | strict _ all => exact all p part

theorem CanValueFor.named_member
    (can : CanValueFor c R ⟨Φ,.name l⟩)
    (definition : c.prog.definitions[Φ.instance.definition]? = some D)
    (member : D.member l = some m) : CanValueFor c R ⟨Φ.instance.frame l,m.expr⟩ := by
  cases can with
  | «name» h => exact h D m definition member
  | strict h => cases h

theorem CanValueFor.last_test {d test body : Expr} {bs : List (Expr × Expr)} {ty : Ty}
    (can : CanValueFor c R ⟨Φ,.choose d (bs ++ [(test,body)]) ty⟩) :
    CanValueFor c R ⟨Φ,test⟩ := by
  cases can with
  | strict h => cases h
  | choose h =>
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at h
    cases h with
    | body testCan _ | rest testCan _ => exact testCan

theorem stated_not_viable {g : Nat} {args : List Expr} {ty : Ty}
    (definition : c.prog.definitions[Φ.instance.definition]? = some D)
    (member : D.member l = some m) (stop : m.expr = .violate g args ty) :
    ¬ CanValueFor c R ⟨Φ,.name l⟩ := by
  intro can
  have h := can.named_member definition member
  rw [stop] at h
  cases h with
  | strict hf => cases hf

/-- In the direct tests the stated violation may be on either side.
The other operand can itself be strict and have several missing inputs. -/
def strictFailureVariants (x y : Expr) (stop : Nat) : List Expr :=
  [Expr.prim .add [x,.name stop], .prim .add [.name stop,x],
      .prim .mul [x,.name stop], .prim .sub [x,.name stop],
      .prim .div [.name stop,x], .prim .mul [.prim .add [x,y],.name stop]]

theorem strict_variants_not_viable {x y : Expr} {stop : Nat}
    (blocked : ¬ CanValueFor c R ⟨Φ,.name stop⟩) :
    ∀ p ∈ strictFailureVariants x y stop,
      ¬ CanValueFor c R ⟨Φ,p⟩ := by
  intro p mem can
  simp only [strictFailureVariants,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact blocked (can.prim_arg (by simp))

/-- The higher-priority comparison in q always fails. Neither the lower
arms of q nor the definition of p matter for the viability of p + q. -/
theorem indirect_sum_not_viable {p x lower : Expr} {stop : Nat} {ty : Ty}
    (definition : c.prog.definitions[Φ.instance.definition]? = some D)
    (member : D.member l = some m)
    (rule : m.expr = .choose (.number 1)
      [(lower,x),(.prim .gt [.name stop,.number 1],x)] ty)
    (blocked : ¬ CanValueFor c R ⟨Φ.instance.frame l,.name stop⟩) :
    ¬ CanValueFor c R ⟨Φ,.prim .add [p,.name l]⟩ := by
  intro can
  have q := (can.prim_arg (p := .name l) (by simp)).named_member definition member
  rw [rule] at q
  exact blocked ((q.last_test (bs := [(lower,x)])
    (test := .prim .gt [.name stop,.number 1]) (body := x)).prim_arg (by simp))

/-- Either orientation of the strict-failure regression. The positive
direction requires an actual successful completion on the literal arm.
The negative direction uses only the syntax and the missing guard. -/
theorem viable_literal_choice {d body : Expr} {ty : Ty}
    (definition : c.prog.definitions[Φ.instance.definition]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (boolean : m.ty = .elem .boolean) (free : Φ.instance.argument l = none)
    (concrete : Segment.position 0 ∉ Φ.instance.path)
    (missing : c.req (Φ.keyOf l) = none)
    (arms : (d = .number 1 ∧ ¬ CanValue (c.accepting A).ctx A ⟨Φ,body⟩) ∨
      (body = .number 1 ∧ ¬ CanValue (c.accepting A).ctx A ⟨Φ,d⟩)) :
    let π : Place := ⟨Φ,.choose d [(.name l,body)] ty⟩
    (ViableDemand c A π k → k = Φ.keyOf l) ∧
    RequiredByForm c A π (Φ.keyOf l) ∧
    (∀ es e t, Setup c A → TotalLaw c es → e ∈ es → e.place = π →
      Extends c t → SuccessfulInput c A π t →
      (ViableDemand c A π k ↔ k = Φ.keyOf l) ∧
      (SemanticOpen c A π k ↔ k = Φ.keyOf l)) := by
  intro π
  have unique := fun j (need : SourceDemand c A ⟨Φ,.name l⟩ j) =>
    need.concrete_scalar definition member input (.inl boolean) free concrete missing
  have upper : ViableDemand c A π k → k = Φ.keyOf l := by
    intro need
    rcases need.2.2 Φ d (.name l) body ty rfl with guard | hb | hd
    · exact unique _ guard
    · rcases arms with h | ⟨rfl,_⟩
      · exact absurd hb.2 h.2
      · exact absurd hb.1 SourceDemand.not_number
    · rcases arms with ⟨rfl,_⟩ | h
      · exact absurd hd.1 SourceDemand.not_number
      · exact absurd hd.2 h.2
  have guard : RequiredByForm c A ⟨Φ,.name l⟩ (Φ.keyOf l) := by
    refine .name definition member ?_
    rw [input]
    exact .given free concrete
  refine ⟨upper, .choose (.cond guard), ?_⟩
  intro es e t setup law entry place ext success
  have lower : SemanticOpen c A π (Φ.keyOf l) := by
    rw [← place] at success ⊢
    exact SemanticOpen.required_guard setup law entry place guard missing unique ext success
  exact ⟨⟨upper,fun eq => eq.symm ▸ lower.viable setup⟩,
    ⟨fun h => upper (h.viable setup),fun eq => eq.symm ▸ lower⟩⟩

end Lemma.Ir
