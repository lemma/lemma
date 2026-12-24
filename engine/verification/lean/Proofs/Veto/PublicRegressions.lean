module
public import Proofs.Veto.PublicInputs
public import Proofs.Query.GuardedRegressions
public import Proofs.Veto.LabelExactBoundary

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {A : Annotations} {D : Definition} {m : MemberDecl}
  {l out : Nat} {ty : Ty} {d body : Expr}

/-- Six direct strict failures and one indirect failure through the
    highest-priority test of a referenced choice. The selected arm may
    retain arbitrarily many present sources in the explanation. -/
theorem ExactInputsAt.strict_failure {stop goal : Nat} {args : List Expr} {st : Ty} {n : MemberDecl}
    (setup : Setup c A) (widens : Extends c.empty c) (root : RootGuard c D l m)
    (named : D.member stop = some n) (stated : n.expr = .violate goal args st)
    (target : c.RootPlace ⟨c.rootInstance.frame out,.choose d [(.name l,body)] ty⟩)
    (casesOf : (d = .number 1 ∧ ∃ x y, body ∈ strictFailureVariants x y stop) ∨
      (body = .number 1 ∧ ∃ p q rule lower x qt, d = .prim .add [p,.name q] ∧
        D.member q = some rule ∧ rule.expr = .choose (.number 1)
          [(lower,x),(.prim .gt [.name stop,.number 1],x)] qt))
    : ExactInputsAt c A ⟨c.rootInstance.frame out,.choose d [(.name l,body)] ty⟩
      (fun k => k = [.label l] ∧ c.req k = none) (fun k => k = [.label l]) := by
  intro k
  obtain ⟨_,semantic,required,necessary⟩ :=
    strict_failure_partial setup widens root named stated target casesOf Set.univ k
  refine ⟨⟨?_,fun h => GuardedDemand.cover setup (semantic.mpr h)⟩,semantic,required,necessary⟩
  intro hit
  obtain ⟨_,_,_,_,_,missing,_⟩ := hit.source
  refine ⟨?_,missing⟩
  obtain ⟨ρ,read,can,src⟩ := hit.1.2.2 ⟨_,_,_,_,_,rfl⟩
  have blocked : ∀ owner, ¬ WideCan c A ⟨c.rootInstance.frame owner,.name stop⟩ :=
    fun _ => stated_not_viable root.definition named stated
  rcases singleton_choice_read read with rfl | rfl | rfl
  · have tree : InspectionTree D (.name l) [l] :=
      .reference root.member (by rw [root.input]; exact .input root.member root.input (.inl root.boolean))
    simpa using tree.source root.definition src
  · rcases casesOf with ⟨_,x,y,part⟩ | ⟨rfl,_⟩
    · exact (strict_variants_not_viable (blocked out) body part can).elim
    · exact (SourceDemand.not_number src).elim
  · rcases casesOf with ⟨rfl,_⟩ | ⟨_,p,q,rule,lower,x,qt,rfl,hq,shape⟩
    · exact (SourceDemand.not_number src).elim
    · exact (indirect_sum_not_viable root.definition hq shape (blocked q) can).elim

/-- An arbitrary subexpression lies under contradictory decisions of
    the same guard. Even a viable input in that arm must disappear. -/
theorem ExactInputsAt.repeated_choice {x : Expr} (setup : Setup c.empty A)
    (root : RootGuard c D l m)
    (target : c.RootPlace ⟨c.rootInstance.frame out,
      .choose (.number 1) [(.name l,.choose x [(.name l,.number 2)] ty)] ty⟩) :
    ExactInputsAt c.empty A ⟨c.rootInstance.frame out,
      .choose (.number 1) [(.name l,.choose x [(.name l,.number 2)] ty)] ty⟩
      (fun k => k = [.label l]) (fun k => k = [.label l]) := by
  intro k
  obtain ⟨_,semantic,_,necessary,_⟩ := repeated_choice_exact (k := k)
    setup root.definition root.member root.input root.boolean target
  refine ⟨⟨?_,fun h => GuardedDemand.cover setup (semantic.mpr h)⟩,semantic,
    ⟨fun h => necessary.mp (h.required setup),?_⟩,necessary⟩
  · intro hit
    obtain ⟨b,field,unique,keep⟩ := hit.survives (l := l) (Set.mem_univ _)
    by_contra diff
    have guard : RootGuard c.empty D l m := ⟨root.definition,root.member,root.input,root.boolean⟩
    have free := guard.free_label (owner := out) (field := field) (fun eq => diff (unique _ eq))
    apply keep
    refine .branch (not_not.mpr free) (fun yes => ?_) (fun _ => .absent (not_not.mpr .number))
    refine .branch (not_not.mpr free) (fun _ => .absent (not_not.mpr .number)) (fun no => ?_)
    cases (yes guard.aligned).symm.trans (no guard.aligned)
  · rintro rfl
    exact (RequiredKey.bounds setup).1 (ForcesGuard.choice.must root)

/-- A successful subtraction produces zero on every assignment but
    evaluating it requires the same operand twice. -/
theorem ExactInputsAt.self_subtraction (setup : Setup c.empty A)
    (definition : c.prog.definitions[c.prog.root]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (number : m.ty = .elem .number)
    (target : c.RootPlace ⟨c.rootInstance.frame out,.prim .sub [.name l,.name l]⟩) :
    ExactInputsAt c.empty A ⟨c.rootInstance.frame out,.prim .sub [.name l,.name l]⟩
      (fun k => k = [.label l]) (fun k => k = [.label l]) := by
  intro k
  have shape := (ScalarTree.self_subtraction (c := c) (D := D) (l := l) number).exact_inputs
    (k := k) setup definition member input (by rw [number]; trivial) target
    (guards := Set.univ) ⟨guardPlace c l,Set.mem_univ _⟩
  simp only [true_and] at shape
  obtain ⟨_,semantic,_,necessary,_,required⟩ := shape
  refine ⟨⟨?_,fun h => GuardedDemand.cover setup (semantic.mpr h)⟩,semantic,required,necessary⟩
  intro hit
  have tree : InspectionTree D (.prim .sub [.name l,.name l]) [l,l] := by
    refine InspectionTree.primitive (parts := fun _ => [l]) ?_
    intro x mem
    simp at mem
    subst x
    exact .reference member (by rw [input]; exact .input member input (.inr number))
  simpa using tree.source (c := c.empty) definition hit.source

/-- Before supply either arm may be required for a successful answer. -/
theorem ExactInputsAt.independent_choice {x y : Nat} {left right : MemberDecl}
    (setup : Setup c.empty A) (root : RootGuard c D l m)
    (hx : D.member x = some left) (gx : left.expr = .given x none)
    (tx : left.ty = .elem .number) (hy : D.member y = some right)
    (gy : right.expr = .given y none) (tyy : right.ty = .elem .number) (xy : x ≠ y)
    (target : c.RootPlace ⟨c.rootInstance.frame out,.choose (.name x) [(.name l,.name y)] ty⟩) :
    ExactInputsAt c.empty A ⟨c.rootInstance.frame out,.choose (.name x) [(.name l,.name y)] ty⟩
      (fun k => k = [.label l] ∨ k = [.label x] ∨ k = [.label y]) (fun k => k = [.label l]) := by
  intro k
  have different : ∀ i n, D.member i = some n → n.ty = .elem .number → i ≠ l := by
    rintro i n member number rfl
    cases root.member.symm.trans member
    cases root.boolean.symm.trans number
  obtain ⟨_,needed,_,necessary,_,must⟩ := independent_choice_exact setup root.definition
    root.member root.input root.boolean hx gx tx (different x left hx tx)
    hy gy tyy (different y right hy tyy) xy target Set.univ k
  refine ⟨⟨?_,fun h => GuardedDemand.cover setup (needed.mpr h)⟩,needed,
    must.trans necessary,necessary⟩
  intro hit
  obtain ⟨ρ,read,_,src⟩ := hit.1.2.2 ⟨_,_,_,_,_,rfl⟩
  have scalar : ∀ i n, D.member i = some n → n.expr = .given i none →
      (n.ty = .elem .boolean ∨ n.ty = .elem .number) →
      SourceDemand c.empty A ⟨c.rootInstance.frame out,.name i⟩ k → k = [.label i] :=
    fun i n member input kind source => source.concrete_scalar root.definition member input kind rfl
      (by simp [Ctx.rootInstance,Instance.frame,Frame.instance,Instance.path]) rfl
  rcases singleton_choice_read read with rfl | rfl | rfl
  · exact .inl (scalar l m root.member root.input (.inl root.boolean) src)
  · exact .inr (.inr (scalar y right hy gy (.inr tyy) src))
  · exact .inr (.inl (scalar x left hx gx (.inr tx) src))

/-- After a Boolean decision, only the selected unsupplied input is
    relevant. The guard remains globally necessary. -/
theorem ExactInputsAt.supplied_choice {x y : Nat} {left right : MemberDecl} {b : Bool}
    (setup : Setup c A) (root : RootGuard c D l m)
    (supplied : c.req [.label l] = some (.bool b))
    (hx : D.member x = some left) (gx : left.expr = .given x none)
    (tx : left.ty = .elem .number) (hy : D.member y = some right)
    (gy : right.expr = .given y none) (tyy : right.ty = .elem .number) (xy : x ≠ y)
    (target : c.RootPlace ⟨c.rootInstance.frame out,.choose (.name x) [(.name l,.name y)] ty⟩) :
    ExactInputsAt c A ⟨c.rootInstance.frame out,.choose (.name x) [(.name l,.name y)] ty⟩
      (fun k => c.req k = none ∧ k = [.label (if b then y else x)]) (fun k => k = [.label l]) := by
  intro k
  obtain ⟨source,_,semantic,required,necessary,_⟩ :=
    ScalarRoutes.supplied_choice (EmptyQuery.setup setup.planned setup.ann) setup root supplied
      hx gx tx hy gy tyy xy target Set.univ k
  exact ⟨⟨fun hit => source.mp hit.source,fun h => GuardedDemand.cover setup (semantic.mpr h)⟩,
    semantic,required,necessary⟩

end Lemma.Ir
