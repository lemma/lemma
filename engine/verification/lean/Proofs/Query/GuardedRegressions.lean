module
public import Proofs.Query.GuardedExact

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {D : Definition} {l out : Nat} {m : MemberDecl}
  {A : Annotations} {d body : Expr} {ty : Ty} {guards : Set Place}

/-- Both strict regressions on partial requests, with either decision
already supplied or still missing. A supplied decision removes the
last relevant input even when its selected arm has mixed causes.
Global necessity continues to quantify over all accepted requests. -/
theorem strict_failure_partial {stop goal : Nat} {args : List Expr} {st : Ty} {n : MemberDecl}
    (setup : Setup c A) (widens : Extends c.empty c) (root : RootGuard c D l m)
    (named : D.member stop = some n) (stated : n.expr = .violate goal args st)
    (target : c.RootPlace ⟨c.rootInstance.frame out,.choose d [(.name l,body)] ty⟩)
    (casesOf : (d = .number 1 ∧ ∃ x y, body ∈ strictFailureVariants x y stop) ∨
      (body = .number 1 ∧ ∃ p q rule lower x qt, d = .prim .add [p,.name q] ∧
        D.member q = some rule ∧ rule.expr = .choose (.number 1)
          [(lower,x),(.prim .gt [.name stop,.number 1],x)] qt))
    (guards : Set Place) (k : Key) :
    let π : Place := ⟨c.rootInstance.frame out,.choose d [(.name l,body)] ty⟩
    (PathDemand c A π guards k ↔ k = [.label l] ∧ c.req k = none) ∧
    (SemanticOpen c A π k ↔ k = [.label l] ∧ c.req k = none) ∧
    (RefinedRequired c A π guards k ↔ k = [.label l]) ∧
    (SemanticRequired c A π k ↔ k = [.label l]) := by
  intro π
  have empty := EmptyQuery.setup setup.planned setup.ann
  have atEmpty := strict_failure_path_exact empty root.definition root.member root.input
    root.boolean named stated target casesOf guards k
  have limits := strict_failure_exact empty root.definition root.member root.input
    root.boolean named stated target casesOf guards k
  have guard : RequiredByForm c A ⟨c.rootInstance.frame out,.name l⟩ [.label l] := by
    refine .name root.definition root.member ?_
    rw [root.input]
    exact .given rfl (by simp [Ctx.rootInstance,Instance.frame,Frame.instance,Instance.path])
  have upper : PathDemand c A π guards k → k = [.label l] ∧ c.req k = none := by
    intro keep
    obtain ⟨_,_,_,_,_,absent,_⟩ := keep.source
    exact ⟨atEmpty.mp (keep.shrinks empty setup widens),absent⟩
  have lower : k = [.label l] ∧ c.req k = none → SemanticOpen c A π k := by
    rintro ⟨rfl,missing⟩
    obtain ⟨b,lit⟩ : ∃ b : Bool, (if b then body else d) = .number 1 :=
      casesOf.elim (fun h => ⟨false,h.1⟩) (fun h => ⟨true,h.1⟩)
    obtain ⟨w,valid,ext,supplied,_⟩ := supply_root setup root.definition root.member
      root.input (by rw [root.boolean]; trivial) missing (.bool b)
    have success := literal_choice_success valid ext root.definition root.member root.input
      root.boolean supplied target lit
    obtain ⟨es,law⟩ := setup.structural.total
    obtain ⟨e,he,loc⟩ := law.2.1 π (.root target)
    rw [← loc]
    exact SemanticOpen.required_guard (d := d) (body := body) (ty := ty)
      setup law he loc guard missing (fun _ need =>
        need.concrete_scalar root.definition root.member root.input (.inl root.boolean) rfl
          (by simp [Ctx.rootInstance,Instance.frame,Frame.instance,Instance.path]) missing)
      ext (by rw [loc]; exact success)
  have required : k = [.label l] → RequiredByForm c A π k := by
    rintro rfl
    exact .choose (.cond guard)
  have exactRequired : SemanticRequired c A π k → k = [.label l] := limits.2.2.2.1.mp
  have bounds := conditional_bounds (π := π) (k := k) setup guards
  exact ⟨⟨upper,fun h => PathDemand.cover setup (lower h)⟩,
    ⟨fun h => upper (PathDemand.cover setup h),lower⟩,
    ⟨fun h => exactRequired (bounds.2.2.2 h),fun h => bounds.2.2.1 (required h)⟩,
    ⟨exactRequired,fun h => (required h).required⟩⟩

/-- Two distinct member frames read the same condition. The operand
that uses x changes with the decision. Both b and x are indispensable
even though neither operand alone requires x. -/
theorem complementary_references_exact {x i j : Nat} {n left right : MemberDecl}
    (setup : Setup c.empty A) (root : RootGuard c D l m)
    (member : D.member x = some n) (input : n.expr = .given x none)
    (number : n.ty = .elem .number)
    (hi : D.member i = some left) (hj : D.member j = some right)
    (first : left.expr = .choose (.name x) [(.name l,.number 1)] ty)
    (second : right.expr = .choose (.number 1) [(.name l,.name x)] ty)
    (target : c.RootPlace ⟨c.rootInstance.frame out,.prim .sub [.name i,.name j]⟩)
    (active : guardPlace c l ∈ guards) (k : Key) :
    let π : Place := ⟨c.rootInstance.frame out,.prim .sub [.name i,.name j]⟩
    let used := k = [.label l] ∨ k = [.label x]
    (PathDemand c.empty A π guards k ↔ used) ∧ (SemanticOpen c.empty A π k ↔ used) ∧
    (RefinedRequired c.empty A π guards k ↔ used) ∧ (SemanticRequired c.empty A π k ↔ used) := by
  intro π used
  have different : x ≠ l := by
    rintro rfl
    cases member.symm.trans root.member
    cases number.symm.trans root.boolean
  let plan := fun b : Bool => some (if b then [l,l,x] else [l,x,l])
  have force : ForcesGuard D l π.expr := by
    refine .strict (arg := .name i) (by simp [π,Expr.strictParts]) (.reference hi ?_)
    rw [first]
    exact .choice
  have arms : ∀ b, GuardedArm c D l b π.expr (plan b) := by
    intro b
    let assign := fun a => if a = l then ReqVal.bool b else .num 1
    have read : GuardedTree c D l b assign (.name x) [x] (.num 1) :=
      .numeric member input number (by simp [assign,different]) Hnf.fits_one
    have total : Op.apply c.δ .sub [.num 1,.num 1] = some (.ok (.num 0)) := by
      have fits : Fits 0 := ⟨by simp, by simpa using Hnf.fits_one.2⟩
      simp [Op.apply,view,exact,make,fits]
    cases b
    · refine .success (assign := assign) (v := .num 0) (by simp [assign])
        (.binary (xs := [l,x]) (ys := [l]) (.reference hi ?_) (.reference hj ?_) total)
      · rw [first]
        exact .choice read
      · rw [second]
        exact .choice (.literal 1)
    · refine .success (assign := assign) (v := .num 0) (by simp [assign])
        (.binary (xs := [l]) (ys := [l,x]) (.reference hi ?_) (.reference hj ?_) total)
      · rw [first]
        exact .choice (.literal 1)
      · rw [second]
        exact .choice read
  obtain ⟨path,_,_,req,needed,required⟩ := guarded_exact setup root target force arms active k
  have relevant : SemanticOpen c.empty A π k ↔ used := by
    rw [needed]
    simp [Bool.exists_bool,ArmReads,plan,used]
    exact fun h => h.elim Or.inl (fun j => j.symm)
  have mandatory : SemanticRequired c.empty A π k ↔ used := by
    rw [required]
    simp [Bool.forall_bool,ArmRequires,plan,used]
    exact fun h => h.imp_right Or.inl
  exact ⟨path.trans relevant,relevant,req.trans mandatory,mandatory⟩

/-- Each operand has a successful arm. No single request can select
both successes. Arbitrary sources in the other operands cannot make
any key relevant, and global necessity is vacuous. -/
theorem incompatible_choices_exact {op : Op} {x y stop : Expr}
    (setup : Setup c.empty A) (root : RootGuard c D l m) (blocked : FailsStrictly D stop)
    (target : c.RootPlace ⟨c.rootInstance.frame out,.prim op
      [.choose x [(.name l,stop)] ty,.choose stop [(.name l,y)] ty]⟩)
    (active : guardPlace c l ∈ guards) (k : Key) :
    let π : Place := ⟨c.rootInstance.frame out,.prim op
      [.choose x [(.name l,stop)] ty,.choose stop [(.name l,y)] ty]⟩
    ¬ PathDemand c.empty A π guards k ∧ ¬ SemanticOpen c.empty A π k ∧
      RefinedRequired c.empty A π guards k ∧ SemanticRequired c.empty A π k ∧
      ∀ w, ¬ SuccessfulInput c.empty A π w := by
  intro π
  have force : ForcesGuard D l π.expr :=
    .strict (arg := .choose x [(.name l,stop)] ty) (by simp [π,Expr.strictParts]) .choice
  have arms : ∀ b, GuardedArm c D l b π.expr none := by
    intro b
    cases b
    · exact .failure (.strict (arg := .choose stop [(.name l,y)] ty)
        (by simp [π,Expr.strictParts]) (.choice (.failed blocked)))
    · exact .failure (.strict (arg := .choose x [(.name l,stop)] ty)
        (by simp [π,Expr.strictParts]) (.choice (.failed blocked)))
  have exactness := guarded_exact (plan := fun _ => none) setup root target force arms active
  obtain ⟨path,_,_,req,needed,required⟩ := exactness k
  have absent : ¬ SemanticOpen c.empty A π k := by rw [needed]; simp [ArmReads]
  have all : ∀ j, SemanticRequired c.empty A π j :=
    fun j => (exactness j).2.2.2.2.2.mpr (by simp [ArmRequires])
  exact ⟨fun h => absent (path.mp h),absent,req.mpr (all k),all k,
    fun w success => all [] w success success.1.empty_path⟩

end Lemma.Ir
