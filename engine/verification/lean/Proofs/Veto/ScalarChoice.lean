module
public import Proofs.Veto.ScalarPartialProbe
public import Proofs.Query.IndependentChoice

@[expose] public section

namespace Lemma.Ir.ScalarRoutes

/-- For x unless b then y, every supplied decision leaves exactly the
chosen numeric input when it is missing. This also covers a supplied
value that violates the selected input's type. Even the unrefined
source bound is exact here. The guard alone remains mandatory. -/
theorem supplied_choice {c : Ctx} {A : Annotations} {D : Definition} {ty : Ty}
    {l x y owner : Nat} {m left right : MemberDecl} {b : Bool}
    (empty : Setup c.empty A) (setup : Setup c A)
    (guard : RootGuard c D l m) (supplied : c.req [.label l] = some (.bool b))
    (hx : D.member x = some left) (gx : left.expr = .given x none)
    (tx : left.ty = .elem .number) (hy : D.member y = some right)
    (gy : right.expr = .given y none) (tyy : right.ty = .elem .number) (xy : x ≠ y)
    (target : c.RootPlace ⟨c.rootInstance.frame owner,.choose (.name x) [(.name l,.name y)] ty⟩)
    (guards : Set Place) (k : Key) :
    let π : Place := ⟨c.rootInstance.frame owner,.choose (.name x) [(.name l,.name y)] ty⟩
    let used := c.req k = none ∧ k = [.label (if b then y else x)]
    (SourceDemand c A π k ↔ used) ∧
    (PathDemand c A π guards k ↔ used) ∧
    (SemanticOpen c A π k ↔ used) ∧
    (RefinedRequired c A π guards k ↔ k = [.label l]) ∧
    (SemanticRequired c A π k ↔ k = [.label l]) ∧
    (SemanticOpen c.empty A π k ↔ k = [.label l] ∨ k = [.label x] ∨ k = [.label y]) := by
  intro π used
  have xl : x ≠ l := by
    rintro rfl
    cases guard.member.symm.trans hx
    cases guard.boolean.symm.trans tx
  have yl : y ≠ l := by
    rintro rfl
    cases guard.member.symm.trans hy
    cases guard.boolean.symm.trans tyy
  have global := independent_choice_exact empty guard.definition guard.member guard.input
    guard.boolean hx gx tx xl hy gy tyy yl xy target guards k
  let j := if b then y else x
  have neq : j ≠ l := by cases b <;> simp [j,xl,yl]
  have selected : (if b then Expr.name y else .name x) = .name j := by cases b <;> rfl
  have declared : ∃ n, D.member j = some n ∧ n.expr = .given j none ∧ n.ty = .elem .number := by
    cases b
    · exact ⟨_,hx,gx,tx⟩
    · exact ⟨_,hy,gy,tyy⟩
  obtain ⟨n,member,input,number⟩ := declared
  have upper : SourceDemand c A π k → used := by
    intro source
    have arm := supplied_arm setup guard supplied source
    rw [selected] at arm
    have tree : InspectionTree D (.name j) [j] :=
      .reference member (by rw [input]; exact .input member input (.inr number))
    obtain ⟨i,hi,eq⟩ := tree.source guard.definition arm
    cases List.mem_singleton.mp hi
    obtain ⟨_,_,_,_,_,missing,_⟩ := source
    exact ⟨missing,eq⟩
  have lower : used → SemanticOpen c A π k := by
    rintro ⟨missing,eq⟩
    let a := fun i => if i = l then ReqVal.bool b else .num 1
    have h : a l = .bool b := by simp [a]
    have route : Route c D a π.expr {Value.num 1} [l,j] := by
      refine .choice guard h ?_
      rw [selected]
      exact .fixed guard h (.numeric member input number (by simp [a,neq]) Hnf.fits_one)
    have agree : Compatible c a [l,j] := by
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact .inr (by rw [h]; exact supplied)
      · exact .inl (eq ▸ missing)
    have hit : Supported c D π.expr k := ⟨_,_,_,route,agree,j,by simp,eq⟩
    exact hit.relevant setup guard.definition target missing
  have path : used → PathDemand c A π guards k := fun h => PathDemand.cover setup (lower h)
  have required : SemanticRequired c A π k ↔ k = [.label l] := global.2.2.2.1
  have mandatory : k = [.label l] → RefinedRequired c A π guards k := by
    rintro rfl
    refine RefinedRequired.decisions.mpr (.inl (.choose (.cond (.name guard.definition guard.member ?_))))
    rw [guard.input]
    exact .given rfl (by simp [Ctx.rootInstance,Instance.frame,Frame.instance,Instance.path])
  exact ⟨⟨upper,fun h => (path h).source⟩,⟨fun h => upper h.source,path⟩,
    ⟨fun h => upper (PathDemand.cover setup (guards := guards) h).source,lower⟩,
    ⟨fun h => required.mp ((conditional_bounds setup guards).2.2.2 h),mandatory⟩,required,global.2.1⟩

end Lemma.Ir.ScalarRoutes
