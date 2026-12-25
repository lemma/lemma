module
public import Proofs.Veto.ScalarScheduleAliases
public import Proofs.Veto.ScalarScheduleAnchors

@[expose] public section

namespace Lemma.Ir.ScalarSchedule

open PatternWitness PatternWitness.Work Execution.Conditions

theorem input_terminal (c : Ctx) (l : Nat) : Terminal c.prog (guardPlace c l) := by
  intro q reaches
  cases reaches with
  | here => rfl
  | argument binding => cases binding

/-- Two tests sharing a Boolean through possibly different names.
The nested fallback may contain other inputs. It cannot run when the
outer test selects the nested choice, so exactly the Boolean and the
numeric input are globally mandatory, even after either was supplied. -/
theorem nested_aliases [DecidableEq Place] {c : Ctx} {es : List Entry} {d : Region c}
    {D : Definition} {m n : MemberDecl} {l i owner : Nat} {first second hidden : Expr}
    {ty : Ty} {guards : List Place} {k : Key} {base : Place → Bool}
    (setup : Setup c c.ann) (law : TotalLaw c es) (root : RootGuard c D l m)
    (member : D.member i = some n) (input : n.expr = .given i none)
    (number : n.ty = .elem .number) (outer : Alias D l first) (inner : Alias D l second)
    (target : c.RootPlace ⟨c.rootInstance.frame owner,
      .choose (.name i) [(first,.choose hidden [(second,.name i)] ty)] ty⟩)
    (inside : d.active ⟨c.rootInstance.frame owner,
      .choose (.name i) [(first,.choose hidden [(second,.name i)] ty)] ty⟩)
    (required : ∀ q, HasEntry es q → (base q = true ↔ d.seed q k))
    (cover : ∀ g, Repeated d es g → Terminal c.prog g → g ∈ guards) :
    let π : Place := ⟨c.rootInstance.frame owner,
      .choose (.name i) [(first,.choose hidden [(second,.name i)] ty)] ty⟩
    guardPlace c l ∈ guards ∧
    (mandatory c.prog es base π guards = true ↔ SemanticRequired c c.ann π k) ∧
    (SemanticRequired c c.ann π k ↔ k = [.label l] ∨ k = [.label i]) := by
  intro π
  have found := law.2.1 π (.root target)
  have repeated : Repeated d es (guardPlace c l) := by
    refine ⟨π,⟨c.rootInstance.frame owner,.choose hidden [(second,.name i)] ty⟩,?_,inside,
      found,⟨_,_,_,_,_,rfl,outer.aligned root⟩,d.closed inside (.choose (by simp)),
      part_entry law found (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]),
      ⟨_,_,_,_,_,rfl,inner.aligned root⟩⟩
    intro eq
    unfold π at eq
    simp at eq
  have ne : i ≠ l := by
    rintro rfl
    cases member.symm.trans root.member
    cases number.symm.trans root.boolean
  have leaf : ∀ b, Aliased c D l b (.name i) {.num 1} {[i]} := by
    intro b
    let a := fun j => if j = l then ReqVal.bool b else .num 1
    exact .scalar (.fixed (a := a) (by simp [a])
      (.numeric member input number (by simp [a,ne]) Hnf.fits_one))
  let routes := fun b : Bool => if b then
    List.cons l '' (List.cons l '' ({[i]} : ScalarRoutes.Paths))
    else List.cons l '' ({[i]} : ScalarRoutes.Paths)
  have regions : ∀ b, Aliased c D l b π.expr {.num 1} (routes b) := by
    intro b
    cases b
    · exact .choice outer (leaf false)
    · exact .choice outer (.choice inner (leaf true))
  obtain ⟨exactKey,meaning⟩ := aliased_mandatory setup law root target regions inside required cover
  refine ⟨cover _ repeated (input_terminal c l),exactKey,meaning.trans ?_⟩
  simp [routes,ScalarRoutes.Reads]

end Lemma.Ir.ScalarSchedule
