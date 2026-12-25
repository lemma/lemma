module
public import Proofs.Veto.ScalarCalls

@[expose] public section

namespace Lemma.Ir.ScalarRoutes

/-- A named rule checks the same guard seen at the root. The inner
fallback can contain arbitrary inputs, but is unreachable whenever the
name is read. A second, independent guard can reach an inspection of
division by a supplied number, including a zero divisor. -/
theorem nested_probe_exact {c : Ctx} {A : Annotations} {D : Definition}
    {l j q i owner : Nat} {m n divisor aliasRule : MemberDecl} {hidden : Expr}
    (setup : Setup c.empty A) (outer : RootGuard c D l m) (inner : RootGuard c D j n)
    (fresh : j ≠ l) (member : D.member q = some divisor)
    (input : divisor.expr = .given q none) (number : divisor.ty = .elem .number)
    (named : D.member i = some aliasRule)
    (body : aliasRule.expr = .choose hidden
      [(.name l,.isVeto (.prim .div [.number 1,.name q]))] (.elem .boolean))
    (target : c.RootPlace ⟨c.rootInstance.frame owner,
      .choose (.name l) [(.name l,
        .choose (.name l) [(.name j,.name i)] (.elem .boolean))] (.elem .boolean)⟩)
    {guards : Set Place} (active : guardPlace c l ∈ guards) (k : Key) :
    let π : Place := ⟨c.rootInstance.frame owner,
      .choose (.name l) [(.name l,
        .choose (.name l) [(.name j,.name i)] (.elem .boolean))] (.elem .boolean)⟩
    let used := k = [.label l] ∨ k = [.label j] ∨ k = [.label q]
    (PathDemand c.empty A π guards k ↔ used) ∧
    (SemanticOpen c.empty A π k ↔ used) ∧
    (RefinedRequired c.empty A π guards k ↔ k = [.label l]) ∧
    (SemanticRequired c.empty A π k ↔ k = [.label l]) := by
  intro π used
  have different : j ≠ q := by
    rintro rfl
    cases inner.member.symm.trans member
    cases inner.boolean.symm.trans number
  have tree : InspectionTree D (.prim .div [.number 1,.name q]) [q] := by
    let parts : Expr → List Nat
      | .name a => [a]
      | _ => []
    have labels : [Expr.number 1,.name q].flatMap parts = [q] := rfl
    rw [← labels]
    apply InspectionTree.primitive
    intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact .literal 1
    exact .reference member (by rw [input]; exact .input member input (.inr number))
  let readGuard := fun d : Bool => GuardedTree.boolean (c := c) (l := l) (b := d)
    (assign := fun _ => .bool d) outer.member outer.input outer.boolean rfl
  let values := fun d : Bool => if d then
      ({Value.bool true} ∪ {v | ∃ b, v = Value.bool b} : Set Value) else {Value.bool false}
  let paths := fun d : Bool => if d then
      List.cons l '' (List.cons j '' (({[l]} : Paths) ∪ (List.cons l '' ({[q]} : Paths))))
    else List.cons l '' ({[l]} : Paths)
  have regions : ∀ d, Region c D l d π.expr (values d) (paths d) := by
    intro d
    cases d
    · exact .repeated (.fixed rfl (readGuard false))
    · refine .repeated (.fork inner fresh ?_ (.fixed rfl (readGuard true)) (.reference named ?_))
      · simp [fresh,different]
      · rw [body]
        exact .repeated (.probe tree)
  obtain ⟨path,_,_,req,needed,required⟩ := exact_inputs setup outer target regions active k
  have relevance : SemanticOpen c.empty A π k ↔ used := by
    rw [needed]
    simp [paths,Reads,used,or_assoc,or_left_comm,or_comm]
  have necessity : SemanticRequired c.empty A π k ↔ k = [.label l] := by
    rw [required]
    simp [paths,Reads,or_left_comm,or_comm]
    exact fun h => ⟨.inl h,.inl h⟩
  exact ⟨path.trans relevance,relevance,req.trans necessity,necessity⟩

end Lemma.Ir.ScalarRoutes
