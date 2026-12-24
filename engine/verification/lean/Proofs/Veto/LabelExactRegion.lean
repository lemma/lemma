module
public import Proofs.Veto.LabelExactTree
public import Proofs.Veto.ScalarExact

@[expose] public section

namespace Lemma.Ir.ScalarRoutes

variable {c w : Ctx} {D : Definition} {owner l : Nat} {m : MemberDecl}
  {A : Annotations} {x : Expr} {b : Bool} {r : Set Value} {paths : Paths}
  {field : Nat × Bool}

theorem Region.blocked (region : Region c D l b x r paths)
    (root : RootGuard w D l m) (empty : ¬ paths.Nonempty) :
    WideSplit w A (guardPlace w l) (.decision b) ⟨w.rootInstance.frame owner,x⟩ := by
  induction region generalizing owner with
  | fixed | probe => exact (empty ⟨_,rfl⟩).elim
  | failed failure => exact failure.wide root
  | reference member _ ih => exact .name root.definition member (ih empty)
  | repeated _ ih =>
    refine .branch root.aligned ?_ ?_
    all_goals
      intro decision
      cases decision
      exact ih fun ⟨xs,h⟩ => empty ⟨_,xs,h,rfl⟩
  | fork _ _ _ _ _ no yes =>
    exact .ways (yes fun ⟨xs,h⟩ => empty ⟨_,xs,.inr h,rfl⟩)
      (no fun ⟨xs,h⟩ => empty ⟨_,xs,.inl h,rfl⟩)
  | @binary op x y r s left right u _ _ _ _ lhs rhs =>
    by_cases some : left.Nonempty
    · obtain ⟨xs,hx⟩ := some
      exact .strict (p := y) (by simp [Expr.strictParts])
        (rhs fun ⟨ys,hy⟩ => empty ⟨_,xs,hx,ys,hy,rfl⟩)
    exact .strict (p := x) (by simp [Expr.strictParts]) (lhs some)

/-- All routes on the decision omit this field. Impossibility cuts off
both sides of a strict expression if one side has no successful route. -/
theorem Region.label_cut (region : Region c D l b x r paths)
    (root : RootGuard w D l m) (miss : ∀ xs ∈ paths, ∀ i ∈ xs, (i,true) ≠ field) :
    LabelCut w A l b field owner x := by
  induction region generalizing owner with
  | fixed _ tree => exact tree.label_cut root (miss _ rfl)
  | failed failure => exact .blocked (failure.wide root)
  | probe tree =>
    exact .absent fun absent =>
      absent (.inspect (tree.free_label root.definition (miss _ rfl)))
  | reference member _ ih => exact .name root.definition member (ih miss)
  | @repeated x y ty r routes child ih =>
    by_cases live : routes.Nonempty
    · obtain ⟨xs,hx⟩ := live
      have diff := miss _ ⟨xs,hx,rfl⟩ _ List.mem_cons_self
      refine .branch (fun absent => absent (root.free_label diff)) ?_ ?_
      all_goals
        intro compat
        cases compat root.aligned
        exact ih fun ys hy i hi => miss _ ⟨ys,hy,rfl⟩ i (List.mem_cons_of_mem _ hi)
    exact .blocked ((Region.repeated child).blocked root fun ⟨_,xs,hx,_⟩ => live ⟨xs,hx⟩)
  | @fork i n x y ty r s left right guard fresh independent no yes lhs rhs =>
    by_cases live : (left ∪ right).Nonempty
    · obtain ⟨xs,hx⟩ := live
      have diff := miss _ ⟨xs,hx,rfl⟩ _ List.mem_cons_self
      have test : RootGuard w D i n := ⟨root.definition,guard.member,guard.input,guard.boolean⟩
      exact .branch (fun absent => absent (test.free_label diff))
        (fun _ => rhs fun ys hy j hj => miss _ ⟨ys,.inr hy,rfl⟩ j (List.mem_cons_of_mem _ hj))
        (fun _ => lhs fun ys hy j hj => miss _ ⟨ys,.inl hy,rfl⟩ j (List.mem_cons_of_mem _ hj))
    exact .blocked ((Region.fork guard fresh independent no yes).blocked root
      fun ⟨_,xs,hx,_⟩ => live ⟨xs,hx⟩)
  | @binary op x y r s left right u first second separate total lhs rhs =>
    by_cases live : left.Nonempty ∧ right.Nonempty
    · obtain ⟨⟨xs,hx⟩,⟨ys,hy⟩⟩ := live
      apply SourceExclusion.prim
      intro arg part
      simp only [List.mem_cons,List.not_mem_nil,or_false] at part
      rcases part with rfl | rfl
      · exact lhs fun zs hz i hi => miss _ ⟨zs,hz,ys,hy,rfl⟩ i (List.mem_append_left _ hi)
      · exact rhs fun zs hz i hi => miss _ ⟨xs,hx,zs,hz,rfl⟩ i (List.mem_append_right _ hi)
    exact .blocked ((Region.binary first second separate total).blocked root
      fun ⟨_,xs,hx,ys,hy,_⟩ => live ⟨⟨xs,hx⟩,⟨ys,hy⟩⟩)

end Lemma.Ir.ScalarRoutes
