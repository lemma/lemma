module
public import Proofs.Veto.ScalarRegion

@[expose] public section

namespace Lemma.Ir.ScalarRoutes

variable {c : Ctx} {D : Definition} {l owner : Nat} {m : MemberDecl}
  {A : Annotations} {x : Expr} {b : Bool} {r : Set Value} {paths : Paths}
  {k p : Key}

private theorem guard_absent {i : Nat} {n : MemberDecl}
    (guard : RootGuard c D i n) (matched : Key.Matches p k)
    (other : k ≠ [.label i]) :
    ¬ PathSource c.empty A p ⟨c.rootInstance.frame owner,.name i⟩ := by
  rintro ⟨j,hit,source⟩
  have eq : j = [.label i] := source.concrete_scalar guard.definition guard.member
    guard.input (.inl guard.boolean) rfl
    (by simp [Ctx.rootInstance,Instance.frame,Frame.instance,Instance.path]) rfl
  subst j
  exact other (hit.same_label matched)

private theorem Region.live (region : Region c D l b x r paths)
    (root : RootGuard c D l m)
    (keep : ¬ ExcludesSources c.empty A (guardPlace c l) (.decision b) (PathSource c.empty A p)
      ⟨c.rootInstance.frame owner,x⟩) : paths.Nonempty := by
  by_contra empty
  exact keep (.blocked (region.requires root fun xs h => (empty ⟨xs,h⟩).elim))

/-- The selected pass can retain a concrete key only if some successful
path on that decision uses the key. An impossible strict sibling blocks
the entire combination even if this child alone could succeed. -/
theorem Region.retained (region : Region c D l b x r paths)
    (root : RootGuard c D l m) (matched : Key.Matches p k)
    (keep : ¬ ExcludesSources c.empty A (guardPlace c l) (.decision b) (PathSource c.empty A p)
      ⟨c.rootInstance.frame owner,x⟩) : ∃ xs ∈ paths, Reads xs k := by
  have live := region.live root keep
  induction region generalizing owner with
  | fixed _ tree =>
    refine ⟨_,rfl,?_⟩
    by_contra miss
    exact keep (tree.exclude root matched fun j h eq => miss ⟨j,h,eq⟩)
  | failed => obtain ⟨_,bad⟩ := live; cases bad
  | probe tree =>
    refine ⟨_,rfl,?_⟩
    by_contra miss
    apply keep
    apply SourceExclusion.absent
    rintro ⟨_,hit,source⟩
    obtain ⟨j,hj,rfl⟩ := (InspectionTree.probe tree).source (c := c.empty) root.definition source
    exact miss ⟨j,hj,hit.same_label matched⟩
  | reference member child ih =>
    have pass := fun drop => keep (.name root.definition member drop)
    exact ih pass (child.live root pass)
  | @repeated x y ty r routes child ih =>
    by_cases key : k = [.label l]
    · obtain ⟨_,⟨xs,hx,rfl⟩⟩ := live
      exact ⟨_,⟨xs,hx,rfl⟩,l,List.mem_cons_self,key⟩
    have pass : ¬ ExcludesSources c.empty A (guardPlace c l) (.decision b)
        (PathSource c.empty A p) ⟨c.rootInstance.frame owner,if b then y else x⟩ := by
      intro excluded
      apply keep
      refine .branch (guard_absent root matched key) ?_ ?_
      all_goals
        intro compat
        cases compat root.aligned
        exact excluded
    obtain ⟨xs,hx,j,hj,eq⟩ := ih pass (child.live root pass)
    exact ⟨_,⟨xs,hx,rfl⟩,j,List.mem_cons_of_mem _ hj,eq⟩
  | @fork i n x y ty r s left right guard _ _ no yes lhs rhs =>
    by_cases key : k = [.label i]
    · obtain ⟨_,⟨xs,hx,rfl⟩⟩ := live
      exact ⟨_,⟨xs,hx,rfl⟩,i,List.mem_cons_self,key⟩
    by_cases drop : ExcludesSources c.empty A (guardPlace c l) (.decision b)
        (PathSource c.empty A p) ⟨c.rootInstance.frame owner,x⟩
    · have pass := fun rejected => keep (.branch (guard_absent guard matched key)
        (fun _ => rejected) (fun _ => drop))
      obtain ⟨xs,hx,j,hj,eq⟩ := rhs pass (yes.live root pass)
      exact ⟨_,⟨xs,.inr hx,rfl⟩,j,List.mem_cons_of_mem _ hj,eq⟩
    obtain ⟨xs,hx,j,hj,eq⟩ := lhs drop (no.live root drop)
    exact ⟨_,⟨xs,.inl hx,rfl⟩,j,List.mem_cons_of_mem _ hj,eq⟩
  | @binary op x y r s left right u first second _ _ lhs rhs =>
    obtain ⟨_,xs,hx,ys,hy,rfl⟩ := live
    by_cases drop : ExcludesSources c.empty A (guardPlace c l) (.decision b)
        (PathSource c.empty A p) ⟨c.rootInstance.frame owner,x⟩
    · have pass : ¬ ExcludesSources c.empty A (guardPlace c l) (.decision b)
          (PathSource c.empty A p) ⟨c.rootInstance.frame owner,y⟩ := by
        intro other
        apply keep
        apply SourceExclusion.prim
        intro arg h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl
        · exact drop
        · exact other
      obtain ⟨zs,hz,j,hj,eq⟩ := rhs pass ⟨ys,hy⟩
      exact ⟨_,⟨xs,hx,zs,hz,rfl⟩,j,List.mem_append_right _ hj,eq⟩
    obtain ⟨zs,hz,j,hj,eq⟩ := lhs drop ⟨xs,hx⟩
    exact ⟨_,⟨zs,hz,ys,hy,rfl⟩,j,List.mem_append_left _ hj,eq⟩

end Lemma.Ir.ScalarRoutes
