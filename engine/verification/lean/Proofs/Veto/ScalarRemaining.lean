module
public import Proofs.Veto.ScalarPinned

@[expose] public section

namespace Lemma.Ir.ScalarRoutes

/-- An upper bound from syntax alone. A supplied decision removes the
other arm entirely. The unrestricted constructor allows subtrees that
need no further pruning, including opaque unreachable arms. -/
inductive Remaining (c : Ctx) (D : Definition) : Expr → Set Key → Prop where
  | unrestricted {x} : Remaining c D x Set.univ
  | strict {x xs} (tree : InspectionTree D x xs) : Remaining c D x {k | Reads xs k}
  | reference {i n r} (member : D.member i = some n)
      (child : Remaining c D n.expr r) : Remaining c D (.name i) r
  | supplied {i n b x y ty r} (guard : RootGuard c D i n)
      (assigned : c.req [.label i] = some (.bool b))
      (selected : Remaining c D (if b then y else x) r) :
      Remaining c D (.choose x [(.name i,y)] ty) r
  | choice {i n x y ty r s} (guard : RootGuard c D i n)
      (no : Remaining c D x r) (yes : Remaining c D y s) :
      Remaining c D (.choose x [(.name i,y)] ty) (insert [.label i] (r ∪ s))
  | binary {op x y r s} (lhs : Remaining c D x r) (rhs : Remaining c D y s) :
      Remaining c D (.prim op [x,y]) (r ∪ s)

variable {c : Ctx} {D : Definition} {owner : Nat} {A : Annotations}
  {x : Expr} {k : Key} {r : Set Key}

theorem Remaining.bound (residual : Remaining c D x r)
    (setup : Setup c A) (definition : c.prog.definitions[c.prog.root]? = some D)
    (source : SourceDemand c A ⟨c.rootInstance.frame owner,x⟩ k) : k ∈ r := by
  induction residual generalizing owner with
  | unrestricted => trivial
  | strict tree => exact tree.source definition source
  | supplied guard given _ ih => exact ih (supplied_arm setup guard given source)
  | @choice i n x y ty r s guard _ _ no yes =>
    obtain ⟨Φ,j,path,rest⟩ := source
    rcases path.first_edge with eq | ⟨ρ,edge,tail⟩
    · cases eq
    rcases singleton_choice_read edge with rfl | rfl | rfl
    · have input : InspectionTree D n.expr [i] :=
        guard.input.symm ▸ InspectionTree.input guard.member guard.input (.inl guard.boolean)
      obtain ⟨z,hz,hk⟩ := (InspectionTree.reference guard.member input).source
        (out := owner) (A := A) definition ⟨Φ,j,tail,rest⟩
      cases List.mem_singleton.mp hz
      exact Set.mem_insert_iff.mpr (.inl hk)
    · exact Set.mem_insert_of_mem _ (.inr (yes ⟨Φ,j,tail,rest⟩))
    · exact Set.mem_insert_of_mem _ (.inl (no ⟨Φ,j,tail,rest⟩))
  | reference member _ ih =>
    obtain ⟨Φ,j,path,rest⟩ := source
    rcases path.first_edge with eq | ⟨ρ,edge,tail⟩
    · cases eq
    cases edge with
    | step step _ mem =>
      cases step with
      | step s =>
        cases s with
        | «name» d hm =>
          change c.prog.definitions[c.prog.root]? = _ at d
          rw [definition] at d
          cases d
          rw [member] at hm
          cases hm
          cases List.mem_singleton.mp mem
          exact ih ⟨Φ,j,tail,rest⟩
      | keys eq => simp at eq
    | listOf h | body h => simp [Expr.bodyOp?] at h
    | pick h => simp [Expr.picksFrom?] at h
    | keyElem h | keyPlace h => simp at h
  | binary _ _ left right =>
    obtain ⟨Φ,j,path,rest⟩ := source
    rcases path.first_edge with eq | ⟨ρ,edge,tail⟩
    · cases eq
    cases edge with
    | step step _ mem =>
      cases step with
      | step s =>
        cases s
        simp at mem
        rcases mem with rfl | rfl
        · exact .inl (left ⟨Φ,j,tail,rest⟩)
        · exact .inr (right ⟨Φ,j,tail,rest⟩)
      | keys eq => simp at eq
    | listOf h | body h => simp [Expr.bodyOp?] at h
    | pick h => simp [Expr.picksFrom?] at h
    | keyElem h | keyPlace h => simp at h

end Lemma.Ir.ScalarRoutes
