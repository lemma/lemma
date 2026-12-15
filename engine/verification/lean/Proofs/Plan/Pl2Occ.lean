module
public import Specification.Link.Plan
public import Proofs.Plan.BoundOcc

/-! The expressions of the occurrences of a definition are expressions of the program. -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link

theorem children_mem_parts (F : Nat) (b : Bool) (a : Ann) (e : Expr)
    (c : Expr × Ann × Nat × Bool) (hc : c ∈ Expr.children F b a e) : c.1 ∈ e.parts := by
  unfold Expr.children at hc
  cases hb : e.bodyOp? with
  | none =>
    rw [hb] at hc
    simp only [List.mem_map] at hc
    obtain ⟨p, hp, rfl⟩ := hc
    exact (List.of_mem_zip hp).1
  | some _ =>
    rw [hb] at hc
    simp only at hc
    split at hc
    · simp at hc
      rcases hc with rfl | rfl <;> simp [*]
    · simp only [List.mem_map] at hc
      obtain ⟨p, hp, rfl⟩ := hc
      exact (List.of_mem_zip hp).1

theorem occFuel_sub (n : Nat) : ∀ (F : Nat) (b : Bool) (a : Ann) (e : Expr),
    ∀ o ∈ Expr.occFuel n F b a e, o.1.Sub e := by
  induction n with
  | zero => intro F b a e o ho; simp [Expr.occFuel] at ho
  | succ n ih =>
    intro F b a e o ho
    simp only [Expr.occFuel, List.mem_cons, List.mem_flatMap] at ho
    rcases ho with rfl | ⟨c, hc, ho⟩
    · exact Relation.ReflTransGen.refl
    · have h1 := ih _ _ _ _ o ho
      exact Relation.ReflTransGen.tail h1 (children_mem_parts F b a e c hc)

theorem occ_sub (F : Nat) (a : Ann) (e : Expr) : ∀ o ∈ Expr.occ F a e, o.1.Sub e :=
  occFuel_sub _ _ _ _ _

/-- The expressions of the occurrences of a definition of a program are expressions of it. -/
theorem occs_hasExpr (P : Program) (A : Annotations) (dl : Nat) (D : Definition) (F : Nat)
    (hD : P.definitions[dl]? = some D) : ∀ o ∈ D.occs A dl F, P.HasExpr o.1 := by
  intro o ho
  unfold Definition.occs at ho
  obtain ⟨r, hr, ho⟩ := List.mem_flatMap.mp ho
  have hsub := occ_sub F r.2 r.1 o ho
  have hDm : D ∈ P.definitions := List.mem_of_getElem? hD
  unfold Definition.roots Definition.rootsOf at hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    exact ⟨D, hDm, Or.inl ⟨m, hm, hsub⟩⟩
  · obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp h
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp h
    exact ⟨D, hDm, Or.inr ⟨t, ht, r', hr', Or.inl hsub⟩⟩

end Lemma.Link
