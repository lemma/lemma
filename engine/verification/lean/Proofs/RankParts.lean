module
public import Specification.Ir.Static
public import Proofs.Common

/-! What the ranking says of the parts of an expression, and the roots of a definition. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- A part of a ranked expression is ranked, below it, in a scope of the same definition. -/
theorem Ranked.part {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)}
    {e : Expr} {a : Ann} (h : Ranked P A Γ ops e a) {i : Nat} {p : Expr} {pa : Ann}
    (hp : e.parts[i]? = some p) (hpa : a.parts[i]? = some pa) :
    pa.Below a ∧ ∃ (Γ' : Scope) (ops' : List (Nat × Nat)), Γ'.definition = Γ.definition ∧
      Ranked P A Γ' ops' p pa := by
  have hz : ∀ {xs : List Expr}, xs[i]? = some p → a.parts[i]? = some pa →
      (p, pa) ∈ xs.zip a.parts := fun h1 h2 =>
    List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨h1, h2⟩⟩
  cases h with
  | plain hpl hl hb hr =>
    exact ⟨hb _ (hz hp hpa), Γ, ops, rfl, hr _ (hz hp hpa)⟩
  | name hp' hb => simp [hp'] at hpa
  | binder hp' h => simp [hp'] at hpa
  | project hp' hb hr hd =>
    simp only [Expr.parts] at hp
    rw [hp'] at hpa
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hpa
      subst hp; subst hpa
      exact ⟨hb, Γ, ops, rfl, hr⟩
    | succ i => simp at hp
  | apply hl hb hr hk =>
    simp only [Expr.parts, List.getElem?_map, Option.map_eq_some_iff] at hp
    obtain ⟨arg, harg, rfl⟩ := hp
    have hmem : (arg, pa) ∈ _ := List.mem_iff_getElem?.mpr
      ⟨i, List.getElem?_zip_eq_some.mpr ⟨harg, hpa⟩⟩
    exact ⟨hb _ hmem, Γ, ops, rfl, hr _ hmem⟩
  | unit hl hb hr hss ht hu =>
    simp only [Expr.parts, List.getElem?_map, Option.map_eq_some_iff] at hp
    obtain ⟨f, hf, rfl⟩ := hp
    have hmem : (f, pa) ∈ _ := List.mem_iff_getElem?.mpr
      ⟨i, List.getElem?_zip_eq_some.mpr ⟨hf, hpa⟩⟩
    exact ⟨hb _ hmem, Γ, ops, rfl, hr _ hmem⟩
  | given hT hl hfb hfr =>
    have hmem : (p, pa) ∈ _ := hz hp hpa
    exact ⟨Or.inl (hfb _ hmem), Γ, ops, rfl, hfr _ hmem⟩
  | @body _ _ e l b E a al ab ho hp' hbl hbb hl hT _ _ hb =>
    have hpe := Expr.parts_of_bodyOp ho
    rw [hpe] at hp
    rw [hp'] at hpa
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hpa
      subst hp; subst hpa
      exact ⟨hbl, Γ, ops, rfl, hl⟩
    | succ i =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp hpa
        subst hp; subst hpa
        exact ⟨hbb, Γ.push (.elem E), (al.rank, al.layer) :: ops, rfl, hb⟩
      | succ i => simp at hp
  | keyed hx hp' hb hr hT hs hk =>
    rw [hp'] at hpa
    rcases hx with rfl | rfl <;>
    · simp only [Expr.parts] at hp
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hpa
        subst hp; subst hpa
        exact ⟨hb, Γ, ops, rfl, hr⟩
      | succ i => simp at hp

/-- The roots of a definition: the expression of each member and the size of each row of each table. -/
theorem Definition.mem_roots {A : Annotations} {d : Nat} {D : Definition} {r : Expr × Ann} :
    r ∈ D.roots A d ↔ (∃ m ∈ D.members, r = (m.expr, A.member d m.label)) ∨
      ∃ t ∈ D.tables, ∃ r' ∈ t.rows, r = (r'.size, A.size d t.measure r'.name) := by
  simp only [Definition.roots, Definition.rootsOf, List.map_append, List.map_map, List.map_flatMap,
    List.mem_append, List.mem_map, List.mem_flatMap, Function.comp_apply]
  constructor
  · rintro (⟨m, hm, rfl⟩ | ⟨t, ht, r', hr', rfl⟩)
    · exact Or.inl ⟨m, hm, rfl⟩
    · exact Or.inr ⟨t, ht, r', hr', rfl⟩
  · rintro (⟨m, hm, rfl⟩ | ⟨t, ht, r', hr', rfl⟩)
    · exact Or.inl ⟨m, hm, rfl⟩
    · exact Or.inr ⟨t, ht, r', hr', rfl⟩

end Lemma.Ir
