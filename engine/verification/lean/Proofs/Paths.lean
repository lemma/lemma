module
public import Specification.Ir.Theorems

/-! The first row of a path that the request has no key for is one. -/

@[expose] public section

namespace Lemma.Ir

/-- The first row on a path that the request has no key for is unique. -/
theorem missing_unique {c : Ctx} {p p' rest rest' : Key} {l l' j j' : Nat} (hm : c.PathMade p)
    (hm' : c.PathMade p') (hr : c.req (p ++ [.label l]) = none)
    (hr' : c.req (p' ++ [.label l']) = none)
    (h : p ++ [.label l, .position j] ++ rest = p' ++ [.label l', .position j'] ++ rest') :
    p = p' ∧ l = l' ∧ j = j' ∧ rest = rest' := by
  have h2 : p ++ ([.label l, .position j] ++ rest) = p' ++ ([.label l', .position j'] ++ rest') := by
    simpa using h
  rcases List.append_eq_append_iff.mp h2 with ⟨a', hp', ha⟩ | ⟨a', hp, ha⟩
  · cases a' with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hp' ha
      subst hp'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
      exact ⟨rfl, rfl, rfl, rfl⟩
    | cons x a'' =>
      simp only [List.cons_append, List.cons.injEq] at ha
      obtain ⟨rfl, ha⟩ := ha
      cases a'' with
      | nil => simp at ha
      | cons y a''' =>
        simp only [List.cons_append, List.cons.injEq] at ha
        obtain ⟨rfl, ha⟩ := ha
        obtain ⟨n, hn, -⟩ := hm' p l j a''' (by rw [hp']; simp)
        rw [hr] at hn
        cases hn
  · cases a' with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hp ha
      subst hp
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
      exact ⟨rfl, rfl, rfl, rfl⟩
    | cons x a'' =>
      simp only [List.cons_append, List.cons.injEq] at ha
      obtain ⟨rfl, ha⟩ := ha
      cases a'' with
      | nil => simp at ha
      | cons y a''' =>
        simp only [List.cons_append, List.cons.injEq] at ha
        obtain ⟨rfl, ha⟩ := ha
        obtain ⟨n, hn, -⟩ := hm p' l' j' a''' (by rw [hp]; simp)
        rw [hr'] at hn
        cases hn

end Lemma.Ir
