module
public import Specification.Ir.Plan

/-! The application with a name in a definition (`Program.application`) is the first of the
applications with that name in the order of the search (`Program.applicationsAt`), and these are
the applications of `Program.ApplicationAt`. -/

@[expose] public section

namespace Lemma.Ir

/-- The applications in the order of the search are those of `Program.ApplicationAt`. -/
theorem Program.mem_applicationsAt {P : Program} {A : Annotations} {d n : Nat}
    {x : Option Nat × Expr} : x ∈ P.applicationsAt A d n ↔ P.ApplicationAt A d n x.1 x.2 := by
  unfold Program.applicationsAt Program.ApplicationAt
  constructor
  · intro h
    split at h
    · simp at h
    · rename_i D hD
      obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp h
      obtain ⟨o, ho, hxo⟩ := List.mem_filterMap.mp hx
      refine ⟨D, hD, r, hr, ?_⟩
      split at hxo
      · rename_i f n' args hb he
        split at hxo
        · rename_i hn
          subst hn
          obtain rfl := Option.some.inj hxo
          exact ⟨rfl, o, ho, hb, he, f, args, rfl⟩
        · cases hxo
      · cases hxo
  · rintro ⟨D, hD, r, hr, hl, o, ho, hb, he, f, args, hx⟩
    rw [hD]
    refine List.mem_flatMap.mpr ⟨r, hr, List.mem_filterMap.mpr ⟨o, ho, ?_⟩⟩
    rw [hb, he, hx]
    simp only [↓reduceIte, Option.some.injEq]
    exact Prod.ext hl hx.symm

/-- The application with a name in a definition is an application with that name in it. -/
theorem Program.application_at {P : Program} {A : Annotations} {d n : Nat} {l : Option Nat}
    {e : Expr} (h : P.application A d n = some (l, e)) : P.ApplicationAt A d n l e :=
  Program.mem_applicationsAt.mp (List.mem_of_head? h)

/-- A definition with an application of a name has the application with that name. -/
theorem Program.application_isSome {P : Program} {A : Annotations} {d n : Nat} {l : Option Nat}
    {e : Expr} (h : P.ApplicationAt A d n l e) : ∃ x, P.application A d n = some x := by
  have hm : (l, e) ∈ P.applicationsAt A d n := Program.mem_applicationsAt.mpr h
  unfold Program.application
  cases hl : P.applicationsAt A d n with
  | nil => rw [hl] at hm; cases hm
  | cons x xs => exact ⟨x, rfl⟩

end Lemma.Ir
