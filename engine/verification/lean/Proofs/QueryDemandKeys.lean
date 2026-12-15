module
public import Proofs.QueryDemandDefs
public import Proofs.QueryRankWorldPathInv
public import Proofs.SiteInv

/-! The keys of the demand (part B3a): the rows of a prefix of a key are at most those of the key,
and the keys that a walk passes have fewer rows than the root it walks to (`rows_lt_root_app`,
`rows_lt_root_row`); a prefix of a site that ends at an instance is a site (`sited_prefix`); the
first root of a key is unique. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Demand

open QueryDepthW.Rank FramesSitedProof

/-! ## Rows -/

theorem rowsRev_le_cons (y : Nat) : ∀ r : List Nat, Key.rowsRev r ≤ Key.rowsRev (y :: r)
  | [] => by simp [Key.rowsRev]
  | z :: r => by
    rw [Ren.rowsRev_cons2]
    split
    · rename_i h
      obtain ⟨-, rfl⟩ := h
      rcases r with _ | ⟨x, r⟩
      · simp [Key.rowsRev]
      · rw [Ren.rowsRev_cons2]
        simp
    · exact le_refl _

theorem rowsRev_le_append (xs : List Nat) : ∀ ys : List Nat, Key.rowsRev xs ≤ Key.rowsRev (ys ++ xs)
  | [] => le_refl _
  | y :: ys => (rowsRev_le_append xs ys).trans (rowsRev_le_cons y _)

/-- The rows of a prefix of a key are at most those of the key. -/
theorem rows_le_prefix {a b : Key} (h : a <+: b) : Key.rows a ≤ Key.rows b := by
  obtain ⟨x, rfl⟩ := h
  unfold Key.rows
  rw [List.reverse_append, List.map_append]
  exact rowsRev_le_append _ _

/-- A prefix of `q ++ [s₁, s₂]` that ends in neither `s₁` nor `s₂` is a prefix of `q`. -/
theorem prefix_of_two {a q : Key} {s₁ s₂ : Segment} (h : a <+: q ++ [s₁, s₂])
    (h₁ : a.getLast? ≠ some s₁) (h₂ : a.getLast? ≠ some s₂) : a <+: q := by
  rcases Ren.prefix_cases h (List.prefix_append q [s₁, s₂]) with ha | ha
  · exact ha
  obtain ⟨t, rfl⟩ := ha
  have ht : t <+: [s₁, s₂] := (List.prefix_append_right_inj q).mp h
  rcases t with _ | ⟨x, t⟩
  · simp
  rcases t with _ | ⟨y, t⟩
  · have : x = s₁ := by simpa using ht
    subst this
    exact absurd (by simp) h₁
  · have hxy : x = s₁ ∧ y = s₂ ∧ t = [] := by
      obtain ⟨z, hz⟩ := ht
      simp at hz
      exact ⟨hz.1, hz.2.1, hz.2.2.1⟩
    obtain ⟨rfl, rfl, rfl⟩ := hxy
    exact absurd (by simp) h₂

/-- The key before an application on the way to a root has fewer rows than the root. -/
theorem rows_lt_root_app {κ q : Key} {n l : Nat}
    (h : κ ++ [.application n] <+: q ++ [.label l, .position 0]) :
    Key.rows κ < Key.rows (q ++ [.label l, .position 0]) := by
  have hq : κ ++ [.application n] <+: q := prefix_of_two h (by simp) (by simp)
  have h1 := rows_le_prefix ((List.prefix_append κ [.application n]).trans hq)
  rw [QueryFinitePattern.finP_rows_row]
  omega

/-- The key before a row on the way to a root has fewer rows than the root. -/
theorem rows_lt_root_row {κ q : Key} {n l l' j : Nat}
    (h : κ ++ [.label l', .position j] <+: q ++ [.label l, .position n]) :
    Key.rows κ < Key.rows (q ++ [.label l, .position n]) := by
  have h1 := rows_le_prefix h
  rw [QueryFinitePattern.finP_rows_row] at h1
  omega

/-! ## Sites -/

/-- A key that ends at an instance: the root, or after an application or a position. -/
def Boundary (a : Key) : Prop :=
  a = [] ∨ (∃ n, a.getLast? = some (.application n)) ∨ ∃ j, a.getLast? = some (.position j)

/-- A prefix of a site that ends at an instance is a site. -/
theorem site_boundary {P : Program} {ev : Evidence} {k : Key} {d : Nat} (h : Site P ev k d) :
    ∀ a b, k = a ++ b → Boundary a → ∃ d0, Site P ev a d0 := by
  induction h with
  | root =>
    intro a b he _
    have : a = [] := (List.append_eq_nil_iff.mp he.symm).1
    subst this
    exact ⟨_, .root⟩
  | @app p d n f args hs ha ih =>
    intro a b he hb
    rcases List.eq_nil_or_concat b with rfl | ⟨b0, x, rfl⟩
    · rw [List.append_nil] at he
      subst he
      exact ⟨f, .app hs ha⟩
    · have he' : p ++ [.application n] = (a ++ b0) ++ [x] := by simpa using he
      exact ih a b0 (List.append_inj' he' rfl).1 hb
  | @row p d0 l f j D m hs hD hm hg ht hj ih =>
    intro a b he hb
    rcases List.eq_nil_or_concat b with rfl | ⟨b0, x, rfl⟩
    · rw [List.append_nil] at he
      subst he
      exact ⟨f, .row hs hD hm hg ht hj⟩
    rcases List.eq_nil_or_concat b0 with rfl | ⟨b1, y, rfl⟩
    · have he' : (p ++ [.label l]) ++ [.position j] = a ++ [x] := by simpa using he
      have ha := (List.append_inj' he' rfl).1
      rcases hb with rfl | ⟨n, hn⟩ | ⟨j', hj'⟩
      · simp at ha
      · rw [← ha] at hn; simp at hn
      · rw [← ha] at hj'; simp at hj'
    · have he' : p ++ [.label l, .position j] = (a ++ b1) ++ [y, x] := by simpa using he
      exact ih a b1 (List.append_inj' he' rfl).1 hb

theorem matches_boundary {a q : Key} (h : Key.Matches a q) (hb : Boundary a) : Boundary q := by
  rcases hb with rfl | ⟨n, hn⟩ | ⟨j, hj⟩
  · cases h
    exact Or.inl rfl
  · rcases List.eq_nil_or_concat a with rfl | ⟨a0, s, rfl⟩
    · simp at hn
    obtain ⟨q0, y, rfl, -, hy⟩ := RKP.matches_snoc (by simpa using h)
    simp at hn
    subst hn
    have : Segment.application n = y := by simpa [Segment.Matches] using hy
    subst this
    exact Or.inr (Or.inl ⟨n, by simp⟩)
  · rcases List.eq_nil_or_concat a with rfl | ⟨a0, s, rfl⟩
    · simp at hj
    obtain ⟨q0, y, rfl, -, hy⟩ := RKP.matches_snoc (by simpa using h)
    simp at hj
    subst hj
    refine Or.inr (Or.inr ?_)
    rcases j with _ | j
    · obtain ⟨j', rfl, -⟩ := hy
      exact ⟨j', by simp⟩
    · have : Segment.position (j + 1) = y := by simpa [Segment.Matches] using hy
      subst this
      exact ⟨j + 1, by simp⟩

/-- A prefix of a key at a site that ends at an instance is at a site. -/
theorem sited_prefix {w : World} {a b : Key} (h : Sited w (a ++ b)) (hb : Boundary a) :
    Sited w a := by
  obtain ⟨q, dd, hm, hs⟩ := h
  have hm1 : Key.Matches a (q.take a.length) := by
    have := List.forall₂_take a.length hm
    simpa [Key.Matches] using this
  have hq : q = q.take a.length ++ q.drop a.length := (List.take_append_drop _ _).symm
  have hS := (Ctx.sitesRight w.ctx _ _).mp hs
  rw [hq] at hS
  obtain ⟨d0, hs0⟩ := site_boundary hS _ _ rfl (matches_boundary hm1 hb)
  exact ⟨_, d0, hm1, (Ctx.sitesRight w.ctx _ _).mpr hs0⟩

theorem sited_app {w : World} {κ : Key} {n : Nat} (h : Sited w (κ ++ [.application n])) :
    Sited w κ := by
  obtain ⟨q, dd, hm, hs⟩ := h
  obtain ⟨q0, rfl, hm0⟩ := RKP.matches_app hm
  obtain ⟨d0, l, args, hs0, -⟩ := site_app_inv (Ctx.sitesRight w.ctx) hs
  exact ⟨q0, d0, hm0, hs0⟩

theorem sited_row {w : World} {κ : Key} {l j : Nat} (h : Sited w (κ ++ [.label l, .position j])) :
    Sited w κ := by
  obtain ⟨q, dd, hm, hs⟩ := h
  obtain ⟨q0, j', rfl, hm0⟩ := RKP.matches_row hm
  obtain ⟨d0, D, m, hs0, -⟩ := site_row_inv (Ctx.sitesRight w.ctx) hs
  exact ⟨q0, d0, hm0, hs0⟩

/-! ## Roots on a key -/

theorem RootAt.le_length {k : Key} {n : Nat} (h : RootAt k n) : n ≤ k.length := by
  obtain ⟨h2, l, -, hp⟩ := h
  have := (List.getElem?_eq_some_iff.mp hp).1
  omega

theorem FirstRoot.unique {k : Key} {s n n' : Nat} (h : FirstRoot k s n) (h' : FirstRoot k s n') :
    n = n' :=
  le_antisymm (h.2.2 n' h'.1 h'.2.1) (h'.2.2 n h.1 h.2.1)

/-- The root of length `n` of a key: its first `n` parts, ending in a label and the position `0`. -/
theorem RootAt.take {k : Key} {n : Nat} (h : RootAt k n) :
    ∃ q l, k.take n = q ++ [.label l, .position 0] := by
  obtain ⟨h2, l, hl, hp⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨k.take m, l, ?_⟩
  rw [List.take_add_one, List.take_add_one]
  simp only [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega] at hl hp
  rw [hl, hp]
  simp

end Demand

end Lemma.Ir
