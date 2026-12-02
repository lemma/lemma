module
public import Proofs.Encode.ProgramTable

/-! The occurrences of the nodes of trees of annotations: the Rust table of annotation nodes holds a
node for every occurrence of a node in a tree (a node is a part of at most one node, and the root
of at most one tree), so an occurrence is named by its path: the number of the tree, and the
position of the part at each step. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

theorem Ann.sizeOf_part (a : Ann) : ∀ p ∈ a.parts, sizeOf p < sizeOf a := by
  intro p hp
  cases a with
  | node r l n t ps =>
    simp only [Ann.parts] at hp
    have := List.sizeOf_lt_of_mem hp
    simp
    omega

/-- An occurrence of a tree: its path, and the tree. -/
abbrev Occ := List ℕ × Ann

/-- The parts of an occurrence, each at the next position of the path. -/
def Occ.kids (x : Occ) : List Occ := x.2.parts.zipIdx.map fun q => (x.1 ++ [q.2], q.1)

theorem Occ.mem_kids {x y : Occ} :
    y ∈ x.kids ↔ ∃ j, x.2.parts[j]? = some y.2 ∧ y.1 = x.1 ++ [j] := by
  obtain ⟨π, a⟩ := x
  obtain ⟨σ, b⟩ := y
  simp only [Occ.kids, List.mem_map, Prod.exists, Prod.mk.injEq, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨p, j, hj, rfl, rfl⟩
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨b, j, hj, rfl, rfl⟩

theorem Occ.kids_size {x y : Occ} (h : y ∈ x.kids) : sizeOf y.2 < sizeOf x.2 := by
  obtain ⟨j, hj, -⟩ := Occ.mem_kids.mp h
  exact Ann.sizeOf_part x.2 _ (List.mem_of_getElem? hj)

theorem Occ.kids_path {x y : Occ} (h : y ∈ x.kids) : ∃ j, y.1 = x.1 ++ [j] := by
  obtain ⟨j, -, hj⟩ := Occ.mem_kids.mp h
  exact ⟨j, hj⟩

theorem Occ.kids_inj {x y z : Occ} (hy : y ∈ x.kids) (hz : z ∈ x.kids) (h : y.1 = z.1) :
    y = z := by
  obtain ⟨j, hj, hj'⟩ := Occ.mem_kids.mp hy
  obtain ⟨k, hk, hk'⟩ := Occ.mem_kids.mp hz
  have h' := h
  rw [hj', hk'] at h'
  have : j = k := by simpa using h'
  subst this
  exact Prod.ext h (Option.some.inj (hj.symm.trans hk))

theorem Occ.kids_map_snd (x : Occ) : x.kids.map Prod.snd = x.2.parts := by
  simp [Occ.kids, Function.comp_def]

/-- The occurrence and the occurrences of its parts, at every depth. -/
def occs (x : Occ) : List Occ :=
  x :: (x.kids.attach.map fun y => occs y.1).flatten
termination_by sizeOf x.2
decreasing_by
  have := Occ.kids_size y.2
  omega

theorem occs_eq (x : Occ) : occs x = x :: x.kids.flatMap occs := by
  rw [occs]
  congr 1
  rw [List.flatMap_def]
  congr 1
  simp

theorem occs_self (x : Occ) : x ∈ occs x := by rw [occs_eq]; exact List.mem_cons_self

theorem mem_occs {x o : Occ} :
    o ∈ occs x ↔ o = x ∨ ∃ y ∈ x.kids, o ∈ occs y := by
  rw [occs_eq]
  simp [List.mem_flatMap]

/-- The occurrences of the parts of an occurrence are occurrences. -/
theorem occs_closed : ∀ (n : ℕ) (x : Occ), sizeOf x.2 = n →
    ∀ o ∈ occs x, ∀ y ∈ o.kids, y ∈ occs x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx o ho y hy
    rcases mem_occs.mp ho with rfl | ⟨z, hz, hoz⟩
    · exact mem_occs.mpr (Or.inr ⟨y, hy, occs_self y⟩)
    · exact mem_occs.mpr (Or.inr ⟨z, hz, ih _ (hx ▸ Occ.kids_size hz) z rfl o hoz y hy⟩)

/-- An occurrence of a tree is the root, or its path is longer. -/
theorem occs_path : ∀ (n : ℕ) (x : Occ), sizeOf x.2 = n →
    ∀ o ∈ occs x, o = x ∨ (x.1 <+: o.1 ∧ x.1.length < o.1.length) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx o ho
    rcases mem_occs.mp ho with rfl | ⟨z, hz, hoz⟩
    · exact Or.inl rfl
    · obtain ⟨j, hj⟩ := Occ.kids_path hz
      have hxz : x.1 <+: z.1 ∧ x.1.length < z.1.length := by
        rw [hj]
        exact ⟨List.prefix_append _ _, by simp⟩
      refine Or.inr ?_
      rcases ih _ (hx ▸ Occ.kids_size hz) z rfl o hoz with rfl | ⟨h1, h2⟩
      · exact hxz
      · exact ⟨hxz.1.trans h1, lt_trans hxz.2 h2⟩

/-- The path names the occurrence. -/
theorem occs_inj : ∀ (n : ℕ) (x : Occ), sizeOf x.2 = n →
    ∀ o₁ ∈ occs x, ∀ o₂ ∈ occs x, o₁.1 = o₂.1 → o₁ = o₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx o₁ h₁ o₂ h₂ hp
    rcases mem_occs.mp h₁ with rfl | ⟨y, hy, h₁y⟩
    · rcases mem_occs.mp h₂ with rfl | ⟨y', hy', h₂y⟩
      · rfl
      · exfalso
        obtain ⟨j, hj⟩ := Occ.kids_path hy'
        have hlen : y'.1.length ≤ o₂.1.length := by
          rcases occs_path _ y' rfl o₂ h₂y with rfl | ⟨_, h⟩
          · exact le_refl _
          · exact le_of_lt h
        rw [hj] at hlen
        have : o₁.1.length = o₂.1.length := by rw [hp]
        simp at hlen
        omega
    · rcases mem_occs.mp h₂ with rfl | ⟨y', hy', h₂y⟩
      · exfalso
        obtain ⟨j, hj⟩ := Occ.kids_path hy
        have hlen : y.1.length ≤ o₁.1.length := by
          rcases occs_path _ y rfl o₁ h₁y with rfl | ⟨_, h⟩
          · exact le_refl _
          · exact le_of_lt h
        rw [hj] at hlen
        have : o₁.1.length = o₂.1.length := by rw [hp]
        simp at hlen
        omega
      · obtain ⟨j, hj⟩ := Occ.kids_path hy
        obtain ⟨j', hj'⟩ := Occ.kids_path hy'
        have p₁ : y.1 <+: o₁.1 := by
          rcases occs_path _ y rfl o₁ h₁y with rfl | ⟨h, _⟩
          · exact List.prefix_refl _
          · exact h
        have p₂ : y'.1 <+: o₂.1 := by
          rcases occs_path _ y' rfl o₂ h₂y with rfl | ⟨h, _⟩
          · exact List.prefix_refl _
          · exact h
        rw [← hp] at p₂
        have hlen : y.1.length = y'.1.length := by rw [hj, hj']; simp
        have hyy : y.1 = y'.1 := by
          rcases List.prefix_of_prefix_length_le p₁ p₂ (le_of_eq hlen) with h
          exact h.eq_of_length hlen
        have : y = y' := Occ.kids_inj hy hy' hyy
        subst this
        exact ih _ (hx ▸ Occ.kids_size hy) y rfl o₁ h₁y o₂ h₂y hp

end Lemma.Link.Encode
