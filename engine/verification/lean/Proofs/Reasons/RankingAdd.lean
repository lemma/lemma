module
public import Proofs.Reasons.RankingFound

/-! The failures of the rows of a unit, joined by path with the flags or-ed (`add_one`, `add_found` of
`engine/src/core/plan/ranking_reasons.rs`). -/

@[expose] public section

namespace Lemma.Link

/-- A failure joins the failures found: the flag of the one at its path is or-ed, else it is added. -/
def addOne (fs : List (List Nat × Bool)) (f : List Nat × Bool) : List (List Nat × Bool) :=
  fs.map (fun g => (g.1, g.2 || (decide (g.1 = f.1) && f.2))) ++
    (if fs.any (fun g => decide (g.1 = f.1)) then [] else [f])

def addFound (fs : List (List Nat × Bool)) (more : List (List Nat × Bool)) :
    List (List Nat × Bool) :=
  more.foldl addOne fs

/-- The failures `fs` are those of the paths where `F` holds, with the flag `S`, in the
order `R` of the paths. -/
def Agg (R : List Nat → List Nat → Prop) (fs : List (List Nat × Bool)) (F S : List Nat → Prop) : Prop :=
  fs.Pairwise (fun a b => R a.1 b.1) ∧ (∀ g ∈ fs, F g.1 ∧ (g.2 = true ↔ S g.1)) ∧
    (∀ ns, F ns → ∃ b, (ns, b) ∈ fs) ∧ (∀ ns, S ns → F ns)

variable {R : List Nat → List Nat → Prop}

theorem addOne_agg {fs : List (List Nat × Bool)} {F S : List Nat → Prop} (h : Agg R fs F S)
    (f : List Nat × Bool) (hord : ¬ F f.1 → ∀ ns, F ns → R ns f.1) :
    Agg R (addOne fs f) (fun ns => F ns ∨ ns = f.1) (fun ns => S ns ∨ (ns = f.1 ∧ f.2 = true)) := by
  obtain ⟨hd, hm, hc, hs⟩ := h
  unfold addOne
  by_cases hex : fs.any (fun g => decide (g.1 = f.1)) = true
  · simp only [hex, ↓reduceIte, List.append_nil]
    obtain ⟨g0, hg0, hg0p⟩ : ∃ g ∈ fs, g.1 = f.1 := by
      simpa using hex
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact hd
    · intro g hg
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      obtain ⟨h1, h2⟩ := hm g' hg'
      simp only
      refine ⟨Or.inl h1, ?_⟩
      by_cases hp : g'.1 = f.1
      · simp [hp, h2]
      · simp [hp, h2]
    · intro ns hns
      rcases hns with hns | hns
      · obtain ⟨b, hb⟩ := hc ns hns
        exact ⟨_, List.mem_map.mpr ⟨(ns, b), hb, rfl⟩⟩
      · subst hns
        have hF : F g0.1 := (hm g0 hg0).1
        rw [hg0p] at hF
        obtain ⟨b, hb⟩ := hc _ hF
        exact ⟨_, List.mem_map.mpr ⟨(f.1, b), hb, rfl⟩⟩
    · rintro ns (hns | ⟨hns, -⟩)
      · exact Or.inl (hs ns hns)
      · exact Or.inr hns
  · have hnex : ∀ g ∈ fs, g.1 ≠ f.1 := by
      intro g hg hp
      apply hex
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨g, hg, hp⟩
    simp only [hex, Bool.false_eq_true, ↓reduceIte]
    have hmap : fs.map (fun g => (g.1, g.2 || (decide (g.1 = f.1) && f.2))) = fs := by
      conv_rhs => rw [← List.map_id fs]
      apply List.map_congr_left
      intro g hg
      simp [hnex g hg]
    rw [hmap]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hd, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      refine hord (fun present => ?_) _ (hm a ha).1
      obtain ⟨b', hb'⟩ := hc _ present
      exact hnex _ hb' rfl
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨h1, h2⟩ := hm g hg
        refine ⟨Or.inl h1, ?_⟩
        rw [h2]
        constructor
        · exact Or.inl
        · rintro (h | ⟨h, -⟩)
          · exact h
          · exact absurd h (hnex g hg)
      · simp only [List.mem_singleton] at hg
        subst hg
        refine ⟨Or.inr rfl, ?_⟩
        constructor
        · intro h; exact Or.inr ⟨rfl, h⟩
        · rintro (h | ⟨-, h⟩)
          · have := hs _ h
            obtain ⟨b, hb⟩ := hc _ this
            exact absurd rfl (hnex (_, b) hb)
          · exact h
    · intro ns hns
      rcases hns with hns | hns
      · obtain ⟨b, hb⟩ := hc ns hns
        exact ⟨b, List.mem_append.mpr (Or.inl hb)⟩
      · subst hns
        exact ⟨f.2, List.mem_append.mpr (Or.inr (by simp))⟩
    · rintro ns (hns | ⟨hns, -⟩)
      · exact Or.inl (hs ns hns)
      · exact Or.inr hns

theorem addFound_agg {fs : List (List Nat × Bool)} {F S : List Nat → Prop} (h : Agg R fs F S)
    (more : List (List Nat × Bool))
    (sorted : more.Pairwise fun a b => Lemma.Ir.PathBefore a.1 b.1)
    (hord : ∀ g ∈ more, ¬ F g.1 → ∀ ns,
      (F ns ∨ ∃ g' ∈ more, g'.1 = ns ∧ Lemma.Ir.PathBefore ns g.1) → R ns g.1) :
    Agg R (addFound fs more) (fun ns => F ns ∨ ∃ g ∈ more, g.1 = ns)
      (fun ns => S ns ∨ ∃ g ∈ more, g.1 = ns ∧ g.2 = true) := by
  induction more generalizing fs F S with
  | nil => simpa [addFound] using h
  | cons g more ih =>
    unfold addFound at ih ⊢
    simp only [List.foldl_cons]
    have hA1 := addOne_agg h g fun fresh ns present => hord g List.mem_cons_self fresh ns (.inl present)
    rw [List.pairwise_cons] at sorted
    have hA2 := ih hA1 sorted.2 (by
      intro g' mem fresh ns before
      refine hord g' (List.mem_cons_of_mem _ mem) (fun present => fresh (.inl present)) ns ?_
      rcases before with (present | rfl) | ⟨g'', mem'', same, lt⟩
      · exact .inl present
      · exact .inr ⟨g, List.mem_cons_self, rfl, sorted.1 g' mem⟩
      · exact .inr ⟨g'', List.mem_cons_of_mem _ mem'', same, lt⟩)
    refine ⟨hA2.1, fun x hx => ?_, fun ns hns => ?_, fun ns hns => ?_⟩
    · obtain ⟨a, b⟩ := hA2.2.1 x hx
      refine ⟨?_, ?_⟩
      · rcases a with (a | a) | ⟨g', hg', hg''⟩
        · exact Or.inl a
        · exact Or.inr ⟨g, by simp, a.symm⟩
        · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', hg''⟩
      · rw [b]
        constructor
        · rintro ((a | ⟨a1, a2⟩) | ⟨g', hg', hg''⟩)
          · exact Or.inl a
          · exact Or.inr ⟨g, by simp, a1.symm, a2⟩
          · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', hg''⟩
        · rintro (a | ⟨g', hg', h1, h2⟩)
          · exact Or.inl (Or.inl a)
          · rcases List.mem_cons.mp hg' with rfl | hg'
            · exact Or.inl (Or.inr ⟨h1.symm, h2⟩)
            · exact Or.inr ⟨g', hg', h1, h2⟩
    · apply hA2.2.2.1
      rcases hns with a | ⟨g', hg', hg''⟩
      · exact Or.inl (Or.inl a)
      · rcases List.mem_cons.mp hg' with rfl | hg'
        · exact Or.inl (Or.inr hg''.symm)
        · exact Or.inr ⟨g', hg', hg''⟩
    · have := hA2.2.2.2 ns (by
        rcases hns with a | ⟨g', hg', hg'', hg3⟩
        · exact Or.inl (Or.inl a)
        · rcases List.mem_cons.mp hg' with rfl | hg'
          · exact Or.inl (Or.inr ⟨hg''.symm, hg3⟩)
          · exact Or.inr ⟨g', hg', hg'', hg3⟩)
      rcases this with (a | a) | ⟨g', hg', hg''⟩
      · exact Or.inl a
      · exact Or.inr ⟨g, by simp, a.symm⟩
      · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', hg''⟩

end Lemma.Link
