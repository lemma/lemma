import Proofs.ValidRankingPlaces

/-! Part 4 of `TreesValid`: a ranking, written with numbers of the program. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.ValidRanking

open Specification Arranging ir.program Valid

/-- A level of the ranking is written for a rank and a layer. Ranks of terms are odd, those of implicit
parameters and of units are even: so they are between those of terms. -/
structure LevelAt (c₁ c₂ : Nat → Nat) (l : planning.ranking.Level) (v : Nat × Nat) : Prop where
  rank : l.rank.val = 2 * c₁ v.1 + 1
  layer : l.layer.val = c₂ v.2

/-- A ranking is written for the levels of nodes, the heights of scopes, and a ranking of the meaning. -/
structure RanksAt (p : Program) (P : Meaning.Program) (R : Meaning.Ranking) (level : Nat → Nat × Nat)
    (heights : Nat → List (Nat × Nat)) (c₁ c₂ : Nat → Nat) (rk : Specification.Ranking) : Prop where
  terms : ∀ e, e < p.terms.val.length → ∃ l, rk.terms.val[e]? = some l ∧ LevelAt c₁ c₂ l (level e)
  scopes : ∀ σ, σ < p.scopes.val.length → (heights σ).length ≤ Usize.max →
    ∃ ls, rk.«variables».val[σ]? = some ls ∧ List.Forall₂ (LevelAt c₁ c₂) ls.val (heights σ)
  implicits : ∀ g, g < p.implicits.val.length → ∃ i, rk.implicits.val[g]? = some i ∧
    i.rank.val = 2 * c₁ (R.implicit g + 1) ∧ (i.applied = true ↔ Meaning.Applied P g)
  units : ∀ (F : Nat) y, p.families.val[F]? = some y → ∃ rs, rk.units.val[F]? = some rs ∧
    ∀ u, u < y.units.val.length → ∃ r, rs.val[u]? = some r ∧ r.val = 2 * c₁ (R.unit F u + 1)

theorem usize_of {n : Nat} (h : n ≤ Usize.max) : ∃ u : Usize, u.val = n :=

  ⟨UScalar.ofNatCore n (by scalar_tac), by simp⟩

theorem vec_of {B : Type} (l : List B) :
    ∃ v : alloc.vec.Vec B, l.length ≤ Usize.max → v.val = l := by
  by_cases h : l.length ≤ Usize.max
  · exact ⟨alloc.vec.Vec.from l h, fun _ => alloc.vec.Vec.from_val l h⟩
  · exact ⟨alloc.vec.Vec.new B, fun h' => absurd h' h⟩

theorem ranks_exist (p : Program) (P : Meaning.Program) (R : Meaning.Ranking)
    (level : Nat → Nat × Nat) (heights : Nat → List (Nat × Nat)) {c₁ c₂ : Nat → Nat}
    (h₁ : ∀ a, 2 * c₁ a + 1 ≤ Usize.max) (h₂ : ∀ a, c₂ a ≤ Usize.max) :
    ∃ rk, RanksAt p P R level heights c₁ c₂ rk := by
  classical
  choose odd hodd using fun a => usize_of (h₁ a)
  choose layer hlayer using fun a => usize_of (h₂ a)
  choose even heven using fun a => usize_of (n := 2 * c₁ a) (by have := h₁ a; omega)
  let lv : Nat × Nat → planning.ranking.Level := fun v => ⟨odd v.1, layer v.2⟩
  have hlv : ∀ v, LevelAt c₁ c₂ (lv v) v := fun v => ⟨hodd v.1, hlayer v.2⟩
  obtain ⟨terms, hterms⟩ := vec_of ((List.range p.terms.val.length).map fun e => lv (level e))
  choose scope hscope using fun σ => vec_of ((heights σ).map lv)
  obtain ⟨scopes, hscopes⟩ := vec_of ((List.range p.scopes.val.length).map scope)
  obtain ⟨implicits, himplicits⟩ := vec_of ((List.range p.implicits.val.length).map fun g =>
    (⟨even (R.implicit g + 1), decide (Meaning.Applied P g)⟩ : planning.ranking.ImplicitRank))
  choose unit hunit using fun F : Nat => vec_of ((List.range
    ((p.families.val[F]?.map fun y => y.units.val.length).getD 0)).map fun u => even (R.unit F u + 1))
  obtain ⟨units, hunits⟩ := vec_of ((List.range p.families.val.length).map unit)
  have get : ∀ {B : Type} {n i : Nat} {g : Nat → B}, i < n →
      ((List.range n).map g)[i]? = some (g i) := by
    intro B n i g hi
    rw [List.getElem?_map, List.getElem?_range hi]
    rfl
  refine ⟨⟨terms, scopes, implicits, units⟩, ⟨fun e he => ?_, fun σ hσ hl => ?_, fun g hg => ?_,
    fun F y hy => ?_⟩⟩
  · refine ⟨lv (level e), ?_, hlv _⟩
    simp only
    rw [hterms (by simp)]
    exact get he
  · refine ⟨scope σ, ?_, ?_⟩
    · simp only
      rw [hscopes (by simp)]
      exact get hσ
    · rw [hscope σ (by simpa using hl), List.forall₂_map_left_iff]
      exact List.forall₂_same.mpr fun v _ => hlv v
  · refine ⟨⟨even (R.implicit g + 1), decide (Meaning.Applied P g)⟩, ?_, heven _, by simp⟩
    simp only
    rw [himplicits (by simp)]
    exact get hg
  · have hF := (List.getElem?_eq_some_iff.mp hy).1
    refine ⟨unit F, ?_, fun u hu => ⟨even (R.unit F u + 1), ?_, heven _⟩⟩
    · simp only
      rw [hunits (by simp)]
      exact get hF
    · rw [hunit F (by simp [hy])]
      exact get (by simpa [hy] using hu)

end Lemma.Proofs.ValidRanking
