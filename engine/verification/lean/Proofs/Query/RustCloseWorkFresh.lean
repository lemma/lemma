module
public import Proofs.Query.RustCloseLoopInv

/-! Part of goal 5 (route B), rd-run-27: **the pairs a visit pushes are distinct and new**
(`workMet_fresh`). `meet` pushes a pair (node, place) only when it adds the place to the node
(machine.rs `meet`: `places[node].insert(id)` returns whether it was new), so the pairs pushed by
one visit are as many as the places it met (`WorkMet`), and each is a place met in its node; with
the places of each node distinct, they are distinct and none is a place met before. This is what
keeps the work list without duplicates (`CloseInvL.wnd`) and one `given` per visited pair
(`CloseInvL.gone`, `CloseInvL.gwork`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Ir

/-- The places met counted by `pcount` are the pairs of `metPairs`, when the places of each node
are distinct. -/
theorem pcount_eq_card {a : AClosed} (hpa : ∀ n, n < a.nodes → (a.places n).Nodup) :
    pcount a = (metPairs a).card := by
  unfold pcount metPairs
  rw [Finset.card_sigma]
  refine Finset.sum_congr rfl fun n hn => ?_
  exact (List.toFinset_card_of_nodup (hpa n (Finset.mem_range.mp hn))).symm

/-- **The pairs pushed by a visit are distinct and new**: from `WorkMet` (as many pairs as places
met, each a place met in its node, every new place met has one), the places of `ps'` distinct and
the places of each node distinct. -/
theorem workMet_fresh {ps' : List Place} (hnd : ps'.Nodup) {a a' : AClosed}
    {wk wk' : List (Usize × Usize)} (hAE : AExt a a')
    (hpa : ∀ n, n < a.nodes → (a.places n).Nodup)
    (hpa' : ∀ n, n < a'.nodes → (a'.places n).Nodup) (h : WorkMet ps' wk wk' a a') :
    ∃ xs, wk' = wk ++ xs ∧ xs.Nodup ∧ ∀ x ∈ xs, ∀ σ, ps'[x.2.val]? = some σ →
      ¬ (x.1.val < a.nodes ∧ σ ∈ a.places x.1.val) := by
  obtain ⟨xs, hw, hpc, hx3, hx4⟩ := h
  have hsub : metPairs a ⊆ metPairs a' := by
    rintro ⟨n, σ⟩ hx
    simp only [metPairs, Finset.mem_sigma, Finset.mem_range, List.mem_toFinset] at hx ⊢
    exact ⟨lt_of_lt_of_le hx.1 hAE.nodes, (hAE.old n hx.1).2.2.subset hx.2⟩
  let f : Usize × Usize → Option ((_ : Nat) × Place) := fun x =>
    (ps'[x.2.val]?).map fun σ => ⟨x.1.val, σ⟩
  have hinj : Set.InjOn f {x | x ∈ xs} := by
    intro q hq q' hq' he
    obtain ⟨-, σ, hσ, -⟩ := hx3 q hq
    obtain ⟨-, σ', hσ', -⟩ := hx3 q' hq'
    simp only [f, hσ, hσ', Option.map_some, Option.some.injEq, Sigma.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    have h2' : σ = σ' := eq_of_heq h2
    subst h2'
    exact Prod.ext (UScalar.eq_of_val_eq h1) (UScalar.eq_of_val_eq (ps_inj hnd hσ hσ'))
  set S := (metPairs a' \ metPairs a).image some with hSdef
  have hS : S ⊆ xs.toFinset.image f := by
    intro y hy
    obtain ⟨⟨n, σ⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
    simp only [metPairs, Finset.mem_sigma, Finset.mem_range, List.mem_toFinset] at hp1 hp2
    rcases hx4 n σ hp1.1 hp1.2 with hold | ⟨x, hx, hx1, hx2⟩
    · exact absurd hold hp2
    · refine Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, ?_⟩
      simp only [f, hx2, Option.map_some, hx1]
  have hcS : S.card = xs.length := by
    rw [Finset.card_image_of_injective _ (Option.some_injective _),
      Finset.card_sdiff_of_subset hsub, ← pcount_eq_card hpa', ← pcount_eq_card hpa, hpc]
    omega
  have hci : (xs.toFinset.image f).card = xs.toFinset.card :=
    Finset.card_image_of_injOn fun q hq q' hq' => hinj (List.mem_toFinset.mp hq)
      (List.mem_toFinset.mp hq')
  have hle : xs.toFinset.card ≤ xs.length := List.toFinset_card_le xs
  have hge := Finset.card_le_card hS
  have hnd' : xs.Nodup := by
    have hd : xs.dedup.length = xs.length := by
      rw [← List.card_toFinset]; omega
    rw [← (List.dedup_sublist xs).eq_of_length hd]
    exact List.nodup_dedup xs
  have heq : S = xs.toFinset.image f := Finset.eq_of_subset_of_card_le hS (by omega)
  refine ⟨xs, hw, hnd', fun x hx σ hσ hold => ?_⟩
  have hm : f x ∈ S := heq ▸ Finset.mem_image_of_mem f (List.mem_toFinset.mpr hx)
  simp only [f, hσ, Option.map_some, hSdef, Finset.mem_image, Option.some.injEq] at hm
  obtain ⟨p, hp, rfl⟩ := hm
  have := (Finset.mem_sdiff.mp hp).2
  simp only [metPairs, Finset.mem_sigma, Finset.mem_range, List.mem_toFinset] at this
  exact this hold

/-- A `given` of a place met in a node is at that node and place, and there is at most one. -/
theorem givenAt_one (w : World) (a : AClosed) (n : Nat) (π : Place) :
    givenAt w a n π = [] ∨ ∃ g, givenAt w a n π = [g] ∧ g.node = n ∧ g.place = π := by
  unfold givenAt
  split
  · split
    · exact Or.inr ⟨_, rfl, rfl, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem givenAt_mem {w : World} {a : AClosed} {n : Nat} {π : Place} {g : AGiven}
    (hg : g ∈ givenAt w a n π) : g.node = n ∧ g.place = π := by
  rcases givenAt_one w a n π with h | ⟨g', h, h1, h2⟩
  · rw [h] at hg; cases hg
  · rw [h, List.mem_singleton] at hg; subst hg; exact ⟨h1, h2⟩

end Lemma.Link.QueryClose
