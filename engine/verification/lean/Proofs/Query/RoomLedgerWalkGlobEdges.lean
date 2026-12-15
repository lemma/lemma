module
public import Proofs.Query.RustWorldGlobalMemo
public import Proofs.QueryDemandReached
public import Proofs.QueryDemandOrderClass

/-! The room of the walks, route B, layer 5 (rw-run-6, `GlobCountL` (a)): **the edges of a
`Globals` are at most the roots they go to.**

An edge `(F, rel, F')` of a `Globals` (`EdgesWf`, `EdgesFirstMet`) is fixed by the root `F ++ rel`
it reaches: `F` is the empty key or the longest root of `F ++ rel` shorter than it (the path of an
edge has a root after its start only at its end), and `F'` is the first root of `T` of the class
of `F ++ rel` (`OneClass`, `oneClass_iff`). So distinct edges reach distinct roots (`edge_inj`),
and a `Globals` whose edges are distinct (`made.insert`, world.rs 1630) has at most as many edges
as there are roots it reaches (`edges_length_le`). -/

@[expose] public section

namespace Lemma.Link.QueryWorld

open Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Ren

variable {w : World} {A : Annotations} {L : Limits}

/-- The start of an edge, when it is a root, is a root of the key the edge reaches. -/
theorem edge_start_root {F rel : Key} (h : F = [] ∨ ∃ dd, IsRoot w F dd) (hF : F ≠ []) :
    RootAt (F ++ rel) F.length := by
  rcases h with h | ⟨dd, h⟩
  · exact absurd h hF
  · exact (rootAt_of_prefix h (List.prefix_append F rel)).1

/-- A root of a key has a positive length. -/
theorem rootAt_pos {k : Key} {n : Nat} (h : RootAt k n) : 0 < n := by
  have := h.1
  omega

/-- **The start of an edge is fixed by the root it reaches**: two edges `(F, rel, _)` and
`(F₂, rel₂, _)` of a `Globals` with `F ++ rel = F₂ ++ rel₂` have `F = F₂`. -/
theorem edge_start_eq {T : List Key} {E : List (Key × Key × Key)} (hEw : EdgesWf w E)
    (hEF : EdgesFirstMet w T E) {F rel F' F₂ rel₂ F₂' : Key} (he : (F, rel, F') ∈ E)
    (he₂ : (F₂, rel₂, F₂') ∈ E) (hK : F ++ rel = F₂ ++ rel₂) : F = F₂ := by
  have hr := hEw.2 _ he
  have hr₂ := hEw.2 _ he₂
  have hs := (hEw.1 F rel F' he).1
  have hs₂ := (hEw.1 F₂ rel₂ F₂' he₂).1
  have hm := (hEF F rel F' he).2
  have hm₂ := (hEF F₂ rel₂ F₂' he₂).2
  simp only at hr hr₂
  have hlt : F.length < (F ++ rel).length := by
    simp only [List.length_append]
    have := List.length_pos_iff.mpr hr
    omega
  have hlt₂ : F₂.length < (F₂ ++ rel₂).length := by
    simp only [List.length_append]
    have := List.length_pos_iff.mpr hr₂
    omega
  -- no root of the key strictly between the start of one edge and its end
  have hle : F₂.length ≤ F.length := by
    by_contra hc
    by_cases hF₂ : F₂ = []
    · subst hF₂
      simp at hc
    · have h1 : RootAt (F ++ rel) F₂.length := hK ▸ edge_start_root hs₂ hF₂
      have := hm F₂.length h1 (by omega)
      rw [hK] at this
      omega
  have hle₂ : F.length ≤ F₂.length := by
    by_contra hc
    by_cases hF : F = []
    · subst hF
      simp at hc
    · have h1 : RootAt (F₂ ++ rel₂) F.length := hK ▸ edge_start_root hs hF
      have := hm₂ F.length h1 (by omega)
      rw [← hK] at this
      omega
  have hl : F.length = F₂.length := le_antisymm hle₂ hle
  have h1 : (F ++ rel).take F.length = F := List.take_left' rfl
  have h2 : (F₂ ++ rel₂).take F₂.length = F₂ := List.take_left' rfl
  rw [← h1, ← h2, hK, hl]

/-- **An edge of a `Globals` is fixed by the root it reaches** (`F ++ rel`). -/
theorem edge_inj (E0 : Env w A L) {T : List Key} {E : List (Key × Key × Key)}
    (hEw : EdgesWf w E) (hEF : EdgesFirstMet w T E) {e e₂ : Key × Key × Key} (he : e ∈ E)
    (he₂ : e₂ ∈ E) (hK : e.1 ++ e.2.1 = e₂.1 ++ e₂.2.1) : e = e₂ := by
  obtain ⟨F, rel, F'⟩ := e
  obtain ⟨F₂, rel₂, F₂'⟩ := e₂
  simp only at hK
  have hF : F = F₂ := edge_start_eq hEw hEF he he₂ hK
  subst hF
  have hrel : rel = rel₂ := List.append_cancel_left hK
  subst hrel
  obtain ⟨dd, hc⟩ := (hEw.1 F rel F' he).2
  obtain ⟨dd₂, hc₂⟩ := (hEw.1 F rel F₂' he₂).2
  have hk : SameKey w (F ++ rel) F' := (oneClass_iff E0 hc.root1 hc.root2).mp hc
  have hk₂ : SameKey w (F ++ rel) F₂' := (oneClass_iff E0 hc₂.root1 hc₂.root2).mp hc₂
  have hkk : SameKey w F' F₂' := sameKey_trans (sameKey_symm hk) hk₂
  have h1 := (hEF F rel F' he).1
  have h2 := (hEF F rel F₂' he₂).1
  rw [sameKey_pred hkk, h2] at h1
  simp only [Option.some.injEq] at h1
  rw [h1]

/-- **The edges of a `Globals` are at most the roots they reach**: distinct edges (`EdgesWf`,
`EdgesFirstMet`) each reaching a root of `S` are at most `S.card`. -/
theorem edges_length_le (E0 : Env w A L) {T : List Key} {E : List (Key × Key × Key)}
    (hEw : EdgesWf w E) (hEF : EdgesFirstMet w T E) (hn : E.Nodup) {S : Finset Key}
    (hS : ∀ e ∈ E, e.1 ++ e.2.1 ∈ S) : E.length ≤ S.card := by
  have hmn : (E.map fun e => e.1 ++ e.2.1).Nodup :=
    hn.map_on fun e he e₂ he₂ hK => edge_inj E0 hEw hEF he he₂ hK
  have hsub : (E.map fun e => e.1 ++ e.2.1).toFinset ⊆ S := by
    intro k hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    exact hS e he
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hmn, List.length_map] at this
  exact this

end Lemma.Link.QueryWorld
