module
public import Proofs.Query.RoomCountPlaces
public import Proofs.QueryRoomCount

/-! Layer 9 of the room (route B), G14, gap 3 of lc-run-8 (`Ens` finite): **no measure is needed**.
The count of G14 (`room_le_bound`) asks its set to be finite, but the set is finite already when
`liftP` is injective on it and its lifted places are among the finitely many places that the bound
counts (`rootPlaces`, `sizeOfPlaces`): `finLe_bound` is `room_le_bound` in the `FinLe` form of
`PlaceCounts`, without the premise. And the places that the run ensures have ids (`ids_of_ens`), so
once the places of the table fit (`places_fit`, from `PlaceCounts`), `Ens` is finite
(`ens_finite_of_fit`): the premise `hE` of `univ` follows from the counts. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof

/-- **`room_le_bound` in the `FinLe` form, with no premise of finiteness**: a set of places on
which `liftP` is injective and whose lifted places the bound counts is held by a finset of at most
`P.bound A N` places. -/
theorem finLe_bound (P : Program) (A : Annotations) (N : Nat) (M : Memo)
    (I : Nat → Finset Instance) (X : Set Place) (hinj : Set.InjOn liftP X)
    (hI : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D →
      (I d).card ≤ P.framesOf A N d)
    (hn : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
      ∀ n ∈ rootNodes M (I d) (P.framesOf A N d) ro, n.2.2.2.2.card ≤ n.2.1)
    (hX : ∀ π ∈ X, liftP π ∈ BoundProof.rootPlaces P A N M I ∨ liftP π ∈ sizeOfPlaces P I) :
    FinLe X (P.bound A N) := by
  have himg : (liftP '' X).Finite := by
    refine (BoundProof.rootPlaces P A N M I ++ sizeOfPlaces P I).toFinset.finite_toSet.subset ?_
    rintro _ ⟨π, hπ, rfl⟩
    simp only [List.coe_toFinset, List.mem_append]
    exact hX π hπ
  have hfin : X.Finite := Set.Finite.of_finite_image himg hinj
  refine ⟨hfin.toFinset, fun π hπ => hfin.mem_toFinset.mpr hπ, ?_⟩
  rw [← Set.ncard_eq_toFinset_card X hfin]
  exact room_le_bound P A N M I X hfin hinj hI hn hX

/-- **A set held by a finset is finite.** -/
theorem FinLe.finite {S : Set Place} {n : Nat} (h : FinLe S n) : S.Finite := by
  obtain ⟨s, hs, -⟩ := h
  exact s.finite_toSet.subset fun π hπ => hs π hπ

/-- **The places the run ensures are finitely many once the places of the table fit**
(`places_fit`): they have ids (`ids_of_ens`). -/
theorem ens_finite_of_fit {k : RunKind} {w : World} {ch : Key → Key} {π₀ : Place}
    {rec : Place → ARec → Prop} {n : Nat} (h : FinLe {π | Ids k w ch π₀ rec π} n) :
    {σ | Ens k w ch π₀ σ}.Finite :=
  h.finite.subset fun _ hσ => ids_of_ens (rec := rec) hσ

end Lemma.Link.RoomCount
