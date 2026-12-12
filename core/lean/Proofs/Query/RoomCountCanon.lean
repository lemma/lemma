module
public import Proofs.Query.RoomCountLegitEns
public import Proofs.Query.RoomCountLift

/-! Layer 9 of the room (route B), G14 for `query`: **the field `canon` of `PlaceCounts` from the
cover of the bound**. `liftP` is injective on the canonical places of the table (`KCanon ⊆ Ids`,
`ids_liftP_injOn`), so `finLe_bound` holds them by a finset of at most `P.bound A N ≤ Dc` places
once the instances `I` and the memo `M` of the bound are given with the three premises of
`room_le_bound` (`hI`, `hn`, the cover `hX`): gap 4 of lc-run-8 is exactly those premises
(`canon_widening`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank

/-- A set held by a finset of at most `m` places is held by one of at most `n ≥ m`. -/
theorem FinLe.le {S : Set Place} {m n : Nat} (h : FinLe S m) (hmn : m ≤ n) : FinLe S n := by
  obtain ⟨s, hs, hsc⟩ := h
  exact ⟨s, hs, hsc.trans hmn⟩

/-- **`canon` of `PlaceCounts` for `query`**, from the instances `I` and the memo `M` of the bound:
the canonical places of the table of `query` from an entry of the answer of `total` are held by a
finset of at most `Dc` places when `I` has at most `framesOf` instances per definition (`hI`), the
nodes of `M` at most their frames (`hn`), and the lifted canonical places are places the bound
counts (`hX`). -/
theorem canon_widening {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    {ch : Key → Key} {rec : Place → ARec → Prop} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hch : ClassChoice (c.widening A L) ch)
    (hrec : ∀ σ a, GoodP (c.widening A L) A σ → HoldF (Legit (c.widening A L)) σ.frame →
      rec σ a → ∀ π ∈ a.reads ++ a.families, GoodP (c.widening A L) A π ∧
        HoldF (Legit (c.widening A L)) π.frame)
    (M : Memo) (I : Nat → Finset Instance)
    (hI : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      (I d).card ≤ c.prog.framesOf A L.rows d)
    (hn : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes M (I d) (c.prog.framesOf A L.rows d) ro,
        n.2.2.2.2.card ≤ n.2.1)
    (hX : ∀ π ∈ KCanon .query (c.widening A L) ch e.place rec,
      liftP π ∈ rootPlaces c.prog A L.rows M I ∨ liftP π ∈ sizeOfPlaces c.prog I) :
    FinLe (KCanon .query (c.widening A L) ch e.place rec) (Dc c.prog A L.rows) := by
  have E := env_widening hS
  have hinj := ids_liftP_injOn (k := .query) E hch (changes_widening hS) hrec
    (answer_good_widening hS (chOf c A L) hT e he) (entry_legit_widening hS hT he)
  have hsub : KCanon .query (c.widening A L) ch e.place rec ⊆
      {π | Ids .query (c.widening A L) ch e.place rec π} := fun _ hπ => hπ.1
  refine (finLe_bound c.prog A L.rows M I _ (hinj.mono hsub) hI hn hX).le ?_
  simp only [Dc, Cm]
  omega

end Lemma.Link.RoomCount
