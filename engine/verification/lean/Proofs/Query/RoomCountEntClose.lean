module
public import Proofs.Query.RoomCountEntCount
public import Proofs.Query.RoomCountEntRoots

/-! The entry-count field of the closure ledger. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.FrameHold
  Lemma.Ir.OutcomeChain ThunkProv

variable {w : World} {A : Annotations} {L : Limits}

/-- Discharge the closure's entry count from the origins maintained by the route loop. -/
theorem ents_of_entryOrigin (E : Demand.Env w A L) (V : ChWorld w A L)
    (hpin : OutcomeChain.PinW w A)
    (hz : ∀ k, w.ctx.req k ≠ none → Segment.position 0 ∉ k)
    {r : Key → Option ReqVal} (hreq : ReqRowsIn r L.rows)
    {T : List Key} (hG : GoodMet w T) {X : Finset Key}
    (hX : RootsWay w A r (firstMet w T) X) (hsite : ∀ R ∈ X, Sited w R)
    {s : Finset Place} (hs : ∀ π ∈ s, GoodP w A π ∧ HoldF (CW w A) π.frame)
    {base : Nat → Key} {entry : Nat → Option Place} {nodes : Nat} {met : Nat → Place → Prop}
    (hmet : ∀ n π, met n π → π ∈ s ∧ FramesSitedProof.HoldF (Region w) π.frame)
    (hen : ∀ n c, n < nodes → entry n = some c → base n ∈ X ∧ c ∈ s)
    (hOrigin : EntryOrigin w T base entry nodes met) :
    ∃ ents : Key → Finset Place, (∀ R, (ents R).card ≤ entMax w.ctx.prog A L.rows) ∧
      ∀ n c, n < nodes → entry n = some c → c ∈ ents (base n) := by
  let ents := fun R => if R ∈ X then Ent w A s R else ∅
  have hch := firstMet_choice E (goodMet_roots hG)
  refine ⟨ents, ?_, ?_⟩
  · intro R
    dsimp only [ents]
    split
    · rename_i hRX
      obtain ⟨q, l, hR, -⟩ := hX R hRX
      obtain ⟨dd, hdd⟩ := sited_iff.mp (hsite R hRX)
      exact (ent_card_le E V hpin hz hs ⟨q, l, hR⟩ hdd).trans
        (entR_le_entMax_way E hch hreq hX hRX hdd)
    · simp
  · intro n c hn hc
    obtain ⟨hRX, hcs⟩ := hen n c hn hc
    obtain ⟨src, π, ρ, j, hsrc, hm, hr, hd, hb, hj, hlt, ho⟩ := hOrigin n c hn hc
    obtain ⟨hsπ, hreg⟩ := hmet src π hm
    obtain ⟨hg, hF⟩ := hs π hsπ
    have hFρ := demands_region E hg hreg (.read (Record.mayReadOwn_mayRead hr))
    have hkc := done_kind_of_deeper E hG hg (kind_of_cw E.ranked hF) hFρ hr hd hb hj hlt
    rw [show ents (base n) = Ent w A s (base n) by simp [ents, hRX]]
    exact Finset.mem_filter.mpr ⟨hcs, ho, hkc⟩

end Lemma.Link.RoomCount
