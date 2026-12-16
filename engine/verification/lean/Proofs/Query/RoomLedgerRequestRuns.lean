module
public import Proofs.Query.RoomLedgerChooseSite

/-! The retry sum for an isolated entry, including every compatible continuation. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Link.RoomCount
  Lemma.Link.QueryWorld Lemma.Link.RoomLedger Lemma.Link.RoomQ Lemma.Bytes

noncomputable def isolatedDr (w : World) (M : Memo) : Place → Nat :=
  readDr w true M (producerDr w M (entryCr w) (entryCost w) (QueryAStep.keyedCost w) (QueryAStep.ewDb w))

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
  {cells : Nat} {folds : plan.room.Folds} {reg : plan.room.Regions}

theorem queryRequestRunCells (hS : Setup c A L) (hr : c.RequestCostWithin cells)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (T : List Key) :
    let w := c.widening A L
    let reserved := (queryRuns hS hT he).filter
      (RunReserved .query w e.place (QRun c A L e) (ChargeableRecord w A) T)
    (∑ p ∈ reserved, retryMult w p * isolatedDr w (queryLengths c A L) p) +
      (normObjs reserved).card ≤ @chargedRuns c.prog (.request c.prog cells) A L.rows := by
  have coverage : ReadCoverage (c.widening A L) (.request c.prog cells) :=
    ⟨fun _ h => ⟨fun _ openKey => openKey.1,cells,hr,Option.some.inj h⟩⟩
  exact query_runs_at (some (cells / 8)) coverage hS hT he (Cr := chooseCr)
    (Cost := chooseCost) (query_choose_charges hS hT he) T

theorem queryRequestRuns (hS : Setup c A L) (hr : c.RequestCostWithin cells)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (bills : RequestCharges c.prog A L.rows cells folds reg) (T : List Key) :
    let w := c.widening A L
    let reserved := (queryRuns hS hT he).filter
      (RunReserved .query w e.place (QRun c A L e) (ChargeableRecord w A) T)
    (∑ p ∈ reserved, retryMult w p * isolatedDr w (queryLengths c A L) p) +
      (normObjs reserved).card ≤ walkHeap c.prog A L.rows folds reg :=
  (queryRequestRunCells hS hr hT he T).trans bills.weighted

theorem mustRequestRunCells (cells : Nat) (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (T : List Key) :
    let w := c.accepting A L
    let reserved := (mustRuns hS hT he).filter
      (RunReserved .must w e.place (MRun c A L e) (ChargeableRecord w A) T)
    (∑ p ∈ reserved, retryMult w p * isolatedDr w (mustLengths c A L) p) +
      (normObjs reserved).card ≤ @chargedRuns c.prog (.request c.prog cells) A L.rows := by
  have coverage : ReadCoverage (c.accepting A L) (.request c.prog cells) :=
    ⟨fun _ h => ⟨fun _ _ => rfl,cells,⟨[],fun _ hn => (hn rfl).elim,by simp⟩,Option.some.inj h⟩⟩
  exact must_runs_at (some (cells / 8)) coverage hS hT he (Cr := chooseCr)
    (Cost := chooseCost) (must_choose_charges hS hT he) T

theorem mustRequestRuns (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (bills : RequestCharges c.prog A L.rows cells folds reg) (T : List Key) :
    let w := c.accepting A L
    let reserved := (mustRuns hS hT he).filter
      (RunReserved .must w e.place (MRun c A L e) (ChargeableRecord w A) T)
    (∑ p ∈ reserved, retryMult w p * isolatedDr w (mustLengths c A L) p) +
      (normObjs reserved).card ≤ walkHeap c.prog A L.rows folds reg :=
  (mustRequestRunCells cells hS hT he T).trans bills.weighted

end Lemma.Link.QueryTop
