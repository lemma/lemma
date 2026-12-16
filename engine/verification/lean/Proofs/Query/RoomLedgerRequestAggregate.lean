module
public import Proofs.Bytes.RequestLedger
public import Proofs.Query.RoomLedgerRequestRoutes
public import Proofs.Query.RoomLedgerRequestRuns
public import Proofs.Query.RoomLedgerRequestPlaces
public import Proofs.Query.RoomLedgerRequestMemo

/-! The heap reserve of each isolated entry at its actual representative table. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Link.RoomCount
  Lemma.Link.QueryWorld Lemma.Link.RoomLedger Lemma.Link.RoomQ Lemma.Bytes
  Lemma.Link.QueryClose Lemma.Link.QueryMust

variable {c : Ctx} {L : Limits} {es : List Entry} {e : Entry} {cells base : Nat}
  {folds : plan.room.Folds} {reg : plan.room.Regions} {heap1 : eval.heap.Heap} {T : List Key}

section Query

variable (hS : Setup c c.ann L) (repr : c.RequestRepresentable) (hr : c.RequestCostWithin cells)
  (hT : TotalLaw c (c.prog.bound c.ann L.rows) es) (he : e ∈ es) (places : Finset Place)

noncomputable def queryRequestUniverse : Univ :=
  let w := c.widening c.ann L
  let s : EntrySets := ⟨queryRuns hS hT he,isolatedDr w (queryLengths c c.ann L)⟩
  let E := env_widening hS
  let ks := (entry_request_keys hS hr).choose
  let counts := fun t (r : QRun c c.ann L e t) => queryRecordCounts hS repr hT he r (fun _ _ h => h)
  let u := s.universe places E hS.intake.2.2 ks (unitBudget_query hS repr) .query
  let met := fun t (run : QRun c c.ann L e t) => (run_query hS hT he run).1
  reserveSlots (reserveMemo u E hS.intake.2.2 met (swap_region_query hS hT he)) counts

theorem queryRequestSchedule :
    SlotSchedule (queryRequestUniverse hS repr hr hT he places) .query (c.widening c.ann L)
      e.place (QRun c c.ann L e) (ChargeableRecord (c.widening c.ann L) c.ann) := by
  unfold queryRequestUniverse
  apply reserveSlots_schedule

theorem queryRequestMemoBound (T : List Key) :
    letI : ReadPolicy c.prog := .request c.prog cells
    ((queryRequestUniverse hS repr hr hT he places).memoAt T).card ≤ Hren c.prog c.ann L.rows := by
  unfold queryRequestUniverse
  dsimp only [reserveSlots]
  exact requestMemo_query hS hT he _ _ cells T

theorem queryRequestAggregate
    (held : ∀ p ∈ places, FrameHold.HoldF (CW (c.widening c.ann L) c.ann) p.frame)
    (run : QRun c c.ann L e T)
    (fields : RequestFields c.prog c.ann L.rows cells folds)
    (regions : RequestRegions c.prog c.ann L.rows cells reg)
    (cap : (base + (walkHeap c.prog c.ann L.rows folds reg + Hsup c.prog cells +
      Hureq c.prog c.ann L.rows (cells / 24))) * bCell ≤ AddressWidth.w32.roomLimit)
    (initial : heap1.cells.val.length ≤ base) :
    let U := queryRequestUniverse hS repr hr hT he places
    heap1.cells.val.length + (∑ p ∈ U.activeRuns T, U.mult p * U.dr p) +
      (U.memoAt T).card * Bren c.prog c.ann L.rows + U.obj.card + (U.paidObjs T).card ≤
      base + (walkHeap c.prog c.ann L.rows folds reg + Hsup c.prog cells +
        Hureq c.prog c.ann L.rows (cells / 24)) := by
  let w := c.widening c.ann L
  let s : EntrySets := ⟨queryRuns hS hT he,isolatedDr w (queryLengths c c.ann L)⟩
  let E := env_widening hS
  have ledger := s.univRun places E hS.intake.2.2 (entry_request_keys hS hr).choose
    (unitBudget_query hS repr) .query
  refine isolatedAggregate (U := queryRequestUniverse hS repr hr hT he places) (T := T)
    (heap1 := heap1) fields regions cap initial ?_ ?_ (queryRequestMemoBound hS repr hr hT he places T) ?_
  · exact ledger.obj_card_at (L := L) (unit_object_bound E (fun _ op => op.1) hr)
      ((entry_request_keys hS hr).choose_spec.2 _ _)
  · exact s.reservedRuns_le c.ann (queryRequestRunCells hS hr hT he T)
  · have routes := queryRequestRoutes cells hS hT he run ledger held rfl
    exact routes

end Query

section Must

variable (hS : Setup c c.ann L) (hT : TotalLaw c (c.prog.bound c.ann L.rows) es) (he : e ∈ es)

noncomputable def mustRequestUniverse : Univ :=
  let w := c.accepting c.ann L
  let s : EntrySets := ⟨mustRuns hS hT he,isolatedDr w (mustLengths c c.ann L)⟩
  let E := env_accepting hS
  let counts := fun t (r : MRun c c.ann L e t) => mustRecordCounts hS hT he r (fun _ _ h => h)
  let u := s.universe ∅ E hS.intake.2.2 [] (unitBudget_must c c.ann L) .must
  let met := fun t (run : MRun c c.ann L e t) => (run_must hS hT he run).1
  reserveSlots (reserveMemo u E hS.intake.2.2 met (swap_region_must hS hT he)) counts

theorem mustRequestSchedule :
    SlotSchedule (mustRequestUniverse hS hT he) .must (c.accepting c.ann L)
      e.place (MRun c c.ann L e) (ChargeableRecord (c.accepting c.ann L) c.ann) := by
  unfold mustRequestUniverse
  apply reserveSlots_schedule

theorem mustRequestMemoBound (cells : Nat) (hs : Setup c c.ann L)
    (ht : TotalLaw c (c.prog.bound c.ann L.rows) es) (mem : e ∈ es) (T : List Key) :
    letI : ReadPolicy c.prog := .request c.prog cells
    ((mustRequestUniverse hs ht mem).memoAt T).card ≤ Hren c.prog c.ann L.rows := by
  unfold mustRequestUniverse
  dsimp only [reserveSlots]
  exact requestMemo_must hs ht mem _ _ cells T

theorem mustRequestAggregate
    (run : MRun c c.ann L e T)
    (fields : RequestFields c.prog c.ann L.rows cells folds)
    (regions : RequestRegions c.prog c.ann L.rows cells reg)
    (cap : (base + (walkHeap c.prog c.ann L.rows folds reg + Hsup c.prog cells +
      Hureq c.prog c.ann L.rows (cells / 24))) * bCell ≤ AddressWidth.w32.roomLimit)
    (initial : heap1.cells.val.length ≤ base) :
    let U := mustRequestUniverse hS hT he
    heap1.cells.val.length + (∑ p ∈ U.activeRuns T, U.mult p * U.dr p) +
      (U.memoAt T).card * Bren c.prog c.ann L.rows + U.obj.card + (U.paidObjs T).card ≤
      base + (walkHeap c.prog c.ann L.rows folds reg + Hsup c.prog cells +
        Hureq c.prog c.ann L.rows (cells / 24)) := by
  let w := c.accepting c.ann L
  let s : EntrySets := ⟨mustRuns hS hT he,isolatedDr w (mustLengths c c.ann L)⟩
  let E := env_accepting hS
  have ledger := s.univRun ∅ E hS.intake.2.2 []
    (unitBudget_must c c.ann L) .must
  refine isolatedAggregate (U := mustRequestUniverse hS hT he) (T := T)
    (heap1 := heap1) fields regions cap initial ?_ ?_ (mustRequestMemoBound cells hS hT he T) ?_
  · have empty : UnitBudget w c.ann L.rows cells :=
      ⟨∅,by simp [w,unitObjects_accepting],by simp⟩
    exact ledger.obj_card_at (L := L) empty (by simp [Sreq])
  · exact s.reservedRuns_le c.ann (mustRequestRunCells cells hS hT he T)
  · exact (mustRequestRoutes hS hT he run ledger rfl rfl).trans (Nat.le_add_right _ _)

end Must

end Lemma.Link.QueryTop
