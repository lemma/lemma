module
public import Proofs.Query.RoomLedgerEntryMustOrigins
public import Proofs.Room.RequestFolds

/-! Count the distinct physical places of one entry under the read table used by its planner. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Link.QueryWorld Lemma.Link.RoomLedger
  Lemma.Link.RoomCount Lemma.Link.RoomQ Lemma.Bytes

variable {c : Ctx} {L : Limits} {es : List Entry} {e : Entry}

theorem queryRecordCountsAt {A : Annotations} {cells : Nat} [policy : ReadPolicy c.prog]
    [ReadCoverage (c.widening A L) policy]
    {records : Place → ARec → Prop} (hS : Setup c A L)
    (hr : c.RequestCostWithin cells) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {T : List Key} (run : QRun c A L e T)
    (charge : ∀ τ a, records τ a → ChargeableRecord (c.widening A L) A τ a) :
    let w := c.widening A L
    PlaceCounts .query w (firstMet w T) e.place records c.prog A L.rows cells := by
  let w := c.widening A L
  have choice := (run_query hS hT he run).2.1
  have rep : ∀ τ a, records τ a → ARec.Rep w τ a := fun _ _ h => (charge _ _ h).1
  refine ⟨canon_widening_exact hS hT he choice rep,
    widening_sup_cost hS hr hT he choice rep (fun _ _ h => (charge _ _ h).2), ?_⟩
  apply EntrySourceBudget.joint (w := w) (policy := policy) (widening_source_budget hS hT he run rep) (widening_paid_outputs hS hT he choice rep)
    (QueryDepthW.Family.famW_widening hS) (env_widening hS) rfl hS.intake.2.2 rep
  · intro τ a ens selected
    exact (charge _ _ selected).2
      (ids_cw_widening hS hT he choice rep (ids_of_ens ens)).1
  · intro τ id nc
    obtain ⟨good, frame⟩ := ids_cw_widening hS hT he choice rep id
    exact ⟨good, CntS.legitA_of_cw frame⟩

theorem queryRecordCounts {A : Annotations} {records : Place → ARec → Prop} (hS : Setup c A L)
    (hr : c.RequestRepresentable) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {T : List Key} (run : QRun c A L e T)
    (charge : ∀ τ a, records τ a → ChargeableRecord (c.widening A L) A τ a) :
    let w := c.widening A L
    PlaceCounts .query w (firstMet w T) e.place records c.prog A L.rows := by
  let coverage : ReadCoverage (c.widening A L) (.prepared c.prog) := ⟨fun _ h => by cases h⟩
  exact queryRecordCountsAt hS hr.2.2.2.2.2.1 hT he run charge

theorem mustRecordCountsAt {cells : Nat} [policy : ReadPolicy c.prog]
    [ReadCoverage (c.accepting c.ann L) policy]
    {records : Place → ARec → Prop} (hS : Setup c c.ann L)
    (hT : TotalLaw c (c.prog.bound c.ann L.rows) es) (he : e ∈ es)
    {T : List Key} (run : MRun c c.ann L e T)
    (charge : ∀ τ a, records τ a → ChargeableRecord (c.accepting c.ann L) c.ann τ a) :
    let w := c.accepting c.ann L
    PlaceCounts .must w (firstMet w T) e.place records
      c.prog c.ann L.rows cells := by
  let w := c.accepting c.ann L
  have choice := (run_must hS hT he run).2.1
  have rep : ∀ τ a, records τ a → ARec.Rep w τ a := fun _ _ h => (charge _ _ h).1
  refine ⟨canon_accepting_exact hS hT he choice rep,
    (accepting_sup_zero c c.ann L e _ records).le (Nat.zero_le _), ?_⟩
  apply EntrySourceBudget.joint (w := w) (policy := policy) (must_source_budget hS hT he run rep) (must_paid_outputs hS hT he choice rep)
    (QueryDepthW.Family.famW_accepting hS) (env_accepting hS) rfl
    (accepting_request_rows c c.ann L) rep
  · intro τ a ens selected
    exact (charge _ _ selected).2
      (ids_cwm_accepting hS hT he choice rep (ids_of_ens ens)).1
  · intro τ id nc
    obtain ⟨good, frame⟩ := ids_cwm_accepting hS hT he choice rep id
    exact ⟨good, noncanonical_must_site frame nc⟩

theorem mustRecordCounts {records : Place → ARec → Prop} (hS : Setup c c.ann L)
    (hT : TotalLaw c (c.prog.bound c.ann L.rows) es) (he : e ∈ es)
    {T : List Key} (run : MRun c c.ann L e T)
    (charge : ∀ τ a, records τ a → ChargeableRecord (c.accepting c.ann L) c.ann τ a) :
    let w := c.accepting c.ann L
    PlaceCounts .must w (firstMet w T) e.place records
      c.prog c.ann L.rows := by
  let coverage : ReadCoverage (c.accepting c.ann L) (.prepared c.prog) := ⟨fun _ h => by cases h⟩
  exact mustRecordCountsAt hS hT he run charge


variable {cells : Nat} {folds : plan.room.Folds} {reg : plan.room.Regions}
  {T : List Key} {records : Place → ARec → Prop} {places : Finset Place}

theorem isolatedPlacesOfCounts {kind : RunKind} {w : World} {A : Annotations}
    (bills : RequestCharges c.prog A L.rows cells folds reg)
    (counts : letI : ReadPolicy c.prog := .request c.prog cells
              PlaceCounts kind w (firstMet w T) e.place records c.prog A L.rows cells)
    (held : ∀ π ∈ places, Ids kind w (firstMet w T) e.place records π) :
    places.card ≤ isolatedPid c.prog A L.rows cells folds := by
  let policy : ReadPolicy c.prog := .request c.prog cells
  obtain ⟨s,cover,bound⟩ := places_fit_at _ _ _ _ _ counts
  exact (Finset.card_le_card (s := places) (t := s) (fun π h => cover π (held π h))).trans
    (bound.trans_eq bills.pid.symm)

theorem queryRequestPlaces {A : Annotations} (hS : Setup c A L)
    (hr : c.RequestCostWithin cells) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (run : QRun c A L e T)
    (charge : ∀ τ a, records τ a → ChargeableRecord (c.widening A L) A τ a)
    (bills : RequestCharges c.prog A L.rows cells folds reg)
    (held : let w := c.widening A L
            ∀ π ∈ places, Ids .query w (firstMet w T) e.place records π) :
    places.card ≤ isolatedPid c.prog A L.rows cells folds := by
  let policy : ReadPolicy c.prog := .request c.prog cells
  let coverage : ReadCoverage (c.widening A L) (.request c.prog cells) :=
    ⟨fun _ h => ⟨fun _ openKey => openKey.1,cells,hr,Option.some.inj h⟩⟩
  exact isolatedPlacesOfCounts (c := c) (L := L) (e := e) bills
    (queryRecordCountsAt hS hr hT he run charge) held

theorem mustRequestPlaces (hS : Setup c c.ann L)
    (hT : TotalLaw c (c.prog.bound c.ann L.rows) es) (he : e ∈ es)
    (run : MRun c c.ann L e T)
    (charge : ∀ τ a, records τ a → ChargeableRecord (c.accepting c.ann L) c.ann τ a)
    (bills : RequestCharges c.prog c.ann L.rows cells folds reg)
    (held : let w := c.accepting c.ann L
            ∀ π ∈ places, Ids .must w (firstMet w T) e.place records π) :
    places.card ≤ isolatedPid c.prog c.ann L.rows cells folds := by
  let policy : ReadPolicy c.prog := .request c.prog cells
  let coverage : ReadCoverage (c.accepting c.ann L) (.request c.prog cells) :=
    ⟨fun _ h => ⟨fun _ _ => rfl,cells,⟨[],fun _ hn => (hn rfl).elim,by simp⟩,Option.some.inj h⟩⟩
  exact isolatedPlacesOfCounts (c := c) (L := L) (e := e) bills
    (mustRecordCountsAt (cells := cells) hS hT he run charge) held

end Lemma.Link.QueryTop
