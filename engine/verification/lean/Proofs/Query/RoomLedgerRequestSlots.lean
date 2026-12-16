module
public import Proofs.Query.RoomLedgerRequestPlaces
public import Proofs.Query.RoomLedgerOrdinary

/-! Count physical slots retained at the current representative table. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Link.QueryWorld Lemma.Link.RoomLedger
  Lemma.Link.RoomCount Lemma.Link.RoomQ

variable {c : Ctx} {L : Limits} {es : List Entry} {e : Entry} {T : List Key}
  {U : Univ} {cells : Nat} {folds : plan.room.Folds} {reg : plan.room.Regions}

theorem SlotSchedule.idsAt {kind : RunKind} {w : World} {entry : Place}
    {G : List Key → Prop} {rec : Place → ARec → Prop}
    (schedule : SlotSchedule U kind w entry G rec) (run : G T) :
    ∀ p ∈ U.slots T, Ids kind w (firstMet w T) entry rec p := by
  intro p mem
  obtain ⟨_,pre,_,paid⟩ := (schedule.1 T p).mp mem
  exact paid T pre run

theorem queryRequestSlots {A : Annotations} (hS : Setup c A L)
    (hr : c.RequestCostWithin cells) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (run : QRun c A L e T)
    (bills : RequestCharges c.prog A L.rows cells folds reg)
    (schedule : SlotSchedule U .query (c.widening A L) e.place (QRun c A L e)
      (ChargeableRecord (c.widening A L) A)) :
    (U.current T).places.card ≤ isolatedPid c.prog A L.rows cells folds :=
  queryRequestPlaces hS hr hT he run (fun _ _ h => h) bills (schedule.idsAt run)

theorem mustRequestSlots (hS : Setup c c.ann L)
    (hT : TotalLaw c (c.prog.bound c.ann L.rows) es) (he : e ∈ es)
    (run : MRun c c.ann L e T)
    (bills : RequestCharges c.prog c.ann L.rows cells folds reg)
    (schedule : SlotSchedule U .must (c.accepting c.ann L) e.place (MRun c c.ann L e)
      (ChargeableRecord (c.accepting c.ann L) c.ann)) :
    (U.current T).places.card ≤ isolatedPid c.prog c.ann L.rows cells folds :=
  mustRequestPlaces hS hT he run (fun _ _ h => h) bills (schedule.idsAt run)

end Lemma.Link.QueryTop
