module
public import Proofs.Query.RoomLedgerRegionCount

/-! Request-specific charges for the renamer entries reserved on one execution history. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Link.QueryWorld Lemma.Link.RoomLedger

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}

theorem requestMemo_query (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (U : Univ)
    (met : ∀ t, QRun c A L e t → GoodMet (c.widening A L) t) (cells : Nat) (t : List Key) :
    ((reserveMemo U (env_widening hS) hS.intake.2.2 met (swap_region_query hS hT he)).memoAt t).card ≤
      (letI : ReadPolicy c.prog := .request c.prog cells; Hren c.prog A L.rows) :=
  reserveMemo_card_for (w := c.widening A L) (Ask := QAsk c A L e)
    (policy := .request c.prog cells) U (env_widening hS) hS.intake.2.2 met
    (swap_region_query hS hT he) (swap_region_query (policy := .request c.prog cells) hS hT he) t

theorem requestMemo_must (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (U : Univ)
    (met : ∀ t, MRun c A L e t → GoodMet (c.accepting A L) t) (cells : Nat) (t : List Key) :
    ((reserveMemo U (env_accepting hS) hS.intake.2.2 met (swap_region_must hS hT he)).memoAt t).card ≤
      (letI : ReadPolicy c.prog := .request c.prog cells; Hren c.prog A L.rows) :=
  reserveMemo_card_for (w := c.accepting A L) (Ask := MAsk c A L e)
    (policy := .request c.prog cells) U (env_accepting hS) hS.intake.2.2 met
    (swap_region_must hS hT he) (swap_region_must (policy := .request c.prog cells) hS hT he) t

end Lemma.Link.QueryTop
