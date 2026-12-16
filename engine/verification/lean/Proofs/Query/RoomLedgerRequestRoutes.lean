module
public import Proofs.Query.RoomLedgerEntryReads

/-! Route objects shared by both closure passes of an isolated request. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Link.QueryWorld Lemma.Link.QueryClose
  Lemma.Link.RoomLedger Lemma.Link.RoomCount Lemma.Link.QueryMust

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
  {T : List Key} {U : Univ} {M : Memo} {atOf : Key → ReadAt} {ks : List Key}

/-- Every nonempty raw route prefix occurs in the regional catalogue. Its
cardinality fits the same request-specific reserve as the renamer memo. -/
theorem queryRequestRoutes (cells : Nat) (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (run : QRun c A L e T)
    (ledger : UnivRun U (c.widening A L) A M atOf ks
      (walkXr (c.widening A L) A c.req L.rows) (walkCI (c.widening A L)) rootPb)
    (held : ∀ p ∈ U.places, FrameHold.HoldF (CW (c.widening A L) A) p.frame)
    (raw : U.rawRoutes = entryRouteObjs U.places c.prog A L.rows) :
    letI : ReadPolicy c.prog := .request c.prog cells
    (U.robj T).card ≤ Hpath c.prog A L.rows + Hglob c.prog A L.rows +
      Hren c.prog A L.rows * Kq c.prog A L.rows := by
  let E := env_widening hS
  obtain ⟨roots,sites,rows,insts,base⟩ := walkChoice_rootsQ E hS.intake.2.2 T
  have rel := givenRelCount_way E (fun k hk => req_noZero hS k hk) held roots sites rows
  rw [ledger.robj]
  apply (Finset.card_union_le ..).trans
  refine Nat.add_le_add (legacy_robj_card (U := U) E (r := c.req) (fun _ _ h => h)
    hS.intake.2.2 (run_query hS hT he run).1 roots sites rows insts base rel) ?_
  rw [raw]
  exact @entryRouteObjs_card_at U.places c.prog (.request c.prog cells) A L.rows

/-- An accepting run makes no raw routes. -/
theorem mustRequestRoutes (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (run : MRun c A L e T)
    (ledger : UnivRun U (c.accepting A L) A M atOf ks
      (walkXr (c.accepting A L) A c.req L.rows) (walkCI (c.accepting A L)) rootPb)
    (places : U.places = ∅) (raw : U.rawRoutes = ∅) :
    (U.robj T).card ≤ Hpath c.prog A L.rows + Hglob c.prog A L.rows := by
  let E := env_accepting hS
  obtain ⟨roots,sites,rows,insts,base⟩ := walkChoice_rootsQ E hS.intake.2.2 T
  rw [ledger.robj,raw,Finset.union_empty]
  apply legacy_robj_card (U := U) E (r := c.req) (fun _ _ h => nomatch h)
    hS.intake.2.2 (run_must hS hT he run).1 roots sites rows insts base
  rw [places]
  exact givenRelCount_wayM (w' := c.widening A L) E (fun k hk => req_noZero hS k hk)
    (Ps := ∅) (by simp) roots sites rows

end Lemma.Link.QueryTop
