module
public import Proofs.Query.RoomCountCntReadBounds
public import Proofs.Query.RoomCountCntVisitReads

/-! The planner's record maximum bounds every finished visit of either widening closure. -/

@[expose] public section

namespace Lemma.Link.QueryClose

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.OutcomeChain Lemma.Ir.OutcomeChain.ReachHold Lemma.Link.RoomCount
  Lemma.Link.RoomCount.CntS Lemma.Link.QueryWorld

/-- An ordinary closure visit has a program site. The demand can follow open reads, so the frame
check is propagated along the demand using the same counted-instance invariant as `query_site`. -/
theorem query_visit_site {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {T : List Key} (hR : QRun c A L e T) {ρ : Place} {Φ : Frame} {x : Expr}
    (ha : QAsk c A L e T ρ) (hd : Done (c.widening A L) T ρ ⟨Φ, x⟩) (hs : ¬ x.IsSizeOf) :
    ∃ os a, Site (c.widening A L) A Φ os x a := by
  have E := env_widening hS
  have K := keeps_cw E open_widening (req_noZero hS)
  obtain ⟨-, hch, -, -, -, hdone, -⟩ := run_query hS hT he hR
  obtain ⟨σ, hσ, hc⟩ := (hdone ρ ⟨Φ, x⟩ ha hd).1
  obtain ⟨hg, hF⟩ := rtc_hold (S := Demand.Step (c.widening A L) (firstMet (c.widening A L) T))
    (fun hg hF hstep => by
      refine ⟨(step_props E hch hg hstep).1, ?_⟩
      rcases hstep with ⟨π, hc, hq⟩ | ⟨R, hm, hw⟩ | ⟨π, τ, hc, ho, hc'⟩
      · exact demands_holdF E K.world ((canon_props E hch hc).1.mpr hg)
          (RoomCount.canon_hold K hch hc hF) hq
      · exact walk_holdF E K.world (toRoot_keys (meets_props E hch hm).1) hw
      · exact RoomCount.canon_hold K hch hc'
          (demands_holdF E K.world ((canon_props E hch hc).1.mpr hg)
            (RoomCount.canon_hold K hch hc hF) (.read (openRead_mayRead ho))))
    (answer_good_widening hS _ hT e he) (entry_cw_widening hS hT he) hσ
  exact site_of_good ((canon_props E hch hc).1.mpr hg)
    (legitA_of_cw (RoomCount.canon_hold K hch hc hF)) hs

/-- A synthetic size needs the one-read charge only when its finished record reads a declared row. -/
theorem finRec_size_reads_le_rrmax {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {N : Nat} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {wid : Bool} (hW : WorldRep nodes heap W w wid ps T) {Φ : Frame} {m u : Nat} {ar : ARec}
    (hfin : FinRec nodes W heap ps ⟨Φ, .sizeOf m u⟩ ar) :
    ar.reads.length ≤ rrmax w.ctx.prog A N := by
  cases hreads : ar.reads with
  | nil => simp
  | cons ρ rs =>
    have hmem : ρ ∈ ar.reads := by simp [hreads]
    obtain ⟨Ψ, m', u', D, x, -, hD, hs, -⟩ := rep_size_reads (finRec_exact hW hfin) ρ hmem
    have hmax : 1 ≤ rrmax w.ctx.prog A N := size_le_rrmax hD hs
    have hcard := finRec_reads_le hW hfin size_reads_atMost
    simpa only [hreads] using hcard.trans hmax

/-- Both widening closures use this bound on the distinct reads of a finished visit. -/
theorem finishedVisitReads_query {nodes : List ir.program.Node} {Λ : QueryMust.Ledg}
    {ctx : eval.context.Ctx} {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    ∀ σ, FinishedVisitReads nodes Λ ctx (c.widening A L) true e.place σ (rrmax c.prog A L.rows) := by
  classical
  apply finishedVisitReads_of_nonGiven hS hT he
  rintro ⟨Φ, x⟩ hng W heap ps T pre ar hW ha hd hfin
  apply (List.toFinset_card_le ar.reads).trans
  by_cases hs : x.IsSizeOf
  · obtain ⟨m, u, rfl⟩ : ∃ m u, x = .sizeOf m u := by
      cases x <;> first | exact ⟨_, _, rfl⟩ | exact False.elim hs
    exact finRec_size_reads_le_rrmax hW.rep hfin
  · obtain ⟨os, ann, S⟩ := query_visit_site hS hT he hW.run ha hd hs
    exact finRec_reads_le hW.rep hfin
      (reads_le_rrmax (QueryDepthW.Family.famW_widening hS) L.rows
        (hN_of_reqRowsIn hS.intake.2.2) le_rfl S hs (fun l fb hx => hng (hx ▸ trivial)))

end Lemma.Link.QueryClose
