module
public import Proofs.Query.RoomCountCntMustSplit
public import Proofs.Query.RoomCountCntMustSplitValues

/-! Projection bounds at the original places of a single must run. -/

@[expose] public section

namespace Lemma.Link.RoomCount.MustSplit

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.OutcomeChain Lemma.Link.QueryTop Lemma.Link.QueryWorld

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry} {Tf : List Key}

/-- Every original place in the run has the mixed-world binder and application provenance. -/
theorem mdc_frames (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hRf : MRun c A L e Tf) :
    ∀ π ∈ MDcT hS hT he Tf, GoodP (c.accepting A L) A π ∧
      HoldF (CWM (c.accepting A L) (c.widening A L) A) π.frame := by
  intro π hπ
  exact ids_cwm_accepting hS hT he (run_must hS hT he hRf).2.1 (fun _ _ h => False.elim h)
    (mdc_canon_run hS hT he hRf (fun _ _ => False) π hπ).1

/-- The nonconcrete places of either family of this run fit the occurrence's abstract frame count. -/
theorem mdc_nonconcrete (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hRf : MRun c A L e Tf) (b : Bool) {d : Nat} {D : Definition}
    (hD : c.prog.definitions[d]? = some D) {ro : Option Nat × Expr × Ann} (hro : ro ∈ D.rootsOf A d) :
    let w := c.accepting A L
    let w' := c.widening A L
    let s := MDcT hS hT he Tf
    ∀ x ∈ (rootNodes (MfM c A L) (instSMb w w' A b s d)
        (c.prog.framesOf A L.rows d) ro).zip (rootOccs c.prog A L.rows d ro),
      let sb := s.filter fun π => decide (Fam0 w w' A π.frame.instance) = b
      ((atNode w sb x.1.2.2.2.2 x.1.1).filter fun π => ¬ CntS.Concrete π.frame).card ≤ x.2.sa := by
  intro w w' s x hx
  have hc := mdc_frames hS hT he hRf
  have hch := (run_must hS hT he hRf).2.1
  have hk := mdc_canon_run hS hT he hRf (fun _ _ => False)
  refine (nonconcrete_atNode _ _ _ _ ?_).trans (first_root hS b hc
    (fun d => rowsSMb_card hS rfl hch (fun π hπ => (hc π hπ).2) b d (rowsSM_rep0 hch s hk d))
    hD hro x hx)
  intro π hπ
  obtain ⟨hg, hF⟩ := hc π (Finset.mem_filter.mp hπ).1
  exact SrcM.zeroCh hS ⟨lpm_of_cwm hF, goodP_frame hg⟩

/-- Starting from an accepting-legit entry, all original frames of the run have the site
invariant, including application origins. The run can introduce zero binders. -/
theorem mdc_siteFrames (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hRf : MRun c A L e Tf) (hl : HoldF (Legit (c.accepting A L)) e.place.frame)
    {π : Place} (hπ : π ∈ MDcT hS hT he Tf) : HoldF (CntS.LegitA (c.accepting A L) A) π.frame := by
  have hc := (mdc_frames hS hT he hRf π hπ).2
  have hk := mdc_canon_run hS hT he hRf (fun _ _ => False) π hπ
  exact siteFrame hc (ids_legit (env_accepting hS) (run_must hS hT he hRf).2.1
    (fun _ _ _ _ h => False.elim h) (answer_good_accepting hS _ hT e he) hl hk.1).2

/-- Inside the own region of a zero row, all captured binders have accepting provenance,
even for a run started from a widening-only entry binder. -/
theorem mdc_own_siteFrame (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hRf : MRun c A L e Tf) {π : Place} (hπ : π ∈ MDcT hS hT he Tf)
    {R : Key} (hR : ∃ q l, R = q ++ [.label l, .position 0]) (ho : InOwn R π.frame.instance) :
    HoldF (CntS.LegitA (c.accepting A L) A) π.frame := by
  have hc := (mdc_frames hS hT he hRf π hπ).2
  exact siteFrame hc (legit_of_lpm_own (lpm_of_cwm hc) hR ho)

/-- Per-run projection counts when the original entry's binders are accepting-legit. The
cardinality estimate is independent of this entry condition. -/
theorem projectionCounts_of_entry (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hRf : MRun c A L e Tf) (hl : HoldF (Legit (c.accepting A L)) e.place.frame) :
    MustProjectionCounts c A L (MDcT hS hT he Tf) := by
  unfold MustProjectionCounts
  intro w w' b d D hD ro hro x hx p l ds ty hp sb S
  refine ⟨mdc_nonconcrete hS hT he hRf b hD hro x hx, ?_⟩
  let s := MDcT hS hT he Tf
  have F := famW_accepting (A := A) (L := L) hS
  have hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ L.rows := fun _ _ h => by cases h
  have hpos := CntS.rootNodes_pos F L.rows hN (le_refl _) false (MfM c A L)
    (CntS.liftOK_liftFM w) hD hro (instSMb_defn (w := w) (w' := w') (A := A) b s d)
    (c.prog.framesOf A L.rows d) (c.prog.framesOf A L.rows d)
  have hn := CntS.forall₂_mem_zip hpos x hx
  have vals (π : Place) (hπ : π ∈ S) :
      QueryMust.nd w π ≤ (x.2.kidW c.prog A L.rows 0).v ∧
        (CntS.Concrete π.frame → QueryMust.nd w π ≤ (x.2.kidC c.prog A L.rows 0).v) := by
    obtain ⟨hb, heq, hf⟩ := Finset.mem_filter.mp hπ
    have hs := (Finset.mem_filter.mp hb).1
    exact projection_pos F L.rows hN hn hf heq (mdc_frames hS hT he hRf π hs).1
      (mdc_siteFrames hS hT he hRf hl hs) (heq.trans (hn.1.trans hp))
  exact ⟨fun π hπ => (vals π hπ).2, fun π hπ _ => (vals π hπ).1⟩

theorem mustCountT_of_entry (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hRf : MRun c A L e Tf) (hl : HoldF (Legit (c.accepting A L)) e.place.frame) :
    ∑ π ∈ MDcT hS hT he Tf, (1 + QueryMust.nd (c.accepting A L) π) ≤
      Dc c.prog A L.rows + Cm * rrSum c.prog A L.rows :=
  mustCountT_split hS hT he hRf (rec := fun _ _ => False) (fun _ _ h => False.elim h)
    (projectionCounts_of_entry hS hT he hRf hl)

end Lemma.Link.RoomCount.MustSplit
