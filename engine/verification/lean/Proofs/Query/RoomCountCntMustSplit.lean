module
public import Proofs.Query.RoomCountCntMustNodes
public import Proofs.Query.RoomCountCntMustSplitFrames
public import Proofs.Query.RoomCountMustCanon

/-! Per-run charges for the projection places of `must`. The split uses the binder positions of
    the original frame. The lifted frame identifies the occurrence that pays for the place. -/

@[expose] public section

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.TS
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.OutcomeChain

namespace Lemma.Link.RoomCount.MustSplit

/-- Recover precisely the fiber sum used by sum_le_occsF. -/
theorem sum_atNode (w : World) (s : Finset Place) (Fs : Finset Frame) (e : Expr) (r : Place → Nat) :
    (Fs.toList.map fun Φ => ∑ π ∈ s.filter (fun π => liftPM w π = ⟨Φ,e⟩), r π).sum =
      ∑ π ∈ atNode w s Fs e, r π := by
  rw [Finset.sum_list_map_count]
  simp only [Finset.toList_toFinset]
  rw [← Finset.sum_fiberwise_of_maps_to (s := atNode w s Fs e) (t := Fs)
    (g := fun π => (liftPM w π).frame) (fun π hπ => (Finset.mem_filter.mp hπ).2.2)]
  apply Finset.sum_congr rfl
  intro Φ hΦ
  rw [List.count_eq_one_of_mem Fs.nodup_toList (Finset.mem_toList.mpr hΦ), one_smul]
  apply Finset.sum_congr _ (fun π _ => rfl)
  ext π
  simp [atNode, liftPM, Place.mk.injEq, and_comm, and_left_comm]
  grind

/-- Charge a projection to the two terms already in Occ.rr. -/
theorem projection_sum (w : World) (A : Annotations) (N : Nat) (o : Occ)
    (e : Expr) (l : Nat) (ds : Finset Nat) (ty : Ty) (ho : o.e = .project e l ds ty)
    (s : Finset Place)
    (hc : (s.filter fun π => CntS.Concrete π.frame).card ≤ o.F)
    (ha : (s.filter fun π => ¬ CntS.Concrete π.frame).card ≤ o.sa)
    (hvC : ∀ π ∈ s, CntS.Concrete π.frame → QueryMust.nd w π ≤ (o.kidC w.ctx.prog A N 0).v)
    (hvW : ∀ π ∈ s, ¬ CntS.Concrete π.frame → QueryMust.nd w π ≤ (o.kidW w.ctx.prog A N 0).v) :
    ∑ π ∈ s, QueryMust.nd w π ≤ o.rr w.ctx.prog A N := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun π => CntS.Concrete π.frame)]
  have splitLe (p : Place → Prop) [DecidablePred p] (r k : Nat) (h : (s.filter p).card ≤ k)
      (hv : ∀ π ∈ s, p π → QueryMust.nd w π ≤ r) :
      ∑ π ∈ s.filter p, QueryMust.nd w π ≤ k * r := by
    exact (Finset.sum_le_card_nsmul _ _ r (fun π hπ =>
      hv π (Finset.mem_filter.mp hπ).1 (Finset.mem_filter.mp hπ).2)).trans (Nat.mul_le_mul_right _ h)
  refine (Nat.add_le_add (splitLe _ _ _ hc hvC) (splitLe _ _ _ ha hvW)).trans ?_
  simp [Occ.rr, Occ.kidC, Occ.kidW, Occ.rdC, Occ.rdW, ho, rd0, rd1, rd, Expr.bodyOp?, Nat.mul_add]
  omega

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
  {ch : Key → Key} {rec : Place → ARec → Prop}

/-- Exact interface for the positional projection count. Counts refer to one family of the run. -/
def MustProjectionCounts (c : Ctx) (A : Annotations) (L : Limits) (s : Finset Place) : Prop :=
  let w := c.accepting A L
  let w' := c.widening A L
  ∀ b : Bool,
    ∀ d D, c.prog.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
    ∀ x ∈ (rootNodes (MfM c A L) (instSMb w w' A b s d)
        (c.prog.framesOf A L.rows d) ro).zip (rootOccs c.prog A L.rows d ro),
    ∀ e' l ds ty, x.2.e = .project e' l ds ty →
      let sb := s.filter fun π => decide (Fam0 w w' A π.frame.instance) = b
      let S := atNode w sb x.1.2.2.2.2 x.1.1
      (S.filter fun π => ¬ CntS.Concrete π.frame).card ≤ x.2.sa ∧
      (∀ π ∈ S, CntS.Concrete π.frame → QueryMust.nd w π ≤ (x.2.kidC c.prog A L.rows 0).v) ∧
      (∀ π ∈ S, ¬ CntS.Concrete π.frame → QueryMust.nd w π ≤ (x.2.kidW c.prog A L.rows 0).v)

/-- The existing final stack statement follows from the split positional count. -/
theorem must_stack_split (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.accepting A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.accepting A L) σ a)
    (s : Finset Place) (hX : MustProjectionCounts c A L s)
    (hsub : ∀ π ∈ s, π ∈ KCanon .must (c.accepting A L) ch e.place rec) :
    ∑ t ∈ s, (1 + QueryMust.nd (c.accepting A L) t) ≤
      Dc c.prog A L.rows + Cm * rrSum c.prog A L.rows := by
  let w := c.accepting A L
  let w' := c.widening A L
  have hcw := fun π hπ => ids_cwm_accepting hS hT he hch hrep (hsub π hπ).1
  have hinj : Set.InjOn (liftPM w) (↑s : Set Place) := by
    intro π₁ h₁ π₂ h₂ h
    obtain ⟨g₁, F₁⟩ := hcw π₁ h₁
    obtain ⟨g₂, F₂⟩ := hcw π₂ h₂
    obtain ⟨hf, hx⟩ := Place.mk.inj h
    have := liftFM_inj (SrcM.zeroCh hS ⟨lpm_of_cwm F₁, goodP_frame g₁⟩)
      (SrcM.zeroCh hS ⟨lpm_of_cwm F₂, goodP_frame g₂⟩) hf
    cases π₁; cases π₂; congr
  let family := fun (π : Place) => decide (Fam0 w w' A π.frame.instance)
  have hfam (b : Bool) : ∑ π ∈ s.filter (fun π => family π = b), QueryMust.nd w π ≤
      rrSum c.prog A L.rows := by
    let sb := s.filter fun π => family π = b
    obtain ⟨-, hn⟩ := instSMb_count hS hcw b fun d =>
      rowsSMb_card hS rfl hch (fun π hπ => (hcw π hπ).2) b d (rowsSM_rep0 hch s hsub d)
    apply sum_le_occsF (liftPM w) c.prog A L.rows (MfM c A L) (instSMb w w' A b s) sb
      (QueryMust.nd w) (Occ.rr c.prog A L.rows)
    · intro π hπ hnot
      obtain ⟨hs, hb⟩ := Finset.mem_filter.mp hπ
      obtain ⟨hg, hF⟩ := hcw π hs
      have hmem := instSMb_self (w := w) (w' := w') (A := A) hs
      change π.frame.instance ∈ instSMb w w' A (family π) s _ at hmem
      rw [hb] at hmem
      rcases cover_must hS L.rows _ hg (lpm_of_cwm hF) hmem with h1 | h1
      · exact absurd h1 hnot
      · obtain ⟨m, u, hm⟩ := sizeOfPlaces_expr h1
        exact nd_of_not_project _ fun _ _ _ _ h => by change π.expr = .sizeOf m u at hm; rw [hm] at h; cases h
    · intro d D hD ro hro x hx
      rw [sum_atNode]
      let S := atNode w sb x.1.2.2.2.2 x.1.1
      have hocc := rootNodes_zip_nodeOcc c.prog A L.rows (MfM c A L) (instSMb w w' A b s d) d ro x hx
      by_cases hp : ∃ e' l ds ty, x.2.e = .project e' l ds ty
      · obtain ⟨e', l, ds, ty, he'⟩ := hp
        obtain ⟨ha, hvC, hvW⟩ := hX b d D hD ro hro x hx e' l ds ty he'
        apply projection_sum w A L.rows x.2 e' l ds ty he' S _ ha hvC hvW
        have hmem {π : Place} (h : π ∈ S) : π ∈ s ∧ π.expr = x.1.1 ∧ (liftPM w π).frame ∈ x.1.2.2.2.2 := by
          obtain ⟨hb, hx⟩ := Finset.mem_filter.mp h
          exact ⟨(Finset.mem_filter.mp hb).1, hx⟩
        have hcard : S.card ≤ x.1.2.2.2.2.card := by
          apply Finset.card_le_card_of_injOn (fun π => (liftPM w π).frame)
          · exact fun π hπ => (hmem hπ).2.2
          · intro a ha b hb h
            apply hinj (hmem ha).1 (hmem hb).1
            exact Place.mk.injEq .. |>.mpr ⟨h, (hmem ha).2.1.trans (hmem hb).2.1.symm⟩
        exact (Finset.card_filter_le _ _).trans (hcard.trans (hocc.2.1 ▸ hn d D hD ro hro x.1 (List.of_mem_zip hx).1))
      · apply Nat.le_trans (m := 0) _ (Nat.zero_le _)
        apply Nat.le_of_eq (Finset.sum_eq_zero _)
        intro π hπ
        have hex := (Finset.mem_filter.mp hπ).2.1.trans hocc.1
        exact nd_of_not_project _ fun e' l ds ty h => hp ⟨e', l, ds, ty, hex.symm.trans h⟩
  have hc := canon_sub_accepting hS hT he hch hrep s hsub
  have hsum := Finset.sum_filter_add_sum_filter_not s (fun π => family π = true) (QueryMust.nd w)
  have ht := hfam true
  have hf := hfam false
  have hfalse : s.filter (fun π => ¬ family π = true) = s.filter (fun π => family π = false) := by simp
  rw [hfalse] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  change s.card + ∑ t ∈ s, QueryMust.nd w t ≤ _
  unfold Cm
  omega

open Lemma.Link.QueryTop Lemma.Link.QueryWorld

/-- Only the places in the current run table need positional counts. -/
theorem mustCountT_split (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {Tf : List Key} (hRf : MRun c A L e Tf)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.accepting A L) σ a)
    (hX : MustProjectionCounts c A L (MDcT hS hT he Tf)) :
    ∑ π ∈ MDcT hS hT he Tf, (1 + QueryMust.nd (c.accepting A L) π) ≤
      Dc c.prog A L.rows + Cm * rrSum c.prog A L.rows :=
  must_stack_split hS hT he (run_must hS hT he hRf).2.1 hrep _ hX
    (mdc_canon_run hS hT he hRf rec)

end Lemma.Link.RoomCount.MustSplit
