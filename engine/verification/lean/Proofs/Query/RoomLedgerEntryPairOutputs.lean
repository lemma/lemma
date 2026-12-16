module
public import Proofs.Query.RoomLedgerEntryPairNodes

/-! Count each output in two of the three overlapping catalogues of its original maker. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir.OutcomeChain Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.FrameHold
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.BoundProof Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS Lemma.Link.RoomCount.MustSplit
  Lemma.Link.QueryWorld

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
  {ch : Key → Key} {rec : Place → ARec → Prop}

/-- A swap below a zero row cannot move a positive selection of total. -/
theorem entry_keeps_selected (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) :
    Keeps (c.accepting A L) A (SelectedBind (c.accepting A L) es) := by
  let w := c.accepting A L
  let E := env_accepting hS
  have H := worldCheck_selected (A := A) (w := w) (es := es)
  apply keeps_of E H
  intro R R' dd hO Φ hF ho
  refine Lemma.Ir.FrameHold.hold_rF (K := Ren.Below R R') (fun _ _ _ => trivial)
    (fun Ψ op t j hsel hΨ _ => ?_) hF
    (Ren.oF_mono (fun _ h => h.elim Or.inl Or.inl) ho)
  rcases hsel with hb | ⟨l, b, hb, a, hm, ha, -⟩
  · exact Or.inl (legitBind_swap E hO hb hΨ)
  · have hnot := entry_path hS hT.1 hT.placedIn hm
    rw [ha] at hnot
    exact (hnot (below_zero hO (Ren.oI_path _ (Ren.oF_instance _ hΨ)))).elim

/-- Selected bindings of the original answer survive in all actual record outputs,
including outputs whose finished tables were witnessed independently. -/
theorem entry_selected_binds (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (choice : ClassChoice (c.accepting A L) ch)
    (rep : ∀ τ a, rec τ a → ARec.Rep (c.accepting A L) τ a) {π : Place}
    (id : Ids .must (c.accepting A L) ch e.place rec π) :
    HoldF (SelectedBind (c.accepting A L) es) π.frame := by
  let w := c.accepting A L
  let E := env_accepting hS
  have H := worldCheck_selected (A := A) (w := w) (es := es)
  have keeps := entry_keeps_selected hS hT
  have entry : HoldF (SelectedBind w es) e.place.frame :=
    ReachHold.monoF (C := ⟨fun _ => True, SelectedEntry es⟩) (C' := SelectedBind w es)
      (fun _ _ => trivial) (fun _ _ _ _ h => Or.inr h) (answer_selected_frame hT he).2
  exact (ids_hold E keeps choice (fun σ a hg hf ha => rep_hold H E.ranked hg hf (rep σ a ha))
    (answer_good_accepting hS _ hT e he) entry id).2

/-- At the original lexical site every operand has its mixed accepting count.
A selected pending thunk keeps its index and force from the same total answer. -/
theorem entry_mixed_kids_ok (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {o : Occ} {Φ : Frame} {S : Finset Frame} {mode : Bool}
    (pos : ReceiverSite c A L es mode S o) (frame : liftFM (c.accepting A L) Φ ∈ S)
    (good : GoodF (c.accepting A L) A Φ) (held : ForceFrame c A L es Φ)
    (con : mode = true → Concrete Φ) :
    ∃ Γ ns os, Site (c.accepting A L) A Φ os o.e o.a (SelectedBind (c.accepting A L) es) ∧
      OccR c.prog A Φ.instance.definition Γ ns os Φ.operators Φ.owner o.e o.a ∧
      FrameTyW c.prog A Φ Γ ns ∧
      (∀ X, BudgetEnv c A L es (if mode then o.C else o.W) Φ os X True) ∧
      ∀ i p, o.e.parts[i]? = some p → (o.e.bodyOp? = none ∨ i = 0) →
        CntOK (c.accepting A L) ⟨Φ,p⟩ (kidCnt c.prog A L.rows mode (if mode then o.C else o.W) o.e o.a i) := by
  obtain ⟨Γ,ns,os,ops,ow,occ,scope,frames⟩ := pos
  obtain ⟨d,hops,how,env⟩ := frames Φ frame good held
  rw [← d,← hops,← how] at occ
  have ty := scope _ frame Φ ⟨lpm_of_cwm held.made,good⟩ rfl
  have site : Site (c.accepting A L) A Φ os o.e o.a (SelectedBind (c.accepting A L) es) :=
    ⟨⟨Γ,ns,occ,ty⟩,good,held.selected⟩
  refine ⟨Γ,ns,os,site,occ,ty,env con,?_⟩
  intro i p part ordinary
  simp only [kidCnt,part]
  exact (mixed_structB hS hT _ mode (Nat.lt_succ_self _)
    (site_child (famW_accepting hS) site part ordinary) held.made
    (notAbove_refl _) (env con _) (Or.inl trivial) con).accepting

theorem entry_mixed_kids (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {o : Occ} {Φ : Frame} {S : Finset Frame} {mode : Bool}
    (pos : ReceiverSite c A L es mode S o) (frame : liftFM (c.accepting A L) Φ ∈ S)
    (good : GoodF (c.accepting A L) A Φ) (held : ForceFrame c A L es Φ)
    (con : mode = true → Concrete Φ) :
    ∃ Γ ns os, Site (c.accepting A L) A Φ os o.e o.a (SelectedBind (c.accepting A L) es) ∧
      OccR c.prog A Φ.instance.definition Γ ns os Φ.operators Φ.owner o.e o.a ∧
      FrameTyW c.prog A Φ Γ ns ∧
      (∀ X, BudgetEnv c A L es (if mode then o.C else o.W) Φ os X True) ∧
      ∀ i p, o.e.parts[i]? = some p → (o.e.bodyOp? = none ∨ i = 0) →
        CntB (c.accepting A L) ⟨Φ,p⟩ (kidCnt c.prog A L.rows mode (if mode then o.C else o.W) o.e o.a i) :=
  by
    obtain ⟨Γ,ns,os,site,occ,ty,env,kids⟩ := entry_mixed_kids_ok hS hT pos frame good held con
    exact ⟨Γ,ns,os,site,occ,ty,env,fun i p part index => (kids i p part index).toCntB⟩

/-- Finite samples can assign each endpoint to any of its original sources.
Deleting each of the three maker classes in turn counts every source twice. -/
theorem entry_pair_outputs (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (choice : ClassChoice (c.accepting A L) ch)
    (rep : ∀ τ a, rec τ a → ARec.Rep (c.accepting A L) τ a)
    (source : Place → Place → Prop) (n : Nat)
    (pairs : ∀ (omitClass : Option Bool) (t s : Finset Place),
      (∀ π ∈ s, π ∈ KCanon .must (c.accepting A L) ch e.place rec ∧
        entryRowClass (c.accepting A L) (c.widening A L) A π.frame.instance ≠ omitClass ∧ ∃ τ, source π τ) →
      ∑ π ∈ s, (t.filter (fun σ => σ ∈ directAt (c.accepting A L)
        (fun τ => Ids .must (c.accepting A L) ch e.place rec τ ∧ ¬ Canon (c.accepting A L) ch 0 τ τ)
        π source)).card ≤ 2 * n) :
    FinLe (directOutputs .must (c.accepting A L) ch e.place rec Set.univ source) (3 * n) := by
  let w := c.accepting A L
  let safe (τ : Place) := Ids .must w ch e.place rec τ ∧ ¬ Canon w ch 0 τ τ
  let K := KCanon .must w ch e.place rec
  apply direct_sources_of_weights (source := source) (safe := safe) (K := K ∩ Set.univ)
    ((canon_accepting_exact hS hT he choice rep).mono Set.inter_subset_left)
  intro t s hs
  let weight (π : Place) := (t.filter fun σ => σ ∈ directAt w safe π source).card
  let tag (π : Place) := entryRowClass w (c.widening A L) A π.frame.instance
  have pair (x : Option Bool) : ∑ π ∈ s, (if tag π ≠ x then weight π else 0) ≤ 2 * n := by
    rw [← Finset.sum_filter]
    apply pairs x t
    intro π h
    obtain ⟨mem,ne⟩ := Finset.mem_filter.mp h
    exact ⟨(hs π mem).1.1,ne,(hs π mem).2⟩
  have total := Nat.add_le_add (Nat.add_le_add (pair none) (pair (some false))) (pair (some true))
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib] at total
  have twice : ∀ π : Place, (if tag π ≠ none then weight π else 0) +
      (if tag π ≠ some false then weight π else 0) + (if tag π ≠ some true then weight π else 0) =
      2 * weight π := by
    intro π
    rcases tag π with _ | (_|_) <;> simp [two_mul]
  simp_rw [twice] at total
  rw [← Finset.mul_sum] at total
  change ∑ π ∈ s, weight π ≤ 3 * n
  omega

/-- Use the planner occurrence paired to the run node by position. Concrete and
zero-position frames retain their respective operand environments. -/
theorem entry_pair_site_outputs (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (choice : ClassChoice (c.accepting A L) ch)
    (rep : ∀ τ a, rec τ a → ARec.Rep (c.accepting A L) τ a)
    (source : Place → Place → Prop) (notSize : ∀ π τ, source π τ → ∀ m u, π.expr ≠ .sizeOf m u)
    (weight : Occ → Bool → Nat) (reserve : Occ → Nat)
    (price : ∀ o, min (o.F * max (weight o true) (weight o false))
      (o.F * weight o true + o.sa * weight o false) ≤ 2 * reserve o)
    (perSite : ∀ o mode S Φ, (∀ b, ReceiverSite c A L es b S o) → liftFM (c.accepting A L) Φ ∈ S →
      GoodF (c.accepting A L) A Φ → ForceFrame c A L es Φ → (mode = true → Concrete Φ) →
      AtMost (directAt (c.accepting A L)
        (fun τ => Ids .must (c.accepting A L) ch e.place rec τ ∧ ¬ Canon (c.accepting A L) ch 0 τ τ)
        ⟨Φ,o.e⟩ source) (weight o mode)) :
    FinLe (directOutputs .must (c.accepting A L) ch e.place rec Set.univ source)
      (3 * ((occs c.prog A L.rows).map reserve).sum) := by
  let w := c.accepting A L
  let u := c.widening A L
  apply entry_pair_outputs hS hT he choice rep
  intro omitClass t s hs
  have inside := fun π h => (hs π h).1
  have held := fun π h => ids_cwm_accepting hS hT he choice rep (inside π h).1
  let I := entryPairInst w u A s omitClass
  have defn : ∀ d i, i ∈ I d → i.definition = d := fun d i hi =>
    instSM_defn s d i (Finset.mem_filter.mp hi).1
  have typed := fun d i (hi : i ∈ I d) =>
    instSM_instTyW (w' := u) (fun π hπ => (held π hπ).1) d i (Finset.mem_filter.mp hi).1
  let out (π : Place) := t.filter (fun σ => σ ∈ directAt w
    (fun τ => Ids .must w ch e.place rec τ ∧ ¬ Canon w ch 0 τ τ) π source)
  rw [← List.sum_map_mul_left]
  apply sum_le_occsF (liftPM w) c.prog A L.rows (MfM c A L) I s (fun π => (out π).card)
  · intro π hπ missing
    have inPair : π.frame.instance ∈ I π.frame.instance.definition :=
      Finset.mem_filter.mpr ⟨instSM_self hπ,(hs π hπ).2.1⟩
    obtain root | sz := cover_must hS L.rows I (held π hπ).1 (lpm_of_cwm (held π hπ).2) inPair
    · exact (missing root).elim
    · obtain ⟨m,v,eq⟩ := sizeOfPlaces_expr sz
      obtain ⟨τ,src⟩ := (hs π hπ).2.2
      exact (notSize π τ src m v eq).elim
  · intro d D hd ro hr x node
    rw [sum_atNode]
    let S := atNode w s x.1.2.2.2.2 x.1.1
    have supports := entryPair_nodes hS choice held inside omitClass d D hd ro hr
    have occ := rootNodes_zip_nodeOcc c.prog A L.rows (MfM c A L) (I d) d ro x node
    have mem {π : Place} (h : π ∈ S) : π ∈ s ∧ π.expr = x.1.1 ∧ liftFM w π.frame ∈ x.1.2.2.2.2 :=
      ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
    have zero := fun π h => SrcM.zeroCh hS ⟨lpm_of_cwm (held π h).2,OutcomeChain.goodP_frame (held π h).1⟩
    have frames : S.card ≤ x.2.F := by
      apply LE.le.trans _ (occ.2.1 ▸ (supports x.1 (List.of_mem_zip node).1).1)
      apply Finset.card_le_card_of_injOn (fun π => liftFM w π.frame) (fun π h => (mem h).2.2)
      intro π hp τ ht eq
      exact Place.mk.injEq .. |>.mpr ⟨liftFM_inj (zero π (mem hp).1) (zero τ (mem ht).1) eq,
        (mem hp).2.1.trans (mem ht).2.1.symm⟩
    have marked : (S.filter fun π => ¬ Concrete π.frame).card ≤ x.2.sa := by
      apply (nonconcrete_atNode w s x.1.2.2.2.2 x.1.1 zero).trans
      apply forall₂_mem_zip (R := fun (n : Node) (o : Occ) => (n.2.2.2.2.filter HasFirst).card ≤ o.sa) _ x node
      apply first_occ
      · change ((rootFrames (I d) ro.1).filter HasFirst).card ≤ 0
        apply Nat.le_of_eq
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro Φ h
        obtain ⟨inRoot,first⟩ := Finset.mem_filter.mp h
        obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp inRoot
        simp [HasFirst,Frame.bound] at first
      · exact supports
    have cost (b : Bool) (π : Place) (hπ : π ∈ S) (con : b = true → Concrete π.frame) :
        (out π).card ≤ weight x.2 b := by
      have sites := fun mode => (receiverSites hS hT mode hd hr (defn d) (typed d) _ x node).2
      have eq := occ.1
      have g := held π (mem hπ).1
      have sel := entry_selected_binds hS hT he choice rep (inside π (mem hπ).1).1
      obtain ⟨V,inc,card⟩ := perSite x.2 b _ π.frame sites (mem hπ).2.2 g.1.inv.2 ⟨sel,g.2⟩ con
      apply (Finset.card_le_card (fun σ h => inc σ ?_)).trans card
      have same := (mem hπ).2.1.trans eq
      simpa only [← same] using (Finset.mem_filter.mp h).2
    have a := (Finset.sum_le_card_nsmul (S.filter fun π => Concrete π.frame) (fun π => (out π).card)
      (weight x.2 true) (fun π h => cost true π (Finset.mem_filter.mp h).1 (fun _ => (Finset.mem_filter.mp h).2))).trans
      (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans frames))
    have b := (Finset.sum_le_card_nsmul (S.filter fun π => ¬ Concrete π.frame) (fun π => (out π).card)
      (weight x.2 false) (fun π h => cost false π (Finset.mem_filter.mp h).1 (fun h => by cases h))).trans
      (Nat.mul_le_mul_right _ marked)
    have both := Nat.add_le_add a b
    rw [Finset.sum_filter_add_sum_filter_not] at both
    apply LE.le.trans (le_min ?_ both) (price x.2)
    apply (Finset.sum_le_card_nsmul S _ _ ?_).trans (Nat.mul_le_mul_right _ frames)
    intro π h
    by_cases con : Concrete π.frame
    · exact (cost true π h (fun _ => con)).trans (le_max_left ..)
    · exact (cost false π h (fun eq => by cases eq)).trans (le_max_right ..)

theorem must_member_unit_outputs [policy : ReadPolicy c.prog] [ReadCoverage (c.accepting A L) policy]
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (choice : ClassChoice (c.accepting A L) ch)
    (rep : ∀ τ a, rec τ a → ARec.Rep (c.accepting A L) τ a) :
    let w := c.accepting A L
    FinLe (directOutputs .must w ch e.place rec Set.univ (fun π τ => DirectSource w π τ ∨ KeySource w π τ))
      (((occs c.prog A L.rows).map (fun o => 3 * (mustDirectPrice c.prog A L.rows o + keyReserve c.prog A L.rows o))).sum) := by
  intro w
  have E := env_accepting hS
  have F := famW_accepting hS
  have req := accepting_request_rows c A L
  let safe (τ : Place) := Ids .must w ch e.place rec τ ∧ ¬ Canon w ch 0 τ τ
  have target (τ : Place) (h : safe τ) : GoodP w A τ ∧ HoldF (LegitA w A) τ.frame := by
    obtain ⟨good,made⟩ := ids_cwm_accepting hS hT he choice rep h.1
    exact ⟨good,noncanonical_must_site made h.2⟩
  have direct := entry_pair_site_outputs hS hT he choice rep (DirectSource w) (fun _ _ h => h.not_size)
    (directWeight c.prog A L.rows) (mustDirectPrice c.prog A L.rows) (fun o => by
      apply (min_le_right ..).trans
      change directReserve c.prog A L.rows o ≤ _
      cases form : o.e <;> first
        | rw [directReserve_unit _ _ _ _ form]; simp [mustDirectPrice,form]
        | rw [directReserve_project _ _ _ _ form]; simp [mustDirectPrice,form]; omega
        | simp [directReserve,directWeight,mustDirectPrice,form]) (fun o mode S Φ pos frame good held con => by
      obtain ⟨Γ,ns,os,site,-,-,-,kids⟩ := entry_mixed_kids hS hT (pos mode) frame good held con
      exact direct_site_of_kids (w := w) (policy := policy) F E rfl req site target mode (fun _ => kids))
  have keys := entry_pair_site_outputs hS hT he choice rep (KeySource w)
    (by rintro π τ ⟨l,t,j,ps,form,-⟩ m u h; rcases form with eq | eq <;> rw [eq] at h <;> cases h)
    (fun o _ => keyWeight c.prog A L.rows o) (keyReserve c.prog A L.rows)
    (fun o => (min_le_left ..).trans (by simp [keyReserve]; omega)) (fun o mode S Φ pos frame good held con => by
      -- Key members always use the aggregate element count in the abstract environment.
      obtain ⟨Γ,ns,os,-,-,-,-,kids⟩ := entry_mixed_kids hS hT (pos false) frame good held (fun h => by cases h)
      exact key_outputs_of_kids (w := w) (policy := policy) F E rfl req target (fun _ => kids))
  rw [List.sum_map_mul_left,List.sum_map_add,Nat.mul_add]
  apply (direct.union keys).mono
  rintro σ ⟨τ,⟨π,k,src | src⟩,ok,out⟩
  · exact Or.inl ⟨τ,⟨π,k,src⟩,ok,out⟩
  · exact Or.inr ⟨τ,⟨π,k,src⟩,ok,out⟩

end Lemma.Link.QueryTop
