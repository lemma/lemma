module
public import Proofs.Query.RoomLedgerGraphRegions
public import Proofs.Query.RoomCountRenOwnM
public import Proofs.Query.RoomCountEntCount

/-! Counting the places that can produce objects below one row root. The
innermost root pays for each instance once, even when it is below other rows.
The same multiplicative frame count applies in both modes. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren
  Lemma.Ir.FrameHold Lemma.Ir.BoundProof Lemma.Ir.OutcomeChain
  Lemma.Link.RoomCount Lemma.Link.QueryWorld Lemma.Link.RoomLedger

variable {w w' : World} {A : Annotations} {L : Limits} {B : Key} {dd : Nat}
  {r : Key → Option ReqVal} {π : Place}

/-- Every instance reached below a row root is a world instance, even at
the accepting entry. A supplied positive row and an inherited entry binder
are impossible below a zero row. -/
theorem madeL_below (hz : ∀ k, w'.ctx.req k ≠ none → Segment.position 0 ∉ k)
    {i : Instance} (made : MadeLM w w' A i) {n : Nat} (root : RootAt i.path n) :
    MadeL w A i := by
  induction made with
  | root => exact (no_root_nil root).elim
  | @row d q l k allowed row =>
    rcases row with row | ⟨len,req,lo,hi⟩
    · exact .row allowed (.inl row)
    · rcases rootAt_row root with ⟨le,small⟩ | last
      · obtain ⟨_,_,_,pos⟩ := small
        exact (hz _ (by rw [req]; simp) (List.mem_append_left _ (List.mem_of_getElem? pos))).elim
      · omega
  | @app Φ f m args good frame parent ih =>
    obtain ⟨le,atParent⟩ := rootAt_app root
    have own := regionL_frame (regionF_lpm frame) atParent
    let K := Below (Φ.instance.path.take n) (Φ.instance.path.take n)
    have zero (p : Key) (hp : K p) : Segment.position 0 ∈ p :=
      MadeXProof.zero_of_rootAt (QueryClose.rootAt_of_take_prefix atParent (hp.elim id id))
    have fix : ∀ p, K p → id p = p := fun _ _ => rfl
    refine .app good ?_ (ih atParent)
    rw [← oF_fix fix own]
    refine FrameHold.hold_rF (C := LPM w w' A) (C' := LP w A) (K := K) ?_ ?_ frame own
    · intro j hj oj
      rwa [oI_fix fix oj]
    · intro Ψ op t j bind oΨ ot
      rw [oF_fix fix oΨ, oT_fix fix ot]
      exact ⟨bind.1,bind.2.1.elim id (fun he => absurd (zero _ (oI_path _ (oF_instance K oΨ))) he.2.1),
        bind.2.2.1⟩

theorem cw_below (hz : ∀ k, w'.ctx.req k ≠ none → Segment.position 0 ∉ k)
    {Φ : Frame} (frame : HoldF (CWM w w' A) Φ) (shape : ∃ q l, B = q ++ [.label l,.position 0])
    (pre : B <+: Φ.instance.path) : HoldF (CW w A) Φ := by
  let K := Below B B
  have fix : ∀ p, K p → id p = p := fun _ _ => rfl
  have own := regionL_frame (regionF_cwm frame) (RoomCount.rootAt_of_prefix shape pre)
  rw [← List.prefix_iff_eq_take.mp pre] at own
  rw [← oF_fix fix own]
  refine FrameHold.hold_rF (C := CWM w w' A) (C' := CW w A) (K := K) ?_ ?_ frame own
  · intro j hj oj
    rw [oI_fix fix oj]
    exact ⟨madeL_below hz hj.1 (RoomCount.rootAt_of_prefix shape ((oI_path _ oj).elim id id)),hj.2⟩
  · intro Ψ op t j bind oΨ ot
    rw [oF_fix fix oΨ, oT_fix fix ot]
    refine ⟨bind.1,bind.2.1.elim id ?_,bind.2.2.1⟩
    intro he
    obtain ⟨q,l,rfl⟩ := shape
    exact (he.2.1 (((oI_path _ (oF_instance K oΨ)).elim id id).subset (by simp))).elim

structure RegionalPlace (w : World) (A : Annotations) (r : Key → Option ReqVal)
    (B : Key) (π : Place) : Prop where
  good : GoodP w A π
  frame : HoldF (CW w A) π.frame
  path : FramesSitedProof.HoldF (KC w A r) π.frame
  below : B <+: Place.path π

structure RegionalInstance (w : World) (A : Annotations) (r : Key → Option ReqVal)
    (B : Key) (i : Instance) : Prop where
  good : GoodI w A i
  held : HoldI (CW w A) i
  path : FramesSitedProof.HoldI (KC w A r) i
  below : B <+: i.path

noncomputable def lastRow (i : Instance) : Key := i.path.take (innerOf i.path)

theorem RegionalInstance.endFacts {i : Instance} (h : RegionalInstance w A r B i)
    (shape : ∃ q l, B = q ++ [.label l,.position 0]) :
    InOwn (lastRow i) i ∧ B <+: lastRow i ∧ KeyOK w A r id (lastRow i) ∧
    Key.rows (lastRow i) ≤ w.rowLimit ∧ ∃ g, IsRoot w (lastRow i) g := by
  have base := RoomCount.rootAt_of_prefix shape h.below
  have inner := innermost_innerOf i.path
  have hr := (inner.resolve_left (fun hn => hn.2 _ base)).1
  have le := (inner.resolve_left (fun hn => hn.2 _ base)).2 _ base
  have rows := QueryDepthW.Rank.RKR.goodI_rows h.good
  have roots := (region_inst (kc_region h.path.sizeFrame).instance').2.1
  have path := h.path.holds.2.2
  have ok : KeyOK w A r id i.path :=
    ⟨fun j hj => ⟨roots j hj,rfl,(rows_le_prefix (List.take_prefix j _)).trans rows⟩,
      path.req,path.opn⟩
  refine ⟨⟨List.take_prefix ..,?_⟩,?_,ok.prefix (List.take_prefix ..),
    (rows_le_prefix (List.take_prefix ..)).trans rows,roots _ hr⟩
  · simpa only [lastRow,List.length_take_of_le hr.le_length] using inner
  · have hpre := List.take_prefix B.length (lastRow i)
    rwa [show (lastRow i).take B.length = B by
      unfold lastRow
      rw [List.take_take,Nat.min_eq_left le,← List.prefix_iff_eq_take.mp h.below]] at hpre

/-- An application can produce an instance even if the callee has no
members. Charge the application at its maker in the same own region. -/
structure RegionalProducer (w : World) (A : Annotations) (r : Key → Option ReqVal)
    (B : Key) (π : Place) : Prop where
  good : GoodP w A π
  frame : HoldF (LP w A) π.frame
  origin : ∃ i, RegionalInstance w A r B i ∧ π.frame.instance ∈ ancL w A i ∧
    InOwn (lastRow i) π.frame.instance

theorem RegionalPlace.inst (h : RegionalPlace w A r B π) :
    RegionalInstance w A r B π.frame.instance :=
  ⟨QueryDepthW.Rank.RKR.goodF_inst h.good.inv.2,h.frame.instance',h.path.instance',h.below⟩

theorem RegionalPlace.producer (h : RegionalPlace w A r B π)
    (shape : ∃ q l, B = q ++ [.label l,.position 0]) : RegionalProducer w A r B π :=
  ⟨h.good,lp_of_cw h.frame,_,h.inst,self_mem_ancL _,(h.inst.endFacts shape).1⟩

noncomputable def regionalWeight (P : Program) (A : Annotations) (N d : Nat) : Nat :=
  let F := regionFrames P A N d
  ((occW P A N true F).map (·.F)).sum + sized P F

/-- Count a finite sample of producers without canonicalizing it. The
representative may already have been chosen at an earlier table. -/
theorem regional_place_count (E : Demand.Env w A L) (V : ChWorld w A L)
    (pin : OutcomeChain.PinW w A) (hz : ∀ k, r k ≠ none → Segment.position 0 ∉ k)
    (req : ∀ k v, w.ctx.req k = some v → r k = some v)
    (shape : ∃ q l, B = q ++ [.label l,.position 0])
    (siteB : w.ctx.evidence.site (zeroToOne B) = some dd)
    (s : Finset Place) (hs : ∀ π ∈ s, RegionalProducer w A r B π) :
    s.card ≤ regionalWeight w.ctx.prog A L.rows dd := by
  let P := w.ctx.prog
  let Fr := regionFrames P A L.rows dd
  have : Nonempty Instance := ⟨w.ctx.rootInstance⟩
  choose! pick held ancestor own using fun π hπ => (hs π hπ).origin
  let source (π : Place) : Place := ⟨(pick π).sizeFrame,π.expr⟩
  let seeds := s.image source
  have seeded : ∀ π ∈ seeds, HoldF (CW w A) π.frame := by
    intro π hπ
    obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp hπ
    exact (held ρ hρ).held.sizeFrame
  let last (π : Place) := lastRow (pick π)
  let ends := s.image last
  have endSite : ∀ R ∈ ends, ∃ d, w.ctx.evidence.site (zeroToOne R) = some d := by
    intro R mem
    obtain ⟨π,hπ,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨_,_,_,_,g,root⟩ := (held π hπ).endFacts shape
    exact ⟨g,isRoot_site E root⟩
  choose! site siteAt using endSite
  have sites (R : Key) (mem : R ∈ ends) :
      B <+: R ∧ RootAt R B.length ∧ KeyOK w A r id R ∧
      w.ctx.evidence.site (zeroToOne R) = some (site R) ∧ Key.rows R ≤ L.rows ∧
      ∃ q l, R = q ++ [.label l,.position 0] := by
    obtain ⟨π,hπ,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨-,pre,ok,rows,_,root⟩ := (held π hπ).endFacts shape
    exact ⟨pre,RoomCount.rootAt_of_prefix shape pre,ok,
      siteAt (last π) (Finset.mem_image_of_mem _ hπ),rows.trans_eq E.hyp.rows,root.shape⟩
  let I (d : Nat) := (instS w A seeds d).filter fun i => InstTyW P A i ∧ ∃ R ∈ ends, InOwn R i
  have hi : ∀ d i, i ∈ I d → i.definition = d :=
    fun d i h => instS_defn seeds d i (Finset.mem_filter.mp h).1
  have hit : ∀ d i, i ∈ I d → InstTyW P A i :=
    fun d i h => (Finset.mem_filter.mp h).2.1
  have hI (d : Nat) : (I d).card ≤ Fr d := by
    have seed := row_roots_seed E hz ends site B dd siteB sites
    have total := row_roots_own_frames P A L.rows dd _ ends site seed (P.definitions.length+1) d
    have incl : I d ⊆ ends.biUnion (fun R => (instS w A seeds d).filter (InOwn R)) := by
      intro i mem
      obtain ⟨m,_,R,hR,ownR⟩ := Finset.mem_filter.mp mem
      exact Finset.mem_biUnion.mpr ⟨R,hR,Finset.mem_filter.mpr ⟨m,ownR⟩⟩
    have empty : ∀ k, w.ctx.req k ≠ none → Segment.position 0 ∉ k := by
      intro k hk
      obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp hk
      exact hz k (by rw [req _ _ hv]; simp)
    refine (Finset.card_le_card incl).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum (fun R hR => ownInsts_card E pin empty seeded
        (sites R hR).2.2.2.2.2 (sites R hR).2.2.2.1 L.rows d)).trans ?_))
    simpa [Fr,ownFrames,regionFrames,depthFuel,Nat.add_mul] using total
  have src : ∀ π ∈ s, LiftSrc w π.frame := by
    intro π hπ
    have leg := legit_of_lp (hs π hπ).frame
    exact ⟨leg,zeroCh_of_legit V.fix (hs π hπ).good.inv.2 leg⟩
  have cover : s.image liftP ⊆ ((BoundProof.rootPlaces P A L.rows (gMemo w A) I) ++
      sizeOfPlaces P I).toFinset := by
    intro p hp
    obtain ⟨π,hπ,rfl⟩ := Finset.mem_image.mp hp
    exact List.mem_toFinset.mpr (List.mem_append.mpr (lift_cover_g E.shaped V L.rows I
      (hs π hπ).good (src π hπ).1 (src π hπ).2 (pin_of_lp (hs π hπ).frame)
      (Finset.mem_filter.mpr ⟨mem_instS.mpr ⟨⟨source π,Finset.mem_image_of_mem _ hπ,
        ancestor π hπ⟩,rfl⟩,goodP_instTyW (hs π hπ).good,last π,Finset.mem_image_of_mem _ hπ,own π hπ⟩)))
  have count := rootPlaces_sum_leR P A L.rows true Fr (gMemo w A) I (fun _ => 1) (·.F) (by
    intro d D hd ro hro x hx
    simp only [List.map_const', List.sum_replicate_nat, Nat.mul_one, Finset.length_toList]
    exact entNodes_card V _ d _ _ _ _ (Fr d) _ _ _ _ _ (E.shaped d D hd ro.2 (List.mem_map_of_mem hro))
      (Nat.lt_succ_self _) ((card_rootFrames _ _).trans (hI d))
      (within_world V E.hyp I hi hit d D hd ro hro) x hx)
  simp only [List.map_const',List.sum_replicate_nat,Nat.mul_one] at count
  have sizes : (sizeOfPlaces P I).length ≤ sized P Fr := by
    simp only [sizeOfPlaces,sized,List.length_flatMap,List.length_map]
    refine list_sum_le _ _ _ fun p _ => ?_
    simp only [List.map_const',List.sum_replicate,smul_eq_mul,Finset.length_toList]
    exact Nat.mul_le_mul_right _ (hI _)
  rw [← Finset.card_image_of_injOn (liftP_injOn (X := ↑s) src)]
  refine (Finset.card_le_card cover).trans ((List.toFinset_card_le _).trans ?_)
  rw [List.length_append]
  exact Nat.add_le_add count sizes

open Lemma.Link.QueryClose Lemma.Link.QueryCanon Lemma.Ir.QueryDepthW.Rank

variable {T : List Key} {Ask : List Key → Place → Prop}

/-- Both roots at the actual turn have the same site, including when the
chosen representative was met strictly earlier. -/
def TurnSites (w : World) (A : Annotations) (r : Key → Option ReqVal)
    (Ask : List Key → Place → Prop) (T : List Key) : Prop :=
  ∀ R π, TurnAt w Ask T R π →
    (∃ d, OneClass w R (firstMet w T R) d) ∧ RegionalPlace w A r R π ∧
    RegionalPlace w A r (firstMet w T R) (rP (swapK R (firstMet w T R)) π)

theorem turn_sites (E : Demand.Env w A L) {C : FrameHold.Check} (K : Keeps w A C)
    (lower : ∀ {Φ : Frame} {R : Key}, HoldF C Φ → (∃ q l, R = q ++ [.label l,.position 0]) →
      R <+: Φ.instance.path → HoldF (CW w A) Φ)
    (pos : ReqPos r) (req : ∀ k v, w.ctx.req k = some v → r k = some v)
    {entry : Place} (good : GoodP w A entry)
    (path : FramesSitedProof.HoldF (KC w A r) entry.frame) (keys : HoldF C entry.frame)
    (start : ∀ {t p}, Ask t p → AskedM w t entry p)
    (met : ∀ t, Demand.Run w Ask t → GoodMet w t) (run : Demand.Run w Ask T) :
    TurnSites w A r Ask T := by
  have checks := fun t (rt : Demand.Run w Ask t) (paths : ∀ k ∈ t, PathOK w A r k)
    p (ask : Ask t p) => asked_checks E K pos req (met t rt) paths good path keys (start ask)
  have paths := run_paths E pos req met
    (fun t rt ps p a => ⟨(checks t rt ps p a).1,(checks t rt ps p a).2.1⟩) run
  have table := fun k hk => (paths k hk).1
  have gm := met T run
  have ch := firstMet_choice E (goodMet_roots gm)
  rintro R π ⟨inside,diff,p,s,n,ask,loop,first,rfl⟩
  let R := (Place.path π).take n
  obtain ⟨kc,gp,kp⟩ := checks T run table p ask
  obtain ⟨gπ,kπ⟩ := loop_keys E K gm ch pos table loop gp kp kc
  have pπ := loop_kc E pos gm ch table loop kc
  have own := region_frame (kc_region pπ) first.1
  obtain ⟨d,root⟩ := (region_inst (kc_region pπ).instance').2.1 n first.1
  have same := ch.rep R d root
  have pre := List.take_prefix n (Place.path π)
  have pre' : firstMet w T R <+: Place.path (rP (swapK R (firstMet w T R)) π) := by
    rw [path_rP,swap_one pre]
    exact List.prefix_append ..
  have g' := (next_props E ch pre (fun _ => ⟨d,root⟩) (fun _ => own)).1.mpr gπ
  rw [next_swap diff] at g'
  have mem := List.mem_of_find?_eq_some (firstMet_met inside)
  exact ⟨⟨d,same⟩,⟨gπ,lower kπ root.shape pre,pπ,pre⟩,
    ⟨g',lower (K.swap same kπ own) same.root2.shape pre',
      kc_swap E pos same (gm _ mem).2.1 (table _ mem) pπ own,pre'⟩⟩

variable {c : Ctx} {es : List Entry} {e : Entry}

theorem turn_sites_query (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (run : QRun c A L e T) :
    TurnSites (c.widening A L) A c.req (QAsk c A L e) T := by
  have E := env_widening hS
  exact turn_sites E (keeps_cw E E.openKey (req_noZero hS)) (fun h _ _ => h)
    hS.intake.2.1 (fun _ _ h => h) (answer_good_widening hS _ hT e he)
    (entry_kc_widening hS hT he) (entry_cw_widening hS hT he) (fun a => ⟨e.place,.entry,a⟩)
    (fun _ rt => (run_query hS hT he rt).1) run

theorem turn_sites_must (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (run : MRun c A L e T) :
    TurnSites (c.accepting A L) A c.req (MAsk c A L e) T := by
  have E := env_accepting hS
  exact turn_sites E (keeps_cwm E E.openKey (fun _ => rfl) (w' := c.widening A L) (req_noZero hS))
    (cw_below (req_noZero hS)) hS.intake.2.1 (fun _ _ h => nomatch h)
    (answer_good_accepting hS _ hT e he) (entry_kc_accepting hS hT he)
    (entry_cwm_accepting hS hT he) (fun a => a) (fun _ rt => (run_must hS hT he rt).1) run

theorem RegionalPlace.own (h : RegionalPlace w A r B π) (root : IsRoot w B dd) :
    oP (Below B B) π := by
  have f := region_frame (kc_region h.path) (RoomCount.rootAt_of_prefix root.shape h.below)
  rwa [← List.prefix_iff_eq_take.mp h.below] at f

end Lemma.Link.QueryTop
