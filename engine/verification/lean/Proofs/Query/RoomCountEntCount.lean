module
public import Proofs.Query.RoomCountEntEntry
public import Proofs.Query.RoomCountEntNodes
public import Proofs.Query.RoomCountRenOwnInst
public import Proofs.ApplicationFirst
public import Proofs.QueryOutcomeProgressWorld

/-! The entry set of the own region of a root. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Demand Lemma.Ir.Ren
  Lemma.Ir.OutcomeChain Lemma.Ir.OutcomeReach ThunkProv

variable {w : World} {A : Annotations} {L : Limits}

/-- The member, size and application entry places of one instance. -/
noncomputable def instanceEntries (A : Annotations) (i : Instance) (D : Definition) :
    List Place :=
  (D.members.map fun m => ⟨i.frame m.label, m.expr⟩) ++
  (D.tables.flatMap fun t => t.rows.map fun r => ⟨i.sizeFrame, .sizeOf t.measure r.name⟩) ++
  ((D.rootsOf A i.definition).flatMap fun ro =>
    ((Expr.occ 0 ro.2.2 ro.2.1).filter (fun o => o.1 matches .apply _ _ _)).map fun o =>
      ⟨i.frameOf ro.1, o.1⟩)

theorem instanceEntries_length (i : Instance) {D : Definition}
    (hD : w.ctx.prog.definitions[i.definition]? = some D) :
    (instanceEntries A i D).length ≤ Room.rootPlaces w.ctx.prog A i.definition := by
  unfold instanceEntries Room.rootPlaces
  rw [hD]
  simp only [List.length_append, List.length_map, List.length_flatMap]
  unfold appsOf Definition.occs Definition.roots
  simp only [hD, List.flatMap_map, List.filter_flatMap, List.length_flatMap]
  exact Nat.le_refl _

/-- The non-element entry places of the supplied sets of instances. -/
noncomputable def instanceEntrySet (w : World) (A : Annotations) (I : Nat → Finset Instance) :
    Finset Place :=
  listUnion (List.range w.ctx.prog.definitions.length) fun d =>
    match w.ctx.prog.definitions[d]? with
    | none => ∅
    | some D => (I d).biUnion fun i => (instanceEntries A i D).toFinset

theorem instanceEntrySet_card (I : Nat → Finset Instance) (H : Nat → Nat)
    (hi : ∀ d i, i ∈ I d → i.definition = d) (hI : ∀ d, (I d).card ≤ H d) :
    (instanceEntrySet w A I).card ≤ ((List.range w.ctx.prog.definitions.length).map fun d =>
      H d * Room.rootPlaces w.ctx.prog A d).sum := by
  refine (card_listUnion _ _).trans (list_sum_le _ _ _ fun d hd => ?_)
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp (by simpa using List.mem_range.mp hd :
    (w.ctx.prog.definitions[d]?).isSome)
  rw [hD]
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ i ∈ I d, Room.rootPlaces w.ctx.prog A d := by
      refine Finset.sum_le_sum fun i hI' => (List.toFinset_card_le _).trans ?_
      have he := hi _ _ hI'
      simpa only [he] using instanceEntries_length (w := w) (A := A) i (he ▸ hD)
    _ = _ := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (hI d)

theorem good_size_entry (E : Demand.Env w A L) {i : Instance} {m u : Nat}
    (h : GoodP w A ⟨i.sizeFrame, .sizeOf m u⟩) :
    ∃ D t r, w.ctx.prog.definitions[i.definition]? = some D ∧ t ∈ D.tables ∧
      r ∈ t.rows ∧ t.measure = m ∧ r.name = u := by
  obtain ⟨⟨rank, layer, hT⟩, -⟩ := h.inv
  obtain ⟨d, Γ, ns, ops, a, hd, ho, -, -⟩ := hT
  exact hd ▸ (occR_sizeOf E.hyp.setup ho).2.2

/-- Every non-element entry kind is counted in the list of its instance. -/
theorem mem_instanceEntrySet (E : Demand.Env w A L) {I : Nat → Finset Instance} {π : Place}
    (hI : π.frame.instance ∈ I π.frame.instance.definition) (hg : GoodP w A π)
    (hk : EntKind w A π) : liftP π ∈ instanceEntrySet w A I ∨ ∃ e Φ, π = ⟨Φ, e⟩ ∧ ElemSite w A e Φ := by
  have add : ∀ {i : Instance} {D : Definition} {σ : Place},
      w.ctx.prog.definitions[i.definition]? = some D → i ∈ I i.definition →
      σ ∈ instanceEntries A i D → σ ∈ instanceEntrySet w A I := by
    intro i D σ hD hi hσ
    refine mem_listUnion (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hD).1) ?_
    rw [hD]
    exact Finset.mem_biUnion.mpr ⟨i, hi, List.mem_toFinset.mpr hσ⟩
  cases hk with
  | @member i l D m hD hm =>
    refine Or.inl (add hD hI (List.mem_append_left _ (List.mem_append_left _ ?_)))
    have he : m.label = l := by simpa using List.find?_some hm
    exact List.mem_map.mpr ⟨m, List.mem_of_find?_eq_some hm, by rw [he]; rfl⟩
  | size =>
    obtain ⟨D, t, r, hD, ht, hr, rfl, rfl⟩ := good_size_entry E hg
    exact Or.inl (add hD hI (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨r, hr, rfl⟩⟩))))
  | @app i n l e he =>
    have hLift : liftP ⟨i.frameOf l, e⟩ = ⟨i.frameOf l, e⟩ := by cases l <;> rfl
    rw [hLift]
    have ha : w.ctx.prog.ApplicationAt A i.definition n l e := by
      change w.ctx.prog.application w.ctx.ann i.definition n = some (l, e) at he
      rw [E.ann] at he
      exact Program.application_at E.shaped he
    obtain ⟨D, hD, ro, hro, ho, o, hmem, -, hex, f, args, heq⟩ := ha
    refine Or.inl (add hD hI (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ro, hro, ?_⟩)))
    refine List.mem_map.mpr ⟨o, List.mem_filter.mpr ⟨hmem, by rw [hex, heq]⟩, ?_⟩
    rw [ho, hex]
  | thunk h => exact Or.inr ⟨_, _, rfl, h⟩

/-- The lifted places at producer occurrences, paired with the region's frame counts. -/
noncomputable def prodEntrySet (w : World) (A : Annotations) (N : Nat)
    (I : Nat → Finset Instance) (Fr : Nat → Nat) : Finset Place :=
  listUnion w.ctx.prog.definitions.zipIdx fun (D, d) =>
    listUnion (D.rootsOf A d) fun ro =>
      listUnion ((rootNodes (gMemo w A) (I d) (w.ctx.prog.framesOf A N d) ro).zip
        (rootOccsR w.ctx.prog A N true Fr d ro)) fun p =>
        if p.2.prod then p.1.2.2.2.2.image (fun Φ => ⟨Φ, p.1.1⟩) else ∅

theorem prodEntrySet_card (E : Demand.Env w A L) (V : ChWorld w A L)
    (I : Nat → Finset Instance) (Fr : Nat → Nat)
    (hi : ∀ d i, i ∈ I d → i.definition = d)
    (hit : ∀ d i, i ∈ I d → InstTyW w.ctx.prog A i) (hI : ∀ d, (I d).card ≤ Fr d) :
    (prodEntrySet w A L.rows I Fr).card ≤
      ((occW w.ctx.prog A L.rows true Fr).map fun o => if o.prod then o.F else 0).sum := by
  let wt : Room.Occ → Nat := fun o => if o.prod then o.F else 0
  unfold prodEntrySet occW
  simp only [List.map_flatMap, Room.sum_flatMap_nat]
  rw [sum_range_zipIdx w.ctx.prog.definitions
    (fun d => ((occD w.ctx.prog A L.rows true d (Fr d)).map wt).sum)
    (fun D d => ((D.roots A d).map fun r =>
      ((occWF w.ctx.prog A L.rows true (SizeOf.sizeOf r.1 + 1) d
        (rootEnv w.ctx.prog A L.rows d) (rootEnv w.ctx.prog A L.rows d)
        [] false (Fr d) r.1 r.2).map wt).sum).sum)
    (fun d hd => by
      simp only [occD, List.getElem?_eq_getElem hd, List.map_flatMap, Room.sum_flatMap_nat])]
  refine (card_listUnion _ _).trans (list_sum_le _ _ _ ?_)
  rintro ⟨D, d⟩ hD
  have hd := List.mem_zipIdx_iff_getElem?.mp hD
  simp only [Definition.roots, List.map_map]
  refine (card_listUnion _ _).trans (list_sum_le _ _ _ fun ro hro => ?_)
  have align := occS_occWFR w.ctx.prog A L.rows true (gMemo w A) (SizeOf.sizeOf ro.2.1 + 1)
    (rootFrames (I d) ro.1) (w.ctx.prog.framesOf A L.rows d) (Fr d) false ro.2.2 ro.2.1 d
    (rootEnv w.ctx.prog A L.rows d) (rootEnv w.ctx.prog A L.rows d) [] false
  have hzip := List.map_snd_zip align.length_eq.ge
  change ((rootNodes (gMemo w A) (I d) (w.ctx.prog.framesOf A L.rows d) ro).zip
    (rootOccsR w.ctx.prog A L.rows true Fr d ro)).map Prod.snd =
    rootOccsR w.ctx.prog A L.rows true Fr d ro at hzip
  have hfit := E.shaped d D hd ro.2 (List.mem_map_of_mem hro)
  have hc := entNodes_card V (SizeOf.sizeOf ro.2.1 + 1) d
    (rootEnv w.ctx.prog A L.rows d) (rootEnv w.ctx.prog A L.rows d) [] false (Fr d)
    (rootFrames (I d) ro.1) (w.ctx.prog.framesOf A L.rows d) false ro.2.2 ro.2.1 hfit
    (Nat.lt_succ_self _) ((card_rootFrames _ _).trans (hI d))
    (within_world V E.hyp I hi hit d D hd ro hro)
  refine (card_listUnion _ _).trans ?_
  calc
    _ ≤ (((rootNodes (gMemo w A) (I d) (w.ctx.prog.framesOf A L.rows d) ro).zip
        (rootOccsR w.ctx.prog A L.rows true Fr d ro)).map fun p => wt p.2).sum := by
      refine list_sum_le _ _ _ fun p hp => ?_
      by_cases h : p.2.prod
      · simpa only [wt, h, ↓reduceIte] using Finset.card_image_le.trans (hc p hp)
      · simp [wt, h]
    _ = _ := by
      change _ = ((rootOccsR w.ctx.prog A L.rows true Fr d ro).map wt).sum
      simpa only [List.map_map, Function.comp_def] using
        congrArg (fun os => (os.map wt).sum) hzip

/-- A producer's frame and child belong to the producer count if its parent is a bound place. -/
theorem mem_prodEntrySet_of_root (E : Demand.Env w A L)
    {I : Nat → Finset Instance} {Fr : Nat → Nat} {ρ : Place}
    (hρ : ρ ∈ BoundProof.rootPlaces w.ctx.prog A L.rows (gMemo w A) I)
    {Φ : Frame} {x : Expr} (hP : ∀ F b a S, ρ.frame ∈ S →
      ProducedIn (gMemo w A) (ρ.expr, F, b, a, S) Φ x) :
    (⟨Φ, x⟩ : Place) ∈ prodEntrySet w A L.rows I Fr := by
  obtain ⟨d, D, ro, n, hD, hro, hn, Ψ, hΨ, rfl⟩ := mem_rootPlaces.mp hρ
  have align := occS_occWFR w.ctx.prog A L.rows true (gMemo w A) (SizeOf.sizeOf ro.2.1 + 1)
    (rootFrames (I d) ro.1) (w.ctx.prog.framesOf A L.rows d) (Fr d) false ro.2.2 ro.2.1 d
    (rootEnv w.ctx.prog A L.rows d) (rootEnv w.ctx.prog A L.rows d) [] false
  have hz := List.map_fst_zip align.length_eq.le
  change ((rootNodes (gMemo w A) (I d) (w.ctx.prog.framesOf A L.rows d) ro).zip
    (rootOccsR w.ctx.prog A L.rows true Fr d ro)).map Prod.fst =
    rootNodes (gMemo w A) (I d) (w.ctx.prog.framesOf A L.rows d) ro at hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hz.symm ▸ hn)
  have hfit := E.shaped d D hD ro.2 (List.mem_map_of_mem hro)
  have hx : ProducedIn (gMemo w A) p.1 Φ x := hP _ _ _ _ hΨ
  obtain ⟨q, hq, hpr, he, hΦ⟩ := entNodes_produced (SizeOf.sizeOf ro.2.1 + 1) d
    (rootEnv w.ctx.prog A L.rows d) (rootEnv w.ctx.prog A L.rows d) [] false (Fr d)
    (rootFrames (I d) ro.1) (w.ctx.prog.framesOf A L.rows d) false ro.2.2 ro.2.1 hfit
    (Nat.lt_succ_self _) p hp Φ x hx
  change q ∈ (rootNodes (gMemo w A) (I d) (w.ctx.prog.framesOf A L.rows d) ro).zip
    (rootOccsR w.ctx.prog A L.rows true Fr d ro) at hq
  unfold prodEntrySet
  refine mem_listUnion (x := (D, d)) (List.mem_zipIdx_iff_getElem?.mpr hD) ?_
  refine mem_listUnion (x := ro) hro (mem_listUnion (x := q) hq ?_)
  simp only [hpr, ↓reduceIte]
  exact Finset.mem_image.mpr ⟨Φ, hΦ, by rw [he]⟩

/-- A site established by pending-thunk provenance is a marked producer in the bound. -/
theorem elemSite_mem_prodEntrySet (E : Demand.Env w A L) (V : ChWorld w A L)
    {I : Nat → Finset Instance} {Fr : Nat → Nat} {Φ : Frame} {e : Expr}
    (hI : Φ.instance ∈ I Φ.instance.definition) (hF : HoldF (LP w A) Φ) (hz : ZeroCh w Φ)
    (h : ElemSite w A e Φ) : liftP ⟨Φ, e⟩ ∈ prodEntrySet w A L.rows I Fr := by
  have root : ∀ {Ψ : Frame} {x : Expr}, GoodP w A ⟨Ψ, x⟩ → HoldF (LP w A) Ψ → ZeroCh w Ψ →
      Ψ.instance ∈ I Ψ.instance.definition → ¬ x.IsSizeOf →
      liftP ⟨Ψ, x⟩ ∈ BoundProof.rootPlaces w.ctx.prog A L.rows (gMemo w A) I := by
    intro Ψ x hg hΨ hz' hi hne
    refine (lift_cover_g E.shaped V L.rows I hg (legit_of_lp hΨ) hz' (pin_of_lp hΨ) hi).resolve_right ?_
    rintro h
    obtain ⟨d, D, i, t, r, hD, hi, ht, hr, hq⟩ := mem_sizeOfPlaces.mp h
    have := congrArg Place.expr hq
    change x = .sizeOf _ _ at this
    rw [this] at hne
    exact hne trivial
  rcases h with ⟨es, ty, he, hg⟩ | ⟨Ψ, l, t, j, rfl, hg⟩
  · exact mem_prodEntrySet_of_root E (root hg hF hz hI (by simp [Expr.IsSizeOf]))
      (fun F b a S hΦ => .list he hΦ)
  · obtain ⟨i, bs, ow⟩ := Ψ
    have hF' := holdF_tailO hF
    have hz' := zeroCh_tail hz
    obtain ⟨-, l', b', v, ts, hbo, hm, hv, ht⟩ :=
      bindsIn_g V i ow (((t, j), .map l e) :: bs) (legit_of_lp hF) hz (pin_of_lp hF).binds
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbo)
    refine mem_prodEntrySet_of_root E (root hg hF' hz' hI (by simp [Expr.IsSizeOf])) ?_
    intro F b a S hΦ
    apply ProducedIn.map
    refine Finset.mem_biUnion.mpr ⟨liftF (.mk i bs ow), hΦ, ?_⟩
    rw [hm]
    simp only [hv, List.mem_toFinset]
    have hlt := (List.getElem?_eq_some_iff.mp ht).1
    refine List.mem_mapIdx.mpr ⟨_, hlt, ?_⟩
    rw [(List.getElem?_eq_some_iff.mp ht).2]
    exact (Room.liftF_cons i t j (.map l e) bs ow).symm

/-- The entry places of a root among the places interned by the run. -/
noncomputable def Ent (w : World) (A : Annotations) (s : Finset Place) (R : Key) :
    Finset Place := s.filter fun π => InOwn R π.frame.instance ∧ EntKind w A π

/-- The entry set at a root meets the planner's regional entry bound. -/
theorem ent_card_le (E : Demand.Env w A L) (V : ChWorld w A L) (hpin : OutcomeChain.PinW w A)
    (hz : ∀ k, w.ctx.req k ≠ none → Segment.position 0 ∉ k)
    {s : Finset Place} (hs : ∀ π ∈ s, GoodP w A π ∧ HoldF (CW w A) π.frame)
    {R : Key} (hR : ∃ q l, R = q ++ [.label l, .position 0]) {dd : Nat}
    (hdd : w.ctx.evidence.site (zeroToOne R) = some dd) :
    (Ent w A s R).card ≤ entR w.ctx.prog A L.rows dd := by
  let I : Nat → Finset Instance := fun d => (instS w A s d).filter (InOwn R)
  let Fr := ownFrames w.ctx.prog A L.rows dd
  have hI : ∀ d, (I d).card ≤ Fr d :=
    ownInsts_card E hpin hz (fun π hπ => (hs π hπ).2) hR hdd L.rows
  have hi : ∀ d i, i ∈ I d → i.definition = d :=
    fun d i hi => instS_defn s d i (Finset.mem_filter.mp hi).1
  have hit : ∀ d i, i ∈ I d → InstTyW w.ctx.prog A i := by
    intro d i hi
    exact instS_instTyW (fun π hπ => (hs π hπ).1) d i (Finset.mem_filter.mp hi).1
  have hsrc : ∀ π ∈ Ent w A s R, LiftSrc w π.frame := by
    intro π hπ
    obtain ⟨hg, hF⟩ := hs π (Finset.mem_filter.mp hπ).1
    have hl := legit_of_lp (lp_of_cw hF)
    exact ⟨hl, zeroCh_of_legit V.fix hg.inv.2 hl⟩
  have hinj : Set.InjOn liftP (Ent w A s R) := liftP_injOn hsrc
  have hsub : (Ent w A s R).image liftP ⊆ instanceEntrySet w A I ∪ prodEntrySet w A L.rows I Fr := by
    intro σ hσ
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hσ
    obtain ⟨hsπ, ho, hk⟩ := Finset.mem_filter.mp hπ
    have hIπ : π.frame.instance ∈ I π.frame.instance.definition :=
      Finset.mem_filter.mpr ⟨instS_self hsπ, ho⟩
    obtain ⟨hg, hF⟩ := hs π hsπ
    rcases mem_instanceEntrySet E hIπ hg hk with hm | ⟨e, Φ, rfl, he⟩
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (elemSite_mem_prodEntrySet E V hIπ (lp_of_cw hF) (hsrc _ hπ).2 he)
  rw [← Finset.card_image_of_injOn hinj]
  have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (instanceEntrySet_card I Fr hi hI) (prodEntrySet_card E V I Fr hi hit hI)))
  dsimp only [Fr] at hle
  unfold entR Cm
  omega

end Lemma.Link.RoomCount
