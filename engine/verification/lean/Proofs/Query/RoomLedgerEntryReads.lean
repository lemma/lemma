module
public import Proofs.Query.RoomLedgerEntryUniv

/-! The shared place charge for reads of finished records in the two widening close passes. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Link.RoomCount Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.FramesSitedProof Lemma.Link.RoomLedger
  Lemma.Link.QueryWorld Lemma.Link.QueryMust Lemma.Link.QueryClose

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
  {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}

/-- Finished reads refer to actual slots, including reads of inverse records. -/
theorem finished_read_slot {W heap ps source read ar}
    (hfin : FinRec nodes W heap ps source ar) (hm : read ∈ ar.reads) : read ∈ ps := by
  obtain ⟨i, r, hi, hf, hr, hrep⟩ := hfin
  obtain ⟨ids, hids, hlook⟩ := hrep.2.2.2.1
  obtain ⟨id, hid, hget⟩ := f2_right hlook hm
  exact List.mem_of_getElem? hget

/-- An own read of a finished Rust record carries its run table and its raw place id. -/
theorem finished_raw_call (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {W heap ps T pre source read ar}
    (hM : MWorldL nodes Λ ctx (c.widening A L) true (QRun c A L e) W heap ps T)
    (ha : QAsk c A L e T pre) (hd : Done (c.widening A L) T pre source)
    (hfin : FinRec nodes W heap ps source ar) (hm : read ∈ ar.reads) :
    read ∈ Λ.U.slots T ∧ RawReadCall c A L e source read := by
  have own := (finRec_exact hM.rep hfin).readsOwn read hm
  have frame := (canon_facts (env_widening hS) (run_query hS hT he hM.run).1
    (QueryDepthW.Rank.answer_good_widening hS _ hT e he) (entry_region_widening hS hT he)
    (entry_noZ hS hT he) ha hd).2.1
  exact ⟨hM.places (finished_read_slot hfin hm), T, hM.run,
    read_asked ha hd (Record.mayReadOwn_mayRead own), frame, own⟩

/-- Each pair in the union comes from the record returned at its own visit table. -/
def FinishedCalls (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx)
    (c : Ctx) (A : Annotations) (L : Limits) (e : Entry) (calls : Finset (Place × Place)) : Prop :=
  ∃ final : List Key, ∀ x ∈ calls, ∃ W heap ps T pre ar, T <+: final ∧
      MWorldL nodes Λ ctx (c.widening A L) true (QRun c A L e) W heap ps T ∧
      QAsk c A L e T pre ∧ Done (c.widening A L) T pre x.1 ∧
      FinRec nodes W heap ps x.1 ar ∧ x.2 ∈ ar.reads

/-- Each pass pays for its reads at the lookup table. A common extension bounds their union. -/
theorem finished_passes_plan (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hP : SlotBound c.prog A L.rows Λ.U)
    (charged : Finset SObj) (reach pending : Finset (Place × Place))
    (hvis : FinishedCalls nodes Λ ctx c A L e (reach ∪ pending))
    (hc : charged.card ≤ Room.Hpath c.prog A L.rows + Room.Hglob c.prog A L.rows) :
    let r := Room.rhoMax c.prog A L.rows
    (charged ∪ rawRouteObjs reach ∪ rawRouteObjs pending).card ≤
      Room.Hpath c.prog A L.rows + Room.Hglob c.prog A L.rows +
        Room.Pid c.prog A L.rows * ((r - 1) * (Room.Kd c.prog r - 2)) := by
  obtain ⟨final,calls⟩ := hvis
  apply qRun_passes_plan hS hT he charged reach pending _ (hP final) hc
  intro x hx
  obtain ⟨W, heap, ps, T, pre, ar, grown, hM, ha, hd, hfin, hm⟩ := calls x hx
  exact (finished_raw_call hS hT he hM ha hd hfin hm).imp_left (fun slot => Λ.U.slotsMono T final grown slot)

/-- The canonical source determines a counted starting definition. The raw read can
then cross any number of zero rows, including rows with different representatives. -/
theorem entry_regional_prefix (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {T Tf : List Key} {pre source read : Place} (hR : QRun c A L e T)
    (ha : QAsk c A L e T pre) (hd : Done (c.widening A L) T pre source)
    (frame : HoldF (Region (c.widening A L)) source.frame) {b n : Nat} {k : Key}
    (hs : Innermost (Place.path source) b) (own : MayReadOwn (c.widening A L) source read)
    (pref : T <+: Tf) (hRf : QRun c A L e Tf) (hb : 0 < b) (hn : RootAt (Place.path read) n)
    (preK : k <+: ((Place.path read).drop b).take (n - b)) (ne : k ≠ []) :
    SObj.key k ∈ regionalRouteObjs c.prog A L.rows := by
  let w := c.widening A L
  let E := env_widening hS
  have asked := read_asked ha hd (Record.mayReadOwn_mayRead own)
  have good := (run_query hS hT he hR).1
  have hg := (asked_query hS hT he).1 T good
  obtain ⟨gr, fr⟩ := hg read asked
  have kc := asked_kc E (r := c.req) hS.intake.2.1 (fun _ _ h => h) good
    (firstMet_choice E (goodMet_roots good)) (fun x hx => (qRun_paths hS hT he hR x hx).1)
    (fun p hp => (hg p hp).1) (entry_kc_widening hS hT he) asked
  have ok : KeyOK w A c.req id (Place.path read) :=
    ⟨fun i hi => ⟨(region_inst fr.instance').2.1 i hi, rfl,
      (rows_le_prefix (List.take_prefix i _)).trans (goodP_rows gr)⟩,
      (kc_inst kc).2.2.req, (kc_inst kc).2.2.opn⟩
  let B := (Place.path source).take b
  let R := (Place.path read).take n
  have bl : B.length = b := List.length_take_of_le (innermost_le_length hs)
  have basePrefix : B <+: Place.path read :=
    read_below E frame (by rwa [bl]) (List.take_prefix b _) own
  have bn : b < n := by
    by_contra! h
    simp [Nat.sub_eq_zero_of_le h] at preK
    exact ne preK
  have srcRoot : RootAt (Place.path source) b := by
    rcases hs with ⟨zero, -⟩ | ⟨root, -⟩
    · omega
    · exact root
  have full : RootAt (Place.path read) b := rootAt_of_take_prefix srcRoot basePrefix
  have sameBase : R.take b = B := by
    have eq := List.prefix_iff_eq_take.mp basePrefix
    rw [bl] at eq
    simpa [R, List.take_take, Nat.min_eq_left bn.le] using eq.symm
  obtain ⟨g, endRoot⟩ := (region_inst fr.instance').2.1 n hn
  obtain ⟨dd, startRoot⟩ := (region_inst frame.instance').2.1 b srcRoot
  have baseSite := isRoot_site E startRoot
  have baseMet := walkXr_mono E hS.intake.2.2 L.rows T Tf pref
    (qRun_done_root_walkXr hS hT he hR ha hd b hs hb)
  have way := (walkXr_way E hS.intake.2.2 L.rows Tf).1
  have ch := firstMet_choice E (goodMet_roots (run_query hS hT he hRf).1)
  have count := rootsDd_card_le E ch hS.intake.2.2 way dd
  have pos : 0 < ((walkXr w A c.req L.rows Tf).filter fun R =>
      w.ctx.evidence.site (zeroToOne R) = some dd).card := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨baseMet, baseSite⟩⟩
  have rows : Key.rows R ≤ L.rows :=
    (rows_le_prefix (List.take_prefix n _)).trans (goodP_rows gr)
  obtain ⟨d, eq, lt, -⟩ := sited_root_len E (sited_iff.mpr ⟨dd, baseSite⟩) startRoot.shape
    ((rows_le_prefix basePrefix).trans (goodP_rows gr))
  rw [baseSite] at eq
  cases eq
  exact regionalRouteObjs_mem E (req_noZero hS) (ok.prefix (List.take_prefix n _))
    (isRoot_site E endRoot) endRoot.shape rows (rootAt_take_of_le full bn.le)
    (sameBase ▸ baseSite) (pos.trans_le count) lt (by simpa [R, List.drop_take] using preK) ne

/-- At the table returned by ensure, both the common place cover and the regional
catalogue contain each nonempty prefix of the original label. -/
theorem entry_readsCover (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (s : EntrySets) {places : Finset Place} (ks : List Key)
    (units : UnitBudget (c.widening A L) A L.rows) {T : List Key} {pre source : Place}
    (hR : QRun c A L e T) (ha : QAsk c A L e T pre) (hd : Done (c.widening A L) T pre source) :
    ReadsCover (s.universe places (env_widening hS) hS.intake.2.2 ks units) (c.widening A L) (QRun c A L e) T source
      (fun read => MayReadOwn (c.widening A L) source read ∧ read ∈ places) := by
  intro b hs read ⟨own, inside⟩ Tf dest hpre hRf hdone hb n hn hlast k hk hne
  have asked := read_asked ha hd (Record.mayReadOwn_mayRead own)
  have frame := (canon_facts (env_widening hS) (run_query hS hT he hR).1
    (QueryDepthW.Rank.answer_good_widening hS _ hT e he) (entry_region_widening hS hT he)
    (entry_noZ hS hT he) ha hd).2.1
  apply Or.inr
  rw [(s.univRun places (env_widening hS) hS.intake.2.2 ks units).robj Tf]
  exact Finset.mem_union_right _ (Finset.mem_inter.mpr
    ⟨qRun_raw_prefix hS hT he hR asked frame hs own inside hb
      (.inr ⟨hn, hlast⟩) hk hne, entry_regional_prefix hS hT he hR ha hd frame hs own
        hpre hRf hb hn hk hne⟩)

/-- Exact incremental charge of both passes over the already counted objects. Distinct lookup
tables share one endpoint bound and one regional budget. -/
theorem finished_passes_room (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hP : SlotBound c.prog A L.rows Λ.U)
    (charged : Finset SObj) (reach pending : Finset (Place × Place))
    (hvis : FinishedCalls nodes Λ ctx c A L e (reach ∪ pending))
    (hc : charged.card ≤ Room.Hpath c.prog A L.rows + Room.Hglob c.prog A L.rows) :
    let both := rawRouteObjs (reach ∪ pending)
    let r := Room.rhoMax c.prog A L.rows
    (charged ∪ rawRouteObjs reach ∪ rawRouteObjs pending).card =
      charged.card + (both \ charged).card ∧
    (charged ∪ rawRouteObjs reach ∪ rawRouteObjs pending).card ≤
      min (objectRoom c.prog A L.rows) (Room.Hpath c.prog A L.rows + Room.Hglob c.prog A L.rows +
        Room.Pid c.prog A L.rows * ((r - 1) * (Room.Kd c.prog r - 2))) := by
  refine ⟨rawRoute_card_extra .., le_min ?_ (finished_passes_plan hS hT he hP charged reach pending hvis hc)⟩
  have sub : rawRouteObjs (reach ∪ pending) ⊆ regionalRouteObjs c.prog A L.rows := by
    intro o ho
    obtain ⟨⟨source, read⟩, pair, obj⟩ := Finset.mem_biUnion.mp ho
    obtain ⟨_,calls⟩ := hvis
    obtain ⟨W, heap, ps, T, pre, ar, _, world, ha, hd, fin, hm⟩ := calls _ pair
    have own := (finRec_exact world.rep fin).readsOwn read hm
    have frame := (canon_facts (env_widening hS) (run_query hS hT he world.run).1
      (QueryDepthW.Rank.answer_good_widening hS _ hT e he) (entry_region_widening hS hT he)
      (entry_noZ hS hT he) ha hd).2.1
    simp only [relObjs, List.drop_zero, List.mem_toFinset, List.mem_map] at obj
    obtain ⟨k, hk, rfl⟩ := obj
    have preK := (List.mem_inits _ _).mp (List.mem_of_mem_tail hk)
    have ne : k ≠ [] := by
      intro eq
      subst k
      cases eq : rawRouteLabel source read <;> simp [eq] at hk
    let b := innerOf (Place.path source)
    by_cases hz : b = 0
    · simp [rawRouteLabel, hz, b] at hk
    · have hb := Nat.pos_of_ne_zero hz
      rw [rawRouteLabel_slice (innermost_innerOf _) (innermost_innerOf _) hb] at preK
      rcases innermost_innerOf (Place.path read) with ⟨h0, -⟩ | ⟨hn, -⟩
      · simp [h0] at preK
        exact (ne preK).elim
      · exact entry_regional_prefix hS hT he world.run ha hd frame (innermost_innerOf _) own
          (List.prefix_refl _) world.run hb hn preK ne
  rw [rawRoute_card_extra]
  exact Nat.add_le_add hc ((Finset.card_le_card (Finset.sdiff_subset.trans sub)).trans
    (regionalRouteObjs_card ..))

end Lemma.Link.QueryTop
