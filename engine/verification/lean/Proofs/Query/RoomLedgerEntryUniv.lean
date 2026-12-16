module
public import Proofs.Query.RoomCountRenRoute
public import Proofs.Query.RoomCountUnivT
public import Proofs.Query.RoomCountRenOwnM
public import Proofs.Query.RoomLedgerWalkQuery
public import Proofs.Query.RoomLedgerGivenOg
public import Proofs.Query.RoomLedgerEntrySources
public import Proofs.Query.RoomLedgerEntryCanon

/-! The two query entry universes, with the charge of each table fixed by its walks. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Aeneas.Std Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Link.RoomLedger
  Lemma.Link.QueryWorld Lemma.Link.QueryClose Lemma.Link.RoomCount Lemma.Link.QueryMust

/-- The computed sites of an entry and the charge of a single run. -/
structure EntrySets where
  runs : Finset Place
  dr : Place → Nat

/-- Request objects only depend on the good, sited computation sites.
This filter does not inspect a representative table or any physical slot. -/
noncomputable def EntrySets.sites (s : EntrySets) (w : World) (A : Annotations) : Finset Place :=
  s.runs.filter fun p => GoodP w A p ∧
    Ren.MS w.ctx.evidence p.frame.instance.definition p.frame.instance.path

theorem EntrySets.siteFacts (s : EntrySets) (w : World) (A : Annotations) :
    ∀ p ∈ s.sites w A, GoodP w A p ∧
      Ren.MS w.ctx.evidence p.frame.instance.definition p.frame.instance.path :=
  fun _ mem => (Finset.mem_filter.mp mem).2

/-- The shared raw ID cover intersected with the regional catalogue. An object needs
both an eligible raw endpoint and a label that a positive base can generate. -/
noncomputable def entryRouteObjs (places : Finset Place) (P : Program) (A : Annotations)
    (N : Nat) (kind : RunKind := .query) : Finset SObj :=
  match kind with
  | .must => ∅
  | .query =>
    rawReadObjs places (rhoMax P A N) (Kd P (rhoMax P A N)) ∩ regionalRouteObjs P A N

theorem entryRouteObjs_card_at (places : Finset Place) (P : Program) [ReadPolicy P]
    (A : Annotations) (N : Nat) :
    (entryRouteObjs places P A N).card ≤ Hren P A N * Kq P A N :=
  (Finset.card_le_card Finset.inter_subset_right).trans (regionalRouteObjs_card_at ..)

theorem entryRouteObjs_card (places : Finset Place) (P : Program) (A : Annotations) (N : Nat) :
    (entryRouteObjs places P A N).card ≤ routeRoom P A N :=
  entryRouteObjs_card_at places P A N

/-- The actual read at each used key, the request objects and the table-dependent charges. -/
noncomputable def EntrySets.universe (s : EntrySets) (places : Finset Place) {w : World} {A : Annotations} {L : Limits}
    (E : Env w A L) {r : Key → Option ReqVal} (hr : ReqRowsIn r L.rows) (ks : List Key)
    (units : UnitBudget w A L.rows)
    (kind : RunKind := .query) : Univ :=
  univT w A (Sreq w.ctx (QuerySearch.worldMemo w) (exists_atOf w.ctx.prog (s.sites w A)).choose ks).toFinset
    units.choose (s.sites w A) s.dr (retryMult w) ∅ places (walkXr w A r L.rows) (walkXr_mono E hr L.rows)
    (walkCI w) (fun _ _ hp _ hm => by
      obtain ⟨hw, hf⟩ := (mem_walkCI E).mp hm
      exact (mem_walkCI E).mpr ⟨hw, rootsFirst_prefix hp hf⟩)
    rootPb (Sw w.ctx.prog A L.rows) (entryRouteObjs places w.ctx.prog A L.rows kind)

theorem EntrySets.univRun (s : EntrySets) (places : Finset Place) {w : World} {A : Annotations} {L : Limits}
    (E : Env w A L) {r : Key → Option ReqVal} (hr : ReqRowsIn r L.rows) (ks : List Key)
    (units : UnitBudget w A L.rows)
    (kind : RunKind := .query) :
    UnivRun (s.universe places E hr ks units kind) w A (QuerySearch.worldMemo w) (exists_atOf w.ctx.prog (s.sites w A)).choose ks
      (walkXr w A r L.rows) (walkCI w) rootPb :=
  univT_run _ _ _ units (entryRouteObjs places w.ctx.prog A L.rows kind)

theorem EntrySets.reached_le (s : EntrySets) (places : Finset Place) {w : World} {A : Annotations} {L : Limits}
    (E : Env w A L) {r : Key → Option ReqVal} (hr : ReqRowsIn r L.rows) (ks : List Key)
    (units : UnitBudget w A L.rows)
    (kind : RunKind := .query)
    {T : List Key} (hg : GoodMet w T) :
    ((s.universe places E hr ks units kind).reached T).card ≤ (s.universe places E hr ks units kind).rmax := by
  obtain ⟨hx, hs, -⟩ := walkChoice_rootsQ E hr T
  exact (s.univRun places E hr ks units kind).reached_card E hr hg hx hs

/-- The request key list with its planner count, including programs with no given member. -/
theorem entry_request_keys {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    {cells : Nat} (hr : c.RequestCostWithin cells) :
    ∃ ks : List Key, (∀ k, c.req k ≠ none → k ∈ ks) ∧ ∀ M atOf,
      (Sreq c M atOf ks).length ≤ Hsup c.prog cells := by
  by_cases used : ∃ k, c.req k ≠ none
  · obtain ⟨k, hk⟩ := used
    obtain ⟨p, l, d, D, m, -, -, hd, hm, hg, -⟩ := hS.intake.1 k hk
    have pos : 0 < (D.members.filter fun m => decide m.expr.IsGiven).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hm, decide_eq_true hg⟩)
    have le : (D.members.filter fun m => decide m.expr.IsGiven).length ≤ Mg c.prog :=
      List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? hd))
    exact sreq_le_Hsup c hr (pos.trans_le le)
  · exact ⟨[], fun k hk => (used ⟨k, hk⟩).elim, by simp [Sreq]⟩

/-- Exact place membership for the finite set of IDs of one counting world. -/
def EntryPlaces (kind : RunKind) (w : World) (A : Annotations) (N : Nat) (π : Place) (U : Univ) :
    Prop :=
  ∃ (ch : Key → Key) (rec : Place → ARec → Prop)
    (h : PlaceCounts kind w ch π rec w.ctx.prog A N),
    ClassChoice w ch ∧ (∀ σ a, rec σ a → ARec.Rep w σ a) ∧
    U.places = placesE (places_fit kind w ch π rec h)

/-- The first call of either machine interns the entry itself in every
admissible counting table. It needs no prior representative decision. -/
theorem EntryPlaces.entry {kind : RunKind} {w : World} {A : Annotations} {N : Nat} {π : Place}
    {U : Univ} (places : EntryPlaces kind w A N π U) : π ∈ U.places := by
  obtain ⟨ch, rec, counts, _, _, eq⟩ := places
  rw [eq, mem_placesE]
  exact ids_of_ens ens_entry

theorem EntryPlaces.card {kind : RunKind} {w : World} {A : Annotations} {N : Nat} {π : Place}
    {U : Univ} (hP : EntryPlaces kind w A N π U) : U.places.card ≤ Pid w.ctx.prog A N := by
  obtain ⟨ch, rec, h, -, -, hp⟩ := hP
  rw [hp]
  exact placesE_card _

/-- The precise finite set of IDs for these representatives and record relation. -/
noncomputable abbrev countedIds {kind : RunKind} {w : World} {ch : Key → Key} {π : Place}
    {rec : Place → ARec → Prop} {P : Program} {A : Annotations} {N : Nat}
    (counts : PlaceCounts kind w ch π rec P A N) : Finset Place :=
  placesE (places_fit kind w ch π rec counts)

/-- At any one table the exact count supplies an instance of EntryPlaces. -/
theorem EntrySets.countedPlaces (s : EntrySets) {kind : RunKind} {w : World} {A : Annotations}
    {L : Limits} {ch : Key → Key} {π : Place} {rec : Place → ARec → Prop}
    (counts : PlaceCounts kind w ch π rec w.ctx.prog A L.rows)
    (choice : ClassChoice w ch) (rep : ∀ σ a, rec σ a → ARec.Rep w σ a)
    (E : Env w A L) {r : Key → Option ReqVal} (hr : ReqRowsIn r L.rows) (ks : List Key)
    (units : UnitBudget w A L.rows) :
    EntryPlaces kind w A L.rows π
      (s.universe (countedIds counts) E hr ks units kind) :=
  ⟨ch, rec, counts, choice, rep, rfl⟩

theorem EntrySets.reservedRuns_le (s : EntrySets) {kind : RunKind} {w : World} (A : Annotations)
    {π : Place} {G : List Key → Prop} {rec : Place → ARec → Prop} {t : List Key} {bound : Nat}
    (hcharges : (∑ p ∈ s.runs.filter (RunReserved kind w π G rec t),
      retryMult w p * s.dr p) + (normObjs (s.runs.filter (RunReserved kind w π G rec t))).card ≤ bound) :
  (∑ p ∈ (s.sites w A).filter (RunReserved kind w π G rec t),
    retryMult w p * s.dr p) +
  (normObjs ((s.sites w A).filter (RunReserved kind w π G rec t))).card ≤ bound := by
  have sub : (s.sites w A).filter (RunReserved kind w π G rec t) ⊆
      s.runs.filter (RunReserved kind w π G rec t) :=
    Finset.filter_subset_filter _ (Finset.filter_subset _ s.runs)
  exact (Nat.add_le_add (Finset.sum_le_sum_of_subset sub)
    (Finset.card_le_card (normObjs_mono sub))).trans hcharges

theorem EntrySets.ledgerOk (s : EntrySets) (places : Finset Place) {w : World} {A : Annotations} {L : Limits}
    (E : Env w A L) {r : Key → Option ReqVal} (hr : ReqRowsIn r L.rows) (ks : List Key)
    (units : UnitBudget w A L.rows)
    {heap : eval.heap.Heap} (hbase : heap.cells.val.length ≤ H0 w.ctx.prog A L.rows)
    (hq : w.ctx.prog.queryRoom A L.rows ≤ roomCap) (h64 : Usize.max = 2 ^ 64 - 1)
    {kind : RunKind} {π : Place}
    {Ask : List Key → Place → Prop} {rec : Place → ARec → Prop}
    (hcharges : ∀ t, (∑ p ∈ s.runs.filter (RunReserved kind w π (Demand.Run w Ask) rec t),
      retryMult w p * s.dr p) +
      (normObjs (s.runs.filter (RunReserved kind w π (Demand.Run w Ask) rec t))).card ≤ Hq0 w.ctx.prog A L.rows)
    (met : ∀ t, Demand.Run w Ask t → GoodMet w t)
    (bound : SwapRegionBound w A r L.rows Ask)
    (counts : ∀ t, Demand.Run w Ask t → PlaceCounts kind w (firstMet w t) π rec w.ctx.prog A L.rows)
    (hobj : (Sreq w.ctx (QuerySearch.worldMemo w) (exists_atOf w.ctx.prog (s.sites w A)).choose ks).length ≤
      Hsup w.ctx.prog) :
    LedgOk (lΛ w A L.rows (reserveSlots (reserveMemo (s.universe places E hr ks units kind) E hr met bound) counts) heap s.dr) := by
  have hU := s.univRun places E hr ks units kind
  have runCost := fun t => s.reservedRuns_le A (hcharges t)
  refine ⟨h64, reserveSlots_bound _ counts, ⟨hbase, runCost, fun _ _ => le_rfl, hU.obj_card (L := L) units hobj,
    reserveMemo_card (s.universe places E hr ks units kind) E hr met bound, le_rfl⟩, ?_, hU.reqSub,hq⟩
  change 18 * S w.ctx.prog A L.rows + 2 ^ 34 ≤ Usize.max
  have hs := four_S_le_roomCap hq
  unfold roomCap at hs
  rw [h64]
  omega

end Lemma.Link.QueryTop
