module
public import Proofs.Query.RoomLedgerWalkRaw
public import Proofs.Room.GivenRelObjs
public import Proofs.Query.RoomCountRenRoot
public import Proofs.Query.RustCloseMet
public import Proofs.Query.RustCloseVisitLoop
public import Proofs.Query.RustWorldEnsure8

/-! The finite raw-prefix charge for an own read of a widening query. -/

@[expose] public section

namespace Lemma.Link.QueryWorld

open Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Link.RoomCount Lemma.Link.QueryCanon

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Lemma.Ir.Entry} {e : Lemma.Ir.Entry} {T : List Key}

/-- The paths and row counts at the actual table of a widening query. -/
theorem qRun_paths (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hR : QRun c A L e T) :
    ∀ R ∈ T, PathOK (c.widening A L) A c.req R ∧ Key.rows R ≤ (c.widening A L).rowLimit :=
  run_paths_query hS hT he hR

/-- The raw endpoint of an asked place is sited and within both planner bounds even when
some intermediate raw roots have different representatives. -/
theorem qRun_raw_root_bounds (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hR : QRun c A L e T) {read : Place} (ha : QAsk c A L e T read)
    {n : Nat} (hr : RootAt (Place.path read) n) :
    let R := (Place.path read).take n
    Key.rows R ≤ Room.rhoMax c.prog A L.rows ∧
      R.length ≤ Room.Kd c.prog (Room.rhoMax c.prog A L.rows) := by
  have E := env_widening hS
  obtain ⟨hg, hf⟩ := (asked_query hS hT he).1 T (run_query hS hT he hR).1 read ha
  obtain ⟨dd, hd⟩ := (region_inst hf.instance').2.1 n hr
  have hrows := (rows_le_prefix (List.take_prefix n (Place.path read))).trans (goodP_rows hg)
  obtain ⟨d, -, hdef, hcount, hlen, -⟩ :=
    sited_root_len E (sited_iff.mpr ⟨dd, isRoot_site E hd⟩) hd.shape hrows
  have hmax := rho_le_rhoMax (dd := d) hdef (A := A) (N := L.rows)
  exact ⟨hcount.trans hmax, hlen.trans (kd_mono _ hmax)⟩

end Lemma.Link.QueryWorld

namespace Lemma.Link.QueryClose

open Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.FramesSitedProof
  Lemma.Link.QueryWorld Lemma.Link.RoomCount Lemma.Link.RoomLedger

/-- The input facts of a raw own-read call. Each occurrence may use a different run table. -/
def RawReadCall (c : Ctx) (A : Annotations) (L : Limits) (e : Entry) (source read : Place) : Prop :=
  ∃ T, QRun c A L e T ∧ QAsk c A L e T read ∧
    HoldF (Region (c.widening A L)) source.frame ∧ MayReadOwn (c.widening A L) source read

/-- All labels from the calls are covered by the same place universe as the table grows. -/
theorem qRun_rawRouteObjs {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {calls : Finset (Place × Place)} {places : Finset Place}
    (h : ∀ x ∈ calls, x.2 ∈ places ∧ RawReadCall c A L e x.1 x.2) :
    rawRouteObjs calls ⊆ rawReadObjs places (Room.rhoMax c.prog A L.rows)
      (Room.Kd c.prog (Room.rhoMax c.prog A L.rows)) := by
  apply rawRoute_sub_rawRead
  rintro ⟨source, read⟩ hc
  dsimp only
  intro hb hdeep
  obtain ⟨hid, T, hR, ha, hf, ho⟩ := h _ hc
  have hs := innermost_innerOf (Place.path source)
  have hr := innermost_innerOf (Place.path read)
  let b := innerOf (Place.path source)
  have hlen := List.length_take_of_le (innermost_le_length hs)
  have hbase := read_below (B := (Place.path source).take b) (env_widening hS) hf
    (by simpa only [hlen, b] using hs) (List.take_prefix b _) ho
  refine ⟨hid, ?_, qRun_raw_root_bounds hS hT he hR ha ?_⟩
  · rcases hs with ⟨hz, -⟩ | ⟨hroot, -⟩
    · exact False.elim (Nat.ne_of_gt hb hz)
    · obtain ⟨tail, ht⟩ := hbase
      rw [← ht]
      exact (rootAt_append (List.length_take_of_le hroot.le_length).ge).mpr
        (rootAt_take_of_le hroot le_rfl)
  · rcases hr with ⟨hz, -⟩ | ⟨hroot, -⟩
    · exact False.elim (Nat.ne_of_gt (Nat.zero_lt_of_lt hdeep) hz)
    · exact hroot

open Classical in
/-- Both passes and the previously charged objects fit the joint bound, with one raw-place term. -/
theorem qRun_passes_plan {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (charged : Finset SObj) (reach pending : Finset (Place × Place)) {places : Finset Place}
    (h : ∀ x ∈ reach ∪ pending, x.2 ∈ places ∧ RawReadCall c A L e x.1 x.2)
    (hplaces : places.card ≤ Room.Pid c.prog A L.rows)
    (hcharged : charged.card ≤ Room.Hpath c.prog A L.rows + Room.Hglob c.prog A L.rows) :
    let r := Room.rhoMax c.prog A L.rows
    (charged ∪ rawRouteObjs reach ∪ rawRouteObjs pending).card ≤
      Room.Hpath c.prog A L.rows + Room.Hglob c.prog A L.rows +
        Room.Pid c.prog A L.rows * ((r - 1) * (Room.Kd c.prog r - 2)) := by
  classical
  rw [Finset.union_assoc, ← rawRouteObjs_union]
  refine (Finset.card_le_card ?_).trans (rawReadObjs_plan hplaces charged hcharged)
  exact Finset.union_subset_union Finset.Subset.rfl (qRun_rawRouteObjs hS hT he h)

/-- At the actual source and raw read, every nonempty prefix of the original edge label
belongs to the finite place charge. The representatives of intermediate roots are unrestricted. -/
theorem qRun_raw_prefix {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {e : Entry} {T : List Key} {source read : Place} {b n : Nat} {k : Key}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hR : QRun c A L e T) (ha : QAsk c A L e T read)
    (hf : HoldF (Region (c.widening A L)) source.frame)
    (hs : Innermost (Place.path source) b) (ho : MayReadOwn (c.widening A L) source read)
    {places : Finset Place} (hid : read ∈ places) (hb : 0 < b)
    (hr : Innermost (Place.path read) n)
    (hk : k <+: ((Place.path read).drop b).take (n - b)) (hne : k ≠ []) :
    SObj.key k ∈ rawReadObjs places (Room.rhoMax c.prog A L.rows)
      (Room.Kd c.prog (Room.rhoMax c.prog A L.rows)) := by
  let calls : Finset (Place × Place) := {(source, read)}
  have hm : (source, read) ∈ calls := Finset.mem_singleton_self _
  refine qRun_rawRouteObjs hS hT he (calls := calls) ?_ (rawRoute_prefix_mem hm hs hr hb hk hne)
  intro x hx
  obtain rfl : x = (source, read) := Finset.mem_singleton.mp hx
  exact ⟨hid, T, hR, ha, hf, ho⟩

/-- The accounting label retains the source node, target node and canonical target entry
of the actual positive-base edge. -/
theorem routeEdge_rawLabel {a : AClosed} {node : Nat} {source read dest : Place}
    {edge : Nat × Key × Nat} (hs : Innermost (Place.path source) (a.base node).length)
    (hb : 0 < (a.base node).length) (h : RouteEdge a node read dest edge) :
    ∃ t, edge = (node, rawRouteLabel source read, t) ∧ t < a.nodes ∧ a.entry t = some dest := by
  obtain ⟨len, t, -, hr, hed, ht, he⟩ := h
  exact ⟨t, by rwa [rawRouteLabel_slice hs hr hb], ht, he⟩

end Lemma.Link.QueryClose
