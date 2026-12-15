module
public import Proofs.Query.RoomCountRenGlob
public import Proofs.Query.QueryClose
public import Proofs.Query.RoomCountCloseRoom
public import Proofs.Query.RoomCountCloseMeets
public import Proofs.Query.RoomLedgerEntryUniv
public import Proofs.Query.RoomCountEntClose

/-! Route B, layers 6 and 9 (rd-run-25): **the rooms of `close` from the counts of its states**
(`closeRoomL_of`). `CloseRoomL` asks `VRoomL` at every visit of the loop of `close`; it follows from
the planner's acceptance (`queryRoom ≤ roomCap`) on a 64-bit platform and the counts of a state of
the loop in the planner's terms (`CloseCounts`, LC's forms, lc-run-21 items 2 to 6), by LC's
`nodes_le_room`, `close_sums_lt` and `groom_sums_lt`:

- every closure entry belongs to a visited node and has a visit origin at the current table
  (`CloseInvL.ein` and `CloseInvL.sources`). These canonical places occupy at most `Dc` slots
  (`CloseCounts.canon`);
- the roots of the other nodes but node `0` lie in a set of at most `Sw` keys
  (`CloseCounts.classes`);
- the givens and the work list are at most `meets` (rd-run-27: LC's `givens_le_meets`,
  `work_le_meets` on the loop invariants `CloseInvL.wnd`, `gone`, `gwork`, the roots of the nodes
  `NodeBases` from `MachRep`, the places met in the `Dc` set of `canon`, and the entries of the nodes
  of each root in a set of at most `entMax` places, `CloseCounts.ents`); the edges at most `edgesC`;
- the reads of a record are at most `rrmax` (`hR`);
- the `Globals` of `Machine::globals` have at most `Sw` edges and `Dc` places (`VRoomL`'s clause,
  given by `GlobLedger`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.QueryTop

open Lemma.Link Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Closure Lemma.Link.QueryWorld
  Lemma.Link.QueryClose Lemma.Link.QueryMust Lemma.Link.RoomLedger

/-- **The counts of a state of the loop of `close`** in the planner's terms (named premises in LC's
forms): every finite set of canonical places with a visit origin at the current table has at most `Dc`
places; the roots of the nodes without an entry, but node `0`, lie in a set of at most `Sw` keys;
the entries of the nodes of each root lie in a set of at most `entMax` places (LC's `hen`, lc-run-23
item 5); the edges at most `edgesC`. The givens and the work list are at most `meets` by LC's
`givens_le_meets` and `work_le_meets` (`closeCounts_givens`, `closeCounts_work`). -/
structure CloseCounts (P : Program) (A : Annotations) (N : Nat) (w : World) (π₀ : Place)
    (T : List Key) (M : eval.query.machine.Machine) (a : AClosed) : Prop where
  canon : ∀ s : Finset Place, (∀ σ ∈ s, ∃ ρ, VisitOrigin w π₀ T ρ σ) → s.card ≤ Dc P A N
  ents : ∃ Ent : Key → Finset Place, (∀ R, (Ent R).card ≤ entMax P A N) ∧
    ∀ n c, n < a.nodes → a.entry n = some c → c ∈ Ent (a.base n)
  edges : M.out.edges.val.length ≤ edgesC P A N

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}

/-- **The work list of `close` has no duplicates** (LC's `WorkNodup`): `CloseInvL.wnd`. -/
theorem _root_.Lemma.Link.QueryClose.CloseInvL.workNodup {π₀ : Place} {kind : ClosureKind} {vals : List eval.request.ReqVal}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {M : eval.query.machine.Machine} {a : AClosed} {wid : Bool}
    (hI : CloseInvL nodes Λ ctx w wid π₀ vals kind W heap ps T M a) : RoomCount.WorkNodup M :=
  hI.wnd

/-- **One `given` per visited pair** (LC's `GivensOne`): `CloseInvL.gone`, and the pair of a
`given` is a place met in its node (`CloseInvL.givens`, `givenAt_mem`). -/
theorem _root_.Lemma.Link.QueryClose.CloseInvL.givensOne {π₀ : Place} {kind : ClosureKind} {vals : List eval.request.ReqVal}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {M : eval.query.machine.Machine} {a : AClosed} {wid : Bool}
    (hI : CloseInvL nodes Λ ctx w wid π₀ vals kind W heap ps T M a) : RoomCount.GivensOne a := by
  refine ⟨hI.gone, fun g hg => ?_⟩
  obtain ⟨n, σ, hn, hσ, hg1⟩ := hI.givens g hg
  obtain ⟨e1, e2⟩ := givenAt_mem hg1
  rw [e1, e2]
  exact ⟨hn, hσ⟩

/-- **The roots of the nodes** (LC's `NodeBases`): node 0 has the empty root (`node0`); a node
with an entry a nonempty one (`EntryBase`); a node without an entry, but node 0, is a class node
(`MachRep.classesAll`) of a root whose path id is not 0 (`MachRep.classesNz`), so not empty. -/
theorem _root_.Lemma.Link.QueryClose.CloseInvL.nodeBases {π₀ : Place} {kind : ClosureKind} {vals : List eval.request.ReqVal}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {M : eval.query.machine.Machine} {a : AClosed} {wid : Bool}
    (hI : CloseInvL nodes Λ ctx w wid π₀ vals kind W heap ps T M a) : RoomCount.NodeBases a := by
  refine ⟨(node0 hI.mach hI.world.wf).2.1, fun n hn0 hn hb => ?_⟩
  cases he : a.entry n with
  | some π => exact (hI.eb n π hn he).2.1 (by rw [hb]; rfl)
  | none =>
    have hlt : n < M.out.contexts.val.length := by rw [hI.mach.out.nodes]; exact hn
    obtain ⟨hR, -, hE⟩ := hI.mach.out.ctx n _ (List.getElem?_eq_getElem hlt)
    have hxe : M.out.contexts.val[n].entry = none := by
      rw [he] at hE
      cases hx : M.out.contexts.val[n].entry with
      | none => rfl
      | some v => rw [hx] at hE; exact (hE : False).elim
    have hk := hI.mach.classesAll n _ hn0 (List.getElem?_eq_getElem hlt) hxe
    rw [hb] at hR
    exact hI.mach.classesNz _ _ _ _ hk (Encode.pathRep_nil_zero hI.world.wf hR)

/-- The run table itself covers every nonzero class node, within the planner's root bound. -/
theorem closeInvL_classes {π₀ : Place} {kind : ClosureKind} {vals : List eval.request.ReqVal}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {M : eval.query.machine.Machine} {a : AClosed} {wid : Bool} {bound : Nat}
    (hI : CloseInvL nodes Λ ctx w wid π₀ vals kind W heap ps T M a) (hlen : T.length ≤ bound) :
    ∃ sC : Finset Key, sC.card ≤ bound ∧
      ∀ n, n ≠ 0 → n < a.nodes → a.entry n = none → a.base n ∈ sC := by
  refine ⟨T.toFinset, T.toFinset_card_le.trans hlen, fun n hn0 hn he => ?_⟩
  exact List.mem_toFinset.mpr (hI.classRoots n hn he (hI.nodeBases.2 n hn0 hn))

section
open Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS
variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
  {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
  {M : eval.query.machine.Machine} {a : AClosed} {kind : ClosureKind} {vals : List eval.request.ReqVal}

/-- Distinct places met across all the nodes of one closure machine. -/
noncomputable def closeMet (a : AClosed) : Finset Place := (metPairs a).image (·.2)

theorem closeMet_mem {σ : Place} : σ ∈ closeMet a ↔ ∃ n, n < a.nodes ∧ σ ∈ a.places n := by
  classical
  simp only [closeMet, metPairs, Finset.mem_image, Finset.mem_sigma, Finset.mem_range,
    List.mem_toFinset, Sigma.exists]
  constructor
  · rintro ⟨n, x, ⟨hn, hx⟩, rfl⟩
    exact ⟨n, hn, hx⟩
  · rintro ⟨n, hn, hσ⟩
    exact ⟨n, σ, ⟨hn, hσ⟩, rfl⟩

theorem closeMet_canon (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place vals kind W heap ps T M a)
    {σ : Place} (hm : σ ∈ closeMet a) :
    σ ∈ KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place
      (ARec.Rep (c.widening A L)) := by
  obtain ⟨n, hn, hs⟩ := closeMet_mem.mp hm
  obtain ⟨ρ, src⟩ := inv.sources n σ hn hs
  have run := run_query hS hT he inv.world.run
  obtain ⟨ens, can⟩ := visitOrigin_ens_canon (env_widening hS) run.1
    (QueryDepthW.Rank.answer_good_widening hS _ hT e he) (entry_region_widening hS hT he) src
  exact ⟨ids_of_canon ens can, (run.2.2.2.2.2.1 ρ σ src.asked_done.1 src.asked_done.2).2⟩

end

/-- The deeper routes into the entries of this closure supply their regional count. -/
theorem closeInvL_entries {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {kind : ClosureKind} {vals : List eval.request.ReqVal} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {M : eval.query.machine.Machine} {a : AClosed}
    (hI : CloseInvL nodes Λ ctx (c.widening A L) true e.place vals kind W heap ps T M a) :
    ∃ ents : Key → Finset Place, (∀ R, (ents R).card ≤ entMax c.prog A L.rows) ∧
      ∀ n σ, n < a.nodes → a.entry n = some σ → σ ∈ ents (a.base n) := by
  have E := env_widening hS
  have hg := (run_query hS hT he hI.world.run).1
  obtain ⟨hway, hsited, -⟩ := walkChoice_rootsQ E hS.intake.2.2 T
  have counted (n : Nat) (π : Place) (hn : n < a.nodes) (hm : π ∈ a.places n) :
      π ∈ closeMet a := closeMet_mem.mpr ⟨n, hn, hm⟩
  apply RoomCount.ents_of_entryOrigin E (RoomCount.chWorld_widening hS) (OutcomeChain.pin_widening hS)
    (RoomCount.req_noZero hS) hS.intake.2.2 hg hway hsited (s := closeMet a) _ _ _ hI.origins
  · intro π hm
    exact RoomCount.ids_cw_widening hS hT he (run_query hS hT he hI.world.run).2.1
      (fun _ _ h => h) (closeMet_canon hS hT he hI hm).1
  · intro n π hm
    have hn : n < a.nodes := by
      by_contra h
      rw [hI.clean n (by omega)] at hm
      cases hm
    obtain ⟨⟨ρ, ha, hd⟩, -⟩ := hI.met n π hn hm
    exact ⟨counted n π hn hm, (canon_facts E hg (QueryDepthW.Rank.answer_good_widening hS _ hT e he)
      (entry_region_widening hS hT he) (entry_noZ hS hT he) ha hd).2.1⟩
  · intro n π hn hen
    obtain ⟨m, hm, hπ⟩ := hI.ein n π hn hen
    obtain ⟨⟨ρ, ha, hd⟩, -⟩ := hI.met m π hm hπ
    obtain ⟨hb, hpos, heq⟩ := hI.eb n π hn hen
    have hx := qRun_done_root_walkXr hS hT he hI.world.run ha hd _ hb (Nat.pos_of_ne_zero hpos)
    exact ⟨heq.symm ▸ hx, counted m π hm hπ⟩

/-- **The places met lie in a set of at most `Dc` places** (the premise `hD` of LC's
`pcount_le_meets`): the canonical places with a visit origin (`CloseInvL.sources`), counted by
`CloseCounts.canon`, below the innermost root of their node. -/
theorem closeInvL_metDc {π₀ : Place} {kind : ClosureKind} {vals : List eval.request.ReqVal}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {M : eval.query.machine.Machine} {a : AClosed} {wid : Bool}
    (hI : CloseInvL nodes Λ ctx w wid π₀ vals kind W heap ps T M a)
    {P : Program} {A : Annotations} {N : Nat}
    (hcanon : ∀ s : Finset Place, (∀ σ ∈ s, ∃ ρ, VisitOrigin w π₀ T ρ σ) →
      s.card ≤ Dc P A N) :
    ∃ D : Finset Place, D.card ≤ Dc P A N ∧ ∀ n σ, n < a.nodes → σ ∈ a.places n →
      σ ∈ D ∧ Innermost (Place.path σ) (a.base n).length ∧ a.base n <+: Place.path σ := by
  refine ⟨ps.toFinset.filter fun σ => ∃ ρ, VisitOrigin w π₀ T ρ σ,
    hcanon _ fun σ hσ => (Finset.mem_filter.mp hσ).2, fun n σ hn hσ => ?_⟩
  obtain ⟨-, ⟨c, hc, -⟩, hinn, hpre⟩ := hI.met n σ hn hσ
  exact ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_of_getElem? hc), hI.sources n σ hn hσ⟩, hinn, hpre⟩

/-- **The `given`s of a state of the loop of `close` are at most `meets`** (LC's
`givens_le_meets`). -/
theorem close_givens_of_entries {π₀ : Place} {kind : ClosureKind} {vals : List eval.request.ReqVal}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {M : eval.query.machine.Machine} {a : AClosed} {wid : Bool}
    (hI : CloseInvL nodes Λ ctx w wid π₀ vals kind W heap ps T M a)
    {P : Program} {A : Annotations} {N : Nat}
    (canon : ∀ s : Finset Place, (∀ σ ∈ s, ∃ ρ, VisitOrigin w π₀ T ρ σ) → s.card ≤ Dc P A N)
    (entries : ∃ Ent : Key → Finset Place, (∀ R, (Ent R).card ≤ entMax P A N) ∧
      ∀ n c, n < a.nodes → a.entry n = some c → c ∈ Ent (a.base n)) :
    M.out.givens.val.length ≤ meets P A N := by
  obtain ⟨D, hDc, hD⟩ := closeInvL_metDc hI canon
  obtain ⟨Ent, hEnt, hen⟩ := entries
  exact RoomCount.givens_le_meets hI.mach hI.world.wf hI.world.rep.table.2.1 hI.givensOne hDc hD
    Ent hEnt hen hI.nodeBases

theorem closeCounts_givens {π₀ : Place} {kind : ClosureKind} {vals : List eval.request.ReqVal}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {M : eval.query.machine.Machine} {a : AClosed} {wid : Bool}
    (hI : CloseInvL nodes Λ ctx w wid π₀ vals kind W heap ps T M a)
    {P : Program} {A : Annotations} {N : Nat} (hC : CloseCounts P A N w π₀ T M a) :
    M.out.givens.val.length ≤ meets P A N :=
  close_givens_of_entries hI hC.canon hC.ents

/-- **The work list of a state of the loop of `close` is at most `meets`** (LC's
`work_le_meets`). -/
theorem closeCounts_work {π₀ : Place} {kind : ClosureKind} {vals : List eval.request.ReqVal}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {M : eval.query.machine.Machine} {a : AClosed} {wid : Bool}
    (hI : CloseInvL nodes Λ ctx w wid π₀ vals kind W heap ps T M a)
    {P : Program} {A : Annotations} {N : Nat} (hC : CloseCounts P A N w π₀ T M a) :
    M.work.val.length ≤ meets P A N := by
  obtain ⟨D, hDc, hD⟩ := closeInvL_metDc hI hC.canon
  obtain ⟨Ent, hEnt, hen⟩ := hC.ents
  exact RoomCount.work_le_meets hI.mach hI.world.wf hI.world.rep.table.2.1 hI.workNodup hDc hD
    Ent hEnt hen hI.nodeBases

/-- **The nodes of a state of the loop of `close`** are at most `1 + 2 Dc` (`nodes_le_room`): the
entries have both a slot and a visit origin (`ein`, `met`, `sources`), so these are places that
`CloseCounts.canon` counts. -/
theorem closeInvL_nodes_of_canon {π₀ : Place} {kind : ClosureKind} {vals : List eval.request.ReqVal}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {M : eval.query.machine.Machine} {a : AClosed}
    (hI : CloseInvL nodes Λ ctx w true π₀ vals kind W heap ps T M a)
    {P : Program} {A : Annotations} {N : Nat}
    (canon : ∀ s : Finset Place, (∀ σ ∈ s, ∃ ρ, VisitOrigin w π₀ T ρ σ) → s.card ≤ Dc P A N) :
    T.length ≤ Sw P A N → a.nodes ≤ 1 + 2 * Dc P A N := by
  intro hlen
  set sE : Finset Place :=
    ps.toFinset.filter fun σ => ∃ ρ, VisitOrigin w π₀ T ρ σ with hsE
  have hcard : sE.card ≤ Dc P A N :=
    canon sE fun σ hσ => (Finset.mem_filter.mp hσ).2
  have hE : ∀ n π, n < a.nodes → a.entry n = some π → π ∈ sE := by
    intro n π hn he
    obtain ⟨m, hm, hπ⟩ := hI.ein n π hn he
    obtain ⟨-, ⟨c, hc, -⟩, -⟩ := hI.met m π hm hπ
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_of_getElem? hc), hI.sources m π hm hπ⟩
  obtain ⟨sC, hsC, hCl⟩ := closeInvL_classes hI hlen
  exact RoomCount.nodes_le_room hI.mach hI.world.wf hI.world.rep.table.2.1 hI.eb sE sC hcard hsC
    hE hCl

theorem closeInvL_nodes {π₀ : Place} {kind : ClosureKind} {vals : List eval.request.ReqVal}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {M : eval.query.machine.Machine} {a : AClosed}
    (hI : CloseInvL nodes Λ ctx w true π₀ vals kind W heap ps T M a)
    {P : Program} {A : Annotations} {N : Nat} (hC : CloseCounts P A N w π₀ T M a) :
    T.length ≤ Sw P A N → a.nodes ≤ 1 + 2 * Dc P A N :=
  closeInvL_nodes_of_canon hI hC.canon

/-- **`VRoomL` at a state of the loop of `close`** from its counts (`CloseCounts`), the reads of a
record at most `rrmax` and the planner's acceptance on a 64-bit platform. -/
theorem vroomL_of {π₀ : Place} {kind : ClosureKind} {vals : List eval.request.ReqVal}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {M : eval.query.machine.Machine} {a : AClosed}
    (hI : CloseInvL nodes Λ ctx w true π₀ vals kind W heap ps T M a)
    {P : Program} {A : Annotations} {N : Nat} (h64 : Usize.max = 2 ^ 64 - 1)
    (hq : P.queryRoom A N ≤ roomCap) (hlen : T.length ≤ Sw P A N) (hC : CloseCounts P A N w π₀ T M a) {σ : Place}
    (hR : FinishedVisitReads nodes Λ ctx w true π₀ σ (rrmax P A N)) :
    VRoomL P A N w M a σ (FinishedVisitReads nodes Λ ctx w true π₀ σ) := by
  have hN := closeInvL_nodes hI hC hlen
  have hIN := RoomCount.nodes_entries_le hI.mach
  have hIE := RoomCount.edge_index_entries_le hI.mach
  have hcls := RoomCount.classes_entries_le hI.mach
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := RoomCount.close_sums_lt h64 hq hN (le_refl (rrmax P A N))
    (closeCounts_givens hI hC) hIN hIE hC.edges (closeCounts_work hI hC)
  refine ⟨rrmax P A N, hR, s1, s2, s3, s4, s5, s6, ?_⟩
  intro _ M' a' h1 h2 h3 h4 h5 heap'' gl Ps Es hGR hEs hPs
  have hpl : gl.places.items.val.length = Ps.length := by
    rw [← hGR.1.1, List.length_map]
  have hcls' : M'.classes.entries.val.length ≤ a.nodes := by rw [h2]; exact hcls
  obtain ⟨g1, g2, g3, g4, g5⟩ := RoomCount.groom_sums_lt h64 hq hN (le_refl (rrmax P A N)) hIE
    hC.edges (closeCounts_work hI hC) hcls' h1 h3 h4 h5 hEs (hpl ▸ hPs)
  exact ⟨by rw [hpl]; omega, by rw [hpl]; omega, g3, g4, by rw [hpl]; omega⟩

/-- **The counts of every state of the loop of `close`** from the state `W0 heap0 ps0 T0` (the
premise `hC` of `closeRoomL_of`, rd-run-26): the named counts in LC's forms at each state of the
loop that `CloseInvL` describes. -/
def CloseCountsL (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (π₀ : Place) (kind : ClosureKind) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap)
    (ps0 : List Place) (T0 : List Key) : Prop :=
  ∀ W heap ps T M a, MStepL nodes Λ ctx w true (GR w π₀) W0 heap0 ps0 T0 W heap ps T .physical →
    CloseInvL nodes Λ ctx w true π₀ ctx.request.values.val kind W heap ps T M a →
    (∀ s : Finset Place, (∀ σ ∈ s, ∃ ρ, VisitOrigin w π₀ T ρ σ) → s.card ≤ Dc Λ.P Λ.A Λ.N) ∧
      M.out.edges.val.length ≤ edgesC Λ.P Λ.A Λ.N

/-- **`CloseRoomL` from the counts of the states of the loop** (rd-run-25): the rooms of `close` in
the ledger hold when every state of the loop has its counts (`CloseCounts`), the distinct reads of each finished
record at a visit are at most `rrmax`, and the planner accepts the program on a 64-bit platform. -/
theorem closeRoomL_of {π₀ : Place} {kind : ClosureKind} {W0 : eval.query.world.World}
    {heap0 : eval.heap.Heap} {ps0 : List Place} {T0 : List Key}
    (h64 : Usize.max = 2 ^ 64 - 1) (hq : Λ.P.queryRoom Λ.A Λ.N ≤ roomCap)
    (hlen : ∀ T, GR w π₀ T → T.length ≤ Sw Λ.P Λ.A Λ.N)
    (hR : ∀ σ, FinishedVisitReads nodes Λ ctx w true π₀ σ (rrmax Λ.P Λ.A Λ.N))
    (hents : ∀ {W heap ps T M a},
      CloseInvL nodes Λ ctx w true π₀ ctx.request.values.val kind W heap ps T M a →
      ∃ Ent : Key → Finset Place, (∀ R, (Ent R).card ≤ entMax Λ.P Λ.A Λ.N) ∧
        ∀ n c, n < a.nodes → a.entry n = some c → c ∈ Ent (a.base n))
    (hC : CloseCountsL nodes Λ ctx w π₀ kind W0 heap0 ps0 T0) :
    CloseRoomL nodes Λ ctx w π₀ kind W0 heap0 ps0 T0 := by
  intro W heap ps T M a hst hI n σ _ _
  obtain ⟨hc, hedge⟩ := hC W heap ps T M a hst hI
  exact vroomL_of hI h64 hq (hlen T hI.world.run) ⟨hc, hents hI, hedge⟩ (hR σ)

end Lemma.Link.QueryTop
