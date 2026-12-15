module
public import Proofs.Query.RoomLedgerEntryPrefix
public import Proofs.Query.RoomLedgerGraphRegions
public import Proofs.Query.RoomLedgerGraphSites
public import Proofs.Query.RustGraphNeeded
public import Proofs.Query.RustGraphKnownTW

/-! Charges available at the graph builders after either closure. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Aeneas.Std Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Closure Lemma.Link.QueryWorld
  Lemma.Link.QueryClose Lemma.Link.QueryMust Lemma.Link.RoomLedger Lemma.Link.QueryGraph
  Lemma.Link.QueryGraphKnown

/-- The two vectors already counted by the planner. An edge contributes one
entry to its index, even when several reads inserted the same route. -/
def graphVectorBytes (a : AClosed) : Nat :=
  a.edges.length * bKeyEntry + a.givens.length * bGivenAt

/-- Room at the terminal state itself, including the heap inherited by Reaches. -/
theorem terminal_graph_room {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {U : Univ} {base : eval.heap.Heap} {dr : Place → Nat}
    {ctx : eval.context.Ctx} {N : Nat} (rows : N = L.rows)
    {kind W heap ps T W' heap' ps' T' M a}
    (available : VisitCounts ctx (c.widening A L) true e.place c.prog A N)
    (ready : AllocationReady ctx (lΛ (c.widening A L) A N U base dr) (c.widening A L) true e.place
      .query (QRun c A L e) W' heap' ps' T')
    (step : MStepL ctx.program.exprs.nodes.val (lΛ (c.widening A L) A N U base dr) ctx (c.widening A L) true
      (QRun c A L e) W heap ps T W' heap' ps' T' .physical)
    (inv : CloseInvL ctx.program.exprs.nodes.val (lΛ (c.widening A L) A N U base dr) ctx (c.widening A L) true
      e.place ctx.request.values.val kind W' heap' ps' T' M a) :
    a.nodes + graphVectorBytes a + 7 ≤ 3 * roomCap ∧ heap'.cells.val.length ≤ roomCap ∧
      a.nodes ≤ roomCap / bContext := by
  classical
  subst N
  obtain ⟨canon, edges⟩ := closeCountsL_query hS hT he rfl _ _ _ _ _ _ step inv
  have counts : CloseCounts c.prog A L.rows (c.widening A L) e.place T' M a :=
    ⟨canon, closeInvL_entries hS hT he inv, edges⟩
  have ns := closeInvL_nodes inv counts (RoomCount.run_roots_query hS hT he inv.world.run).2.2.2
  have gs := closeCounts_givens inv counts
  rw [inv.mach.out.givens.length_eq] at gs
  rw [inv.mach.out.edges.length_eq] at edges
  change a.edges.length ≤ edgesC c.prog A L.rows at edges
  obtain ⟨bn, bg, be, -⟩ := RoomCount.close_terms_lt hS.planned.hroom
  obtain ⟨rs, ob, eg, ledger, ghost⟩ := ready.held
  obtain ⟨active,fits,-⟩ := activeLedger ledger ghost step.ok.fits ready.slots
    (List.prefix_refl _) step.state.run (available _ step.state.run)
  have cells := ledger_cells active inv.world.wf fits.toStaticFits
  have bytes := (RoomCount.queryRoom_terms c.prog A L.rows).1.trans hS.planned.hroom
  change heap'.cells.val.length ≤ Hcells c.prog A L.rows at cells
  simp only [graphVectorBytes, bKeyEntry, bGivenAt, roomCap, bCell, bContext] at *
  exact ⟨by omega, by omega, by omega⟩

/-- Context and selected member suffixes in any terminal closure. Each
original entry read has one destination. Its suffix positions use the joint
regional read and path charge. -/
theorem terminal_route_slots {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
    {W heap ps T M a kind} (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    (gs : List AGiven) (E : Nat) :
    (runSlots (edgeRuns a ++ givenRuns E gs)).card ≤ Hpath c.prog A L.rows +
      3 * routeRoom c.prog A L.rows + (memberSuffixes gs).card := by
  let ids := entryReadIds nodes W heap ps (c.widening A L) T a
  let K := Kq c.prog A L.rows
  have card := terminal_entry_ids_region hS hT he inv
  have entry := terminal_entry_suffixes hS hT he inv
  have raw : (entrySuffixes a).card ≤ 3 * routeRoom c.prog A L.rows := by
    have kd : Kd c.prog (rhoMax c.prog A L.rows) ≤ K := kd_le_kb ..
    have length := Finset.sum_le_sum (s := ids) fun ρ _ => (Nat.min_le_right (innerOf (Place.path ρ))
      (Kd c.prog (rhoMax c.prog A L.rows))).trans kd
    change (∑ ρ ∈ ids, _) ≤ ∑ _ ∈ ids, K at length
    rw [Finset.sum_const, smul_eq_mul] at length
    exact (entry.trans length).trans ((Nat.mul_le_mul_right K card).trans_eq (Nat.mul_assoc ..))
  have cls := terminal_class_parts hS hT he inv
  have slots := terminal_run_slots a gs E
  omega

/-- Every Needed builder prefix fits for a terminal pending closure on an
admitted input. Class labels use their original roots, original entry reads are
charged in the region of their first zero row, and selected members use the
intake size of their request prefix and application definitions. -/
theorem terminal_needed_capacity {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
    {W heap ps T M a} (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (rep : c.Representable)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val .pending W heap ps T M a)
    (sem : ClosedSem (c.widening A L) a e.place .pending)
    (vectors : a.nodes + graphVectorBytes a + 7 ≤ 3 * roomCap) (word : Usize.max = 2 ^ 64 - 1) :
    NeededCapacity a := by
  intro E
  let gs := a.givens.filter neededSel
  have members := terminal_member_intake hS hT he rep inv sem neededSel
  have slots := terminal_route_slots hS hT he inv gs E
  have v := (RoomCount.queryRoom_terms c.prog A L.rows).1.trans hS.planned.hroom
  have paid : Hpath c.prog A L.rows + routeRoom c.prog A L.rows ≤ Hcells c.prog A L.rows := by
    unfold Hcells; omega
  have fewer : gs.length ≤ a.givens.length := List.length_filter_le ..
  change a.nodes + ((runSlots (edgeRuns a ++ givenRuns E gs)).card + (edgeRuns a ++ givenRuns E gs).length) +
    min 1 gs.length + 2 ≤ Usize.max
  rw [show (edgeRuns a ++ givenRuns E gs).length = a.edges.length + gs.length by simp [edgeRuns, givenRuns]]
  change (memberSuffixes gs).card ≤ _ at members
  simp only [graphVectorBytes, bKeyEntry, bGivenAt, bCell, nameLimit, longest, roomCap] at *
  omega

/-- Route keys and given instance keys are represented by paths of the terminal
heap. Each path is shorter than the heap, including when several entries use it. -/
theorem terminal_chain_lengths_of {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {vals ps cl a} (wf : WfHeap nodes heap) (rep : ClosedRep vals heap ps cl a) {gs : List AGiven} (sub : gs ⊆ a.givens) :
    edgeParts a + (gs.map fun g => g.inst.length + 1).sum ≤
      (a.edges.length + gs.length) * heap.cells.val.length := by
  have edges := QueryClose.sum_map_le a.edges (fun e => e.2.1.length) heap.cells.val.length
    (fun e he => by
      obtain ⟨x, -, rel⟩ := F1.forall₂_mem_right rep.edges he
      exact (QueryCanon.pathRep_length_le wf rel.2.1).trans (Lists.path_lt rel.2.1).le)
  have own := QueryClose.sum_map_le gs (fun g => g.inst.length + 1) heap.cells.val.length
    (fun g hg => by
      obtain ⟨x, -, rel⟩ := F1.forall₂_mem_right rep.givens (sub hg)
      exact Nat.succ_le_of_lt ((QueryCanon.pathRep_length_le wf rel.2.2.1).trans_lt
        (Lists.path_lt rel.2.2.1)))
  rw [Nat.add_mul]
  exact Nat.add_le_add edges own

theorem terminal_chain_lengths {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {vals ps cl a} (wf : WfHeap nodes heap) (rep : ClosedRep vals heap ps cl a) :
    edgeParts a + (a.givens.map fun g => g.inst.length + 1).sum ≤
      (a.edges.length + a.givens.length) * heap.cells.val.length :=
  terminal_chain_lengths_of wf rep (List.Subset.refl _)

/-- The nonclass route and member counts can spend the planner's joint
renaming charge. Every class route is already paid by its original child root. -/
theorem entryPathParts_le_routeRoom (P : Program) (A : Annotations) (N : Nat) (a : AClosed) (gs : List AGiven)
    (count : (a.edges.filter fun z => (a.entry z.2.2).isSome).length + gs.length ≤ Hren P A N) :
    entryPathParts P A N a gs ≤ routeRoom P A N := by
  have kd : Kd P (rhoMax P A N) ≤ Kq P A N := kd_le_kb ..
  unfold entryPathParts routeRoom
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ kd) _).trans
    ((Nat.add_mul _ _ _).symm.le.trans (Nat.mul_le_mul_right _ count))

/-- The part shared by Needed and Known: count the actual class labels once,
and use the smaller of the terminal heap and static bounds for the other paths. -/
noncomputable def terminalInstParts (P : Program) (A : Annotations) (N : Nat)
    (a : AClosed) (gs : List AGiven) (cells : Nat) : Nat :=
  min ((a.edges.length + gs.length) * cells)
    (Hpath P A N + entryPathParts P A N a gs)

theorem terminal_inst_parts {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
    {W heap ps T M a kind}
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    (sem : ClosedSem (c.widening A L) a e.place kind) {gs : List AGiven} (sub : gs ⊆ a.givens) :
    edgeParts a + (gs.map fun g => g.inst.length).sum ≤
      terminalInstParts c.prog A L.rows a gs heap.cells.val.length := by
  apply le_min
  · have bound := terminal_chain_lengths_of inv.world.wf inv.mach.out sub
    exact (Nat.add_le_add_left (List.sum_le_sum (fun (g : AGiven) _ => Nat.le_succ g.inst.length)) _).trans bound
  · exact terminal_path_parts hS hT he inv sem sub

/-- The selected member chains each reserve one label and an end. The final
two slots are the headroom required by the builder's index insertions. -/
noncomputable def neededEstimate (P : Program) (A : Annotations) (N : Nat)
    (a : AClosed) (cells : Nat) : Nat :=
  let gs := a.givens.filter neededSel
  a.nodes + terminalInstParts P A N a gs cells + 2 * gs.length + 2

/-- This case uses a product that the planner charges jointly. The class
segments and the product together fit its heap term. The node and given vectors
already fit their terminal byte bounds. -/
theorem neededEstimate_of_count {P : Program} {A : Annotations} {N cells : Nat} {a : AClosed}
    (plan : P.queryRoom A N ≤ roomCap) (word : Usize.max = 2 ^ 64 - 1)
    (vectors : a.nodes + graphVectorBytes a + 7 ≤ 3 * roomCap)
    (count : (a.edges.filter fun z => (a.entry z.2.2).isSome).length +
      (a.givens.filter neededSel).length ≤ Hren P A N) :
    neededEstimate P A N a cells ≤ Usize.max := by
  let gs := a.givens.filter neededSel
  have heap := (RoomCount.queryRoom_terms P A N).1.trans plan
  have paths := entryPathParts_le_routeRoom P A N a gs count
  have paid : Hpath P A N + entryPathParts P A N a gs ≤ Hcells P A N := by
    unfold Hcells
    omega
  have len : gs.length ≤ a.givens.length := List.length_filter_le ..
  change a.nodes + terminalInstParts P A N a gs cells + 2 * gs.length + 2 ≤ Usize.max
  have parts : terminalInstParts P A N a gs cells ≤ Hcells P A N :=
    (min_le_right ..).trans paid
  simp only [graphVectorBytes, bKeyEntry, bGivenAt, bCell, roomCap] at *
  omega

/-- Adding the member labels and end allowances to the joint path estimate
suffices for the existing builder at every terminal machine. -/
theorem needed_room_of_paths {P : Program} {A : Annotations} {N cells : Nat} {a : AClosed}
    (paths : edgeParts a + ((a.givens.filter neededSel).map fun g => g.inst.length).sum ≤
      terminalInstParts P A N a (a.givens.filter neededSel) cells)
    (room : neededEstimate P A N a cells ≤ Usize.max) :
    closedParts a + 2 ≤ Usize.max := by
  have selected := givenParts_selected a.givens
  rw [List.sum_map_add] at selected
  simp only [List.map_const', List.sum_replicate_nat] at selected
  unfold closedParts
  dsimp only [neededEstimate] at room
  omega

/-- An independent ceiling for the two sets of chains and the distinct walked sites. -/
noncomputable def heldGraphParts (c : Ctx) (L : Limits) (a : AClosed) (cells : Nat) : Nat :=
  (a.edges.length + a.givens.length) * cells +
    (walkSites c a.givens).card * (3 * TWL c.prog c.ann L.rows)

theorem graphParts_le_held (c : Ctx) (L : Limits) {nodes : List ir.program.Node}
    {heap : eval.heap.Heap} {vals ps cl a} (wf : WfHeap nodes heap)
    (rep : ClosedRep vals heap ps cl a) :
    edgeParts a + givenGraphParts c (TWL c.prog c.ann L.rows) a.givens ≤
      heldGraphParts c L a heap.cells.val.length := by
  have lengths := terminal_chain_lengths wf rep
  unfold heldGraphParts givenGraphParts
  omega

/-- Erasing a longest key leaves a prefix-closed set. Its proper prefixes
are distinct shorter keys, so twice the sum of lengths fits the square. -/
theorem prefix_lengths (s : Finset Key) (closed : ∀ k ∈ s, ∀ p, p <+: k → p ∈ s) :
    2 * ∑ k ∈ s, k.length ≤ s.card * s.card := by
  classical
  by_cases ne : s.Nonempty
  · obtain ⟨k, hk, longest⟩ := s.exists_max_image List.length ne
    let t := s.erase k
    have hc : ∀ q ∈ t, ∀ p, p <+: q → p ∈ t := by
      intro q hq p hp
      obtain ⟨hne, hqs⟩ := Finset.mem_erase.mp hq
      refine Finset.mem_erase.mpr ⟨?_, closed q hqs p hp⟩
      rintro rfl
      exact hne (hp.eq_of_length (Nat.le_antisymm hp.length_le (longest q hqs))).symm
    have card : s.card = t.card + 1 := (Finset.card_erase_add_one hk).symm
    have len : k.length ≤ t.card := by
      rw [← Finset.card_range k.length]
      apply Finset.card_le_card_of_injOn (fun i => k.take i)
      · intro i hi
        have lt := Finset.mem_range.mp hi
        refine Finset.mem_erase.mpr ⟨?_, closed k hk _ (List.take_prefix i k)⟩
        intro h
        have eq := congrArg List.length h
        simp [List.length_take, lt.le] at eq
        omega
      · intro i hi j hj eq
        simpa [List.length_take, (Finset.mem_range.mp hi).le, (Finset.mem_range.mp hj).le]
          using congrArg List.length eq
    have ih := prefix_lengths t hc
    rw [← Finset.sum_erase_add _ _ hk, card]
    change 2 * ((∑ p ∈ t, p.length) + k.length) ≤ (t.card + 1) * (t.card + 1)
    nlinarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem hk

/-- The request key chains together use at most half the 64-bit index space. -/
theorem reqParts_le_half {c : Ctx} (rep : c.RequestRepresentable) :
    QueryGraphKnown.reqParts c.req ≤ 2 ^ 63 := by
  classical
  obtain ⟨ps, size, covers⟩ := rep.2.2.2.1
  let s := ps.toFinset.filter (· ∈ c.reqPaths)
  have mem (p : Key) : p ∈ s ↔ p ∈ c.reqPaths :=
    ⟨fun h => (Finset.mem_filter.mp h).2,
     fun h => Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (covers p h), h⟩⟩
  have closed : ∀ k ∈ s, ∀ p, p <+: k → p ∈ s := by
    intro k hk p hp
    apply (mem p).2
    rcases (mem k).1 hk with rfl | ⟨q, v, hv, hq⟩ | ⟨y, hy, n, fs, f, eq, hf, hq⟩
    · exact Or.inl (List.prefix_nil.mp hp)
    · exact Or.inr (.inl ⟨q, v, hv, hp.trans hq⟩)
    · exact Or.inr (.inr ⟨y, hy, n, fs, f, eq, hf, hp.trans hq⟩)
  have bound := prefix_lengths s closed
  have small : s.card ≤ 2 ^ 32 :=
    (Finset.card_filter_le ..).trans (ps.toFinset_card_le.trans size.le)
  have square := Nat.mul_le_mul small small
  have sub (k : Key) (hk : c.req k ≠ none) : k ∈ s := by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hk
    exact (mem k).2 (.inr (.inl ⟨k, v, hv, List.prefix_refl _⟩))
  unfold QueryGraphKnown.reqParts
  simp only [show ∃ S : Finset Key, ∀ k, c.req k ≠ none → k ∈ S from ⟨s, sub⟩, ↓reduceDIte]
  apply LE.le.trans (b := ∑ k ∈ s, k.length)
  · apply Finset.sum_le_sum_of_subset
    intro k hk
    exact sub k (Finset.mem_filter.mp hk).2
  · omega

/-- Graph room follows from the represented chains, the inherited heap and the
distinct walked members whenever their combined estimate fits the planner cap. -/
theorem known_graph_room_of_held {c : Ctx} {L : Limits} {nodes : List ir.program.Node}
    {heap : eval.heap.Heap} {vals ps cl a} (wf : WfHeap nodes heap)
    (rep : ClosedRep vals heap ps cl a) (request : c.RequestRepresentable)
    (word : Usize.max = 2 ^ 64 - 1) (nodeCap : a.nodes ≤ roomCap / bContext)
    (fits : heldGraphParts c L a heap.cells.val.length ≤ roomCap) :
    a.nodes + edgeParts a + 1 + givenGraphParts c (TWL c.prog c.ann L.rows) a.givens +
      rowBudget c L a + QueryGraphKnown.reqParts c.req + 6 ≤ Usize.max := by
  have paths := graphParts_le_held c L wf rep
  have keys := reqParts_le_half request
  have rows := rowBudget_le request L a
  unfold roomCap bContext at *
  omega

/-- The accounting catalogue marks the common member end with zero. Every
context run targets a different node from this marker, so the two catalogues
have disjoint slots. Member insertion uses this catalogue at the actual end. -/
theorem terminal_slots_disjoint {a : AClosed} (h0 : ∀ r ∈ a.edges, r.2.2 ≠ 0) (gs : List AGiven) :
    Disjoint (runSlots (edgeRuns a)) (runSlots (givenRuns 0 gs)) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨p,z⟩ hc hg
  obtain ⟨r, hr, hit⟩ := mem_runSlots.mp hc
  obtain ⟨edge, he, rfl⟩ := List.mem_map.mp hr
  obtain ⟨r, hr, member⟩ := mem_runSlots.mp hg
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hr
  have dest : z = edge.2.2 := ((suffixSlots_destination ..).mp hit).1
  have endId : z = 0 := ((suffixSlots_destination ..).mp member).1
  exact h0 edge he (dest.symm.trans endId)

/-- Logical vector and index room for both builders at the production Reaches
state, including distinct eligible rows and the subsequent supplied-key pass. -/
theorem terminal_known_capacity {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
    {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
    {W heap ps T M a} (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (rep : c.Representable)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val .reaches W heap ps T M a)
    (sem : ClosedSem (c.widening A L) a e.place .reaches)
    (vectors : a.nodes + graphVectorBytes a + 7 ≤ 3 * roomCap) (nodeCap : a.nodes ≤ roomCap / bContext)
    (word : Usize.max = 2 ^ 64 - 1) :
    a.nodes + runCharge (edgeRuns a) + 1 + givenBudget allSel c (TWL c.prog c.ann L.rows) a.givens +
      rowBudget c L a + QueryGraphKnown.reqParts c.req + 6 ≤ Usize.max := by
  classical
  let gs := a.givens.filter allSel
  have slots := terminal_route_slots hS hT he inv gs 0
  obtain ⟨t, et, core⟩ := sem
  rw [runSlots_append, Finset.card_union_of_disjoint (terminal_slots_disjoint (closed_edge0 core) gs)] at slots
  have members := terminal_member_intake hS hT he rep inv ⟨t,et,core⟩ allSel
  have active := terminal_walk_amount hS hT he inv ⟨t,et,core⟩
  have walks := walkSites_room (hS.ann ▸ hS.planned : Planned c.prog c.ann L) active
  have v := (RoomCount.queryRoom_terms c.prog A L.rows).1.trans hS.planned.hroom
  have paid : Hpath c.prog A L.rows + routeRoom c.prog A L.rows ≤ Hcells c.prog A L.rows := by
    unfold Hcells; omega
  have rows := rowBudget_le rep.2.2 L a
  have req := reqParts_le_half rep.2.2
  change (memberSuffixes gs).card ≤ _ at members
  change a.nodes + ((runSlots (edgeRuns a)).card + (edgeRuns a).length) + 1 +
    ((runSlots (givenRuns 0 gs)).card + a.givens.length + _) + _ + _ + 6 ≤ _
  rw [show (edgeRuns a).length = a.edges.length by simp [edgeRuns]]
  simp only [graphVectorBytes, bKeyEntry, bGivenAt, bCell, bContext, nameLimit, longest, roomCap] at *
  omega

end Lemma.Link.QueryTop
