module
public import Proofs.Query.GraphPathSize
public import Proofs.QueryIrrelevance

/-! Charges for the two graphs returned by query. The bound by producers keeps
the actual closures and their shared suffixes. The static version replaces
those counts by planner quantities and bounds the distinct direct paths
separately. The supplied-path estimate uses no representability ceilings.
The original estimate below still uses both ceilings. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Closure Lemma.Ir.QueryFinitePattern
  Lemma.Link.QueryWorld Lemma.Link.QueryClose Lemma.Link.QueryMust Lemma.Link.RoomLedger
  Lemma.Link.QueryGraph Lemma.Link.QueryGraphKnown Lemma.Link.RoomUnit

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}

/-- Closure nodes, the common end, suffixes by destination and first edges. -/
noncomputable def closureCharge (P : Program) (A : Annotations) (N : Nat) : Nat :=
  1 + 2 * Dc P A N + 1 + (Hpath P A N + 3 * routeRoom P A N + Dc P A N * Kq P A N) +
    edgesC P A N + meets P A N

/-- Counts for either closure. The selected keys need at most one copy of
each proper suffix of each distinct canonical member place. -/
theorem closure_charge {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
    {W heap ps T M a kind} (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    (sem : ClosedSem (c.widening A L) a e.place kind) (sel : AGiven → Bool) (E : Nat) :
    a.nodes + 1 + (runSlots (edgeRuns a ++ givenRuns E (a.givens.filter sel))).card +
      a.edges.length + a.givens.length ≤ closureCharge c.prog A L.rows := by
  have edges := close_edges_query hS hT he inv
  have counts : CloseCounts c.prog A L.rows (c.widening A L) e.place T M a :=
    ⟨visitOrigin_card hS hT he inv.world.run, closeInvL_entries hS hT he inv, edges⟩
  have ns := closeInvL_nodes inv counts (RoomCount.run_roots_query hS hT he inv.world.run).2.2.2
  have gs := closeCounts_givens inv counts
  rw [inv.mach.out.givens.length_eq] at gs
  rw [inv.mach.out.edges.length_eq] at edges
  have slots := terminal_route_slots hS hT he inv (a.givens.filter sel) E
  have members := terminal_member_suffixes_le_Dc hS hT he inv sem sel
  unfold closureCharge
  omega

/-- Producer bound and the same charges with static closure counts. The
distinct supplied row paths can grow independently of the row allowance. -/
def GraphSizes (c : Ctx) (A : Annotations) (L : Limits) (π : Place) (gn gk : KeyGraph) : Prop :=
  ∃ a b E, ClosedSem (c.widening A L) a π .pending ∧ ClosedSem (c.widening A L) b π .reaches ∧
    gn.size ≤ neededSize a E ∧
    gk.size ≤ knownSize c L (TWL c.prog A L.rows) b ∧
    gn.size + gk.size ≤ 4 * closureCharge c.prog A L.rows +
      2 * (siteCharge c.prog A L.rows + rowBudget c L b + QueryGraphKnown.reqParts c.req) ∧
    gn.size + gk.size ≤ producerCharge c.prog A L.rows +
      2 * (rowBudget c L b + QueryGraphKnown.reqParts c.req)

theorem graphSizes_of {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
    {W heap ps T M a V heap' qs S M' b E gn gk}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val .pending W heap ps T M a)
    (sem : ClosedSem (c.widening A L) a e.place .pending)
    (inv' : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val .reaches V heap' qs S M' b)
    (sem' : ClosedSem (c.widening A L) b e.place .reaches)
    (hn : KeyGraph.size gn ≤ neededSize a E)
    (hk : KeyGraph.size gk ≤ knownSize c L (TWL c.prog A L.rows) b) :
    GraphSizes c A L e.place gn gk := by
  refine ⟨a, b, E, sem, sem', hn, hk, ?_⟩
  have n := closure_charge hS hT he inv sem neededSel E
  have k := closure_charge hS hT he inv' sem' (knownSel c b) 0
  have n' := path_closure_charge hS hT he inv sem neededSel E
  have k' := path_closure_charge hS hT he inv' sem' (knownSel c b) 0
  obtain ⟨t, et, core⟩ := sem'
  rw [runSlots_append, Finset.card_union_of_disjoint (terminal_slots_disjoint (closed_edge0 core) _)] at k k'
  have walks := Nat.mul_le_mul_right (3 * TWL c.prog A L.rows) (walkSites_count c b.givens)
  have gs := List.length_filter_le neededSel a.givens
  simp only [neededSize, knownSize, givenBudget, producerCharge, siteCharge, runCharge, List.length_append,
    show (edgeRuns a).length = a.edges.length by simp [edgeRuns],
    show (edgeRuns b).length = b.edges.length by simp [edgeRuns],
    show (givenRuns E (a.givens.filter neededSel)).length =
      (a.givens.filter neededSel).length by simp [givenRuns]] at hn hk ⊢
  constructor <;> omega

/-- Two passes over the direct paths suffice, even when both sets overlap.
The producer counts are independent of request and row representability. -/
theorem GraphSizes.weightWithPaths {π : Place} {gn gk : KeyGraph}
    (sizes : GraphSizes c A L π gn gk) (hs : Setup c A L) (he : HasEntry es π) :
    gn.size + gk.size ≤ pathFactor c.prog A * queryWeight c A L es + 4 * suppliedPathWeight c L := by
  obtain ⟨a, b, E, -, sem, -, -, -, charge⟩ := sizes
  have direct := direct_paths hs sem
  obtain ⟨e, mem, -⟩ := he
  have pos : 1 ≤ queryWeight c A L es := (List.length_pos_of_mem mem).trans_le (Nat.le_add_right ..)
  have static := (producer_le_factor hs).trans (Nat.le_mul_of_pos_right _ pos)
  omega

/-- Maximum length of a request key or of a consulted row key at depth N. -/
def directLength (P : Program) (N : Nat) : Nat :=
  N * (P.definitions.length + 2) + P.definitions.length + 1

theorem direct_charge (hS : Setup c A L) {B : Nat}
    (paths : ∃ ps : List Key, ps.length ≤ B ∧ ∀ k ∈ c.reqPaths, k ∈ ps) (a : AClosed) :
    rowBudget c L a + QueryGraphKnown.reqParts c.req ≤
      2 * B * directLength c.prog L.rows := by
  obtain ⟨ps, size, covers⟩ := paths
  have lengths := @finP_site_len c A hS.planned.haccepted.hshaped hS.planned.haccepted.hscope hS.ann
  have pay (s : Finset Key) (sub : ∀ k ∈ s, k ∈ c.reqPaths)
      (len : ∀ k ∈ s, k.length ≤ directLength c.prog L.rows) :
      ∑ k ∈ s, k.length ≤ B * directLength c.prog L.rows := by
    have card := Finset.card_le_card (show s ⊆ ps.toFinset from
      fun k hk => List.mem_toFinset.mpr (covers k (sub k hk)))
    have h := Finset.sum_le_sum len
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ (card.trans (ps.toFinset_card_le.trans size)))
  rw [two_mul, Nat.add_mul]
  apply Nat.add_le_add
  · apply pay
    · intro k hk
      have pool := (Finset.mem_filter.mp hk).1
      unfold rowPool at pool
      split at pool
      · exact (Finset.mem_filter.mp pool).2.1
      · exact False.elim (Finset.notMem_empty _ pool)
    intro k hk
    obtain ⟨g, -, D, m, rv, -, -, -, shape, row, depth⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨x, d, -, -, site, pre, -⟩ := finP_rowKey_prefix shape row
    exact ((lengths site).2.1 k pre).trans
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ depth) _) _)
  · obtain ⟨ks, sub, -⟩ := hS.intake.2.2
    simp only [QueryGraphKnown.reqParts, show ∃ s : Finset Key, ∀ k, c.req k ≠ none → k ∈ s
      from ⟨ks, sub⟩, ↓reduceDIte]
    apply pay
    · intro k hk
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hk).2
      exact .inr (.inl ⟨k, v, hv, List.prefix_refl _⟩)
    intro k hk
    have req := (Finset.mem_filter.mp hk).2
    have depth := QueryIrrelevance.Ctx.Intake.rows_le_of_req hS.intake req
    obtain ⟨p, l, d, rfl, site⟩ := QuerySimBasic.keyOf_site (hS.intake.1 k req)
    rw [finP_rows_label] at depth
    have len := (lengths site).1
    have := Nat.mul_le_mul_right (c.prog.definitions.length + 2) depth
    simp only [directLength, List.length_append, List.length_singleton]
    omega

end Lemma.Link.QueryTop

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Link.QueryGraphKnown

/-- At fixed row count, reserve both closures, one walk catalogue and two
direct passes over at most B distinct paths each. -/
noncomputable def graphCharge (P : Program) (A : Annotations) (B N : Nat) : Nat :=
  4 * closureCharge P A N + 2 * (siteCharge P A N + 2 * B * directLength P N)

/-- Normalize the static charges by the minimum weight of a nonempty answer.
Only admitted row counts enter the maximum. This finite envelope uses the
limit on representable row counts, independently of the direct path budget. -/
noncomputable def graphFactor (P : Program) (A : Annotations) (B : Nat) : Nat :=
  ((Finset.range nameLimit).filter fun n => ∃ L, Planned P A L ∧ L.rows = n).sup fun n =>
    graphCharge P A B n / (1 + P.definitions.length * (n + 1) * P.occurrences A) + 1

theorem GraphSizes.weight {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {π : Place} {gn gk : KeyGraph} (sizes : GraphSizes c A L π gn gk)
    (hs : Setup c A L) (hl : L.Representable) (he : HasEntry es π)
    {B : Nat} (paths : ∃ ps : List Key, ps.length ≤ B ∧ ∀ k ∈ c.reqPaths, k ∈ ps) :
    gn.size + gk.size ≤ graphFactor c.prog A B * queryWeight c A L es := by
  obtain ⟨a, b, E, -, -, -, -, charge, -⟩ := sizes
  have direct := direct_charge hs paths b
  have paid : gn.size + gk.size ≤ graphCharge c.prog A B L.rows := by unfold graphCharge; omega
  let D := 1 + c.prog.definitions.length * (L.rows + 1) * c.prog.occurrences A
  have bound : graphCharge c.prog A B L.rows / D + 1 ≤ graphFactor c.prog A B :=
    Finset.le_sup (f := fun n =>
      graphCharge c.prog A B n / (1 + c.prog.definitions.length * (n + 1) * c.prog.occurrences A) + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl.2, L, hs.planned, rfl⟩)
  obtain ⟨e, mem, -⟩ := he
  have weight : D ≤ queryWeight c A L es := Nat.add_le_add_right (List.length_pos_of_mem mem) _
  apply paid.trans
  rw [Nat.mul_comm]
  exact (Nat.lt_mul_div_succ _ (show D > 0 by unfold D; omega)).le.trans (Nat.mul_le_mul weight bound)

end Lemma.Link.QueryTop
