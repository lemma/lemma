module
public import Proofs.Query.RoomLedgerGraph
public import Proofs.QueryGraphPaths

/-! Counts for actual closure insertions without using the byte budget of a
request. The finite envelope uses only the totals of declared members. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Closure Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW.Rank Lemma.Ir.OutcomeChain Lemma.Ir.FrameHold
  Lemma.Link.QueryWorld Lemma.Link.QueryClose Lemma.Link.QueryMust Lemma.Link.RoomLedger
  Lemma.Link.QueryGraph Lemma.Link.QueryGraphKnown Lemma.Link.RoomUnit Lemma.Link.RoomCount
  Lemma.Link.QueryCanon

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}

/-- A route is determined by its source node and the raw read ID, even
when records of many places give rise to the same insertion. -/
theorem route_edges {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
    {W heap ps T M a kind} (hs : Setup c A L) (ht : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a) :
    a.edges.length ≤ Sw c.prog A L.rows + a.nodes * (3 * Hren c.prog A L.rows) := by
  obtain ⟨cls, card, classes⟩ := close_class_edges hs ht he inv
  let w := c.widening A L
  let ids := entryReadIds nodes W heap ps w T a
  let indices := Finset.range a.nodes ×ˢ ids
  let routes (i : Nat × Place) := a.edges.toFinset.filter fun z =>
    ∃ τ, Demand.Done w T i.2 τ ∧ RouteEdge a i.1 i.2 τ z
  have one (i) : (routes i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro z hz z' hz'
    obtain ⟨τ, done, route⟩ := (Finset.mem_filter.mp hz).2
    obtain ⟨τ', done', route'⟩ := (Finset.mem_filter.mp hz').2
    exact CntS.routeEdge_unique inv.mach inv.world.wf inv.world.rep.table.2.1 inv.nodeBases inv.eb
      done done' route route'
  have sub : a.edges.toFinset ⊆ cls ∪ indices.biUnion routes := by
    intro z hz
    have mem := List.mem_toFinset.mp hz
    rcases inv.inserted z mem with ⟨n, σ, ar, ρ, τ, hn, met, fin, read, done, route⟩ | classEdge
    · have used : ρ ∈ ids := by
        refine Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (finished_read_slot fin read), z, mem, n, hn, σ, met, ?_, τ, done, route⟩
        rwa [QueryWorld.recOf_eq inv.world.rep.table.2.1 fin]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(n, ρ),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hn, used⟩,
        Finset.mem_filter.mpr ⟨hz, τ, done, route⟩⟩)
    · exact Finset.mem_union_left _ (classes z mem classEdge)
  rw [← List.toFinset_card_of_nodup inv.mach.edgesNd]
  apply (Finset.card_le_card sub).trans
  apply (Finset.card_union_le ..).trans
  apply Nat.add_le_add card
  apply (Finset.card_biUnion_le_card_mul indices routes 1 fun i _ => one i).trans
  rw [Nat.mul_one, Finset.card_product, Finset.card_range]
  exact Nat.mul_le_mul_left _ (terminal_entry_ids_region hs ht he inv)

/-- Count member suffixes by the same static length as the semantic graph. -/
theorem member_slots {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
    {W heap ps T M a kind} (hs : Setup c A L) (ht : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    (sem : ClosedSem (c.widening A L) a e.place kind) (sel : AGiven → Bool) :
    (memberSuffixes (a.givens.filter sel)).card ≤ Dc c.prog A L.rows * PatternGraph.memberLength c.prog A := by
  refine (member_suffixes_of_length inv sem sel (K := PatternGraph.memberLength c.prog A) ?_).trans
    (Nat.mul_le_mul_right _ (terminal_member_places hs ht he inv sem sel))
  intro g hg
  have mem := (List.mem_filter.mp hg).1
  obtain ⟨tm, et, core⟩ := sem
  obtain ⟨Φ, l, fb, pg, met, -, -, -, -, path, -⟩ := (core.givens g).mp mem
  have current := (closeMet_canon hs ht he inv
    (closeMet_mem.mpr ⟨g.node, core.graph.2.2 g mem, met⟩)).1
  have cw := (ids_cw_widening hs ht he (run_query hs ht he inv.world.run).2.1 (fun _ _ h => h) current).2
  rw [pg] at cw
  have len := (PatternGraph.made_path hs (madeL_of_cw cw)).1
  dsimp only at len
  rw [path, List.length_append] at len
  omega

noncomputable def pathClosureCharge (P : Program) (A : Annotations) (N : Nat) : Nat :=
  1 + 2 * Dc P A N + 1 +
    (Hpath P A N + 3 * routeRoom P A N + Dc P A N * PatternGraph.memberLength P A) +
    (Sw P A N + (1 + 2 * Dc P A N) * (3 * Hren P A N)) + meets P A N

theorem path_closure_charge {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
    {W heap ps T M a kind} (hs : Setup c A L) (ht : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    (sem : ClosedSem (c.widening A L) a e.place kind) (sel : AGiven → Bool) (E : Nat) :
    a.nodes + 1 + (runSlots (edgeRuns a ++ givenRuns E (a.givens.filter sel))).card +
      a.edges.length + a.givens.length ≤ pathClosureCharge c.prog A L.rows := by
  have canon := visitOrigin_card hs ht he inv.world.run
  have ns := closeInvL_nodes_of_canon inv canon (run_roots_query hs ht he inv.world.run).2.2.2
  have gs := close_givens_of_entries inv canon (closeInvL_entries hs ht he inv)
  rw [inv.mach.out.givens.length_eq] at gs
  have edges := (route_edges hs ht he inv).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right (3 * Hren c.prog A L.rows) ns) _)
  have slots := terminal_route_slots hs ht he inv (a.givens.filter sel) E
  have members := member_slots hs ht he inv sem sel
  unfold pathClosureCharge
  omega

/-- Distinct open members walk the site catalogue at most once each. -/
noncomputable def siteCharge (P : Program) (A : Annotations) (N : Nat) : Nat :=
  memBefore P P.definitions.length * (3 * TWL P A N)

noncomputable def producerCharge (P : Program) (A : Annotations) (N : Nat) : Nat :=
  4 * pathClosureCharge P A N + 2 * siteCharge P A N

noncomputable def pathFactor (P : Program) (A : Annotations) : Nat :=
  (Finset.range (PatternGraph.memberTotal P A + 1)).sup (producerCharge P A)

/-- A row allowance exceeding every member total is immaterial. There
are no given row lists, no met row roots, and no row steps on sites. -/
theorem producer_le_factor (hs : Setup c A L) :
    producerCharge c.prog A L.rows ≤ pathFactor c.prog A := by
  by_cases small : L.rows ≤ PatternGraph.memberTotal c.prog A
  · exact Finset.le_sup (f := producerCharge c.prog A) (Finset.mem_range.mpr (Nat.lt_succ_of_le small))
  have noRows (d) : ¬ c.prog.RequestRows A d := by
    rintro ⟨d', D, m, hd, hm, hg, -, ty⟩
    exact small (PatternGraph.rows_of_member hs hd hm hg ty)
  have zero (d f) : rowMembers c.prog d f = 0 := by
    unfold rowMembers
    split
    · rename_i D hd
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro m hm
      simp only [decide_eq_true_eq]
      rintro ⟨hg, ty⟩
      exact small (PatternGraph.rows_of_member hs hd hm hg ty)
    · rfl
  have frames (fuel) : c.prog.frames A L.rows fuel = c.prog.frames A 0 fuel := by
    induction fuel with
    | zero => funext d; simp [Program.frames]
    | succ k ih => funext d; simp only [Program.frames, ih, noRows, ↓reduceIte]
  have dc : Dc c.prog A L.rows = Dc c.prog A 0 := by
    simp only [Dc, Program.bound, Program.framesOf, frames]
  have roots (n d) : rootsMet c.prog A n d = 0 := by simp [rootsMet, zero]
  have fold {α : Type} (xs : List α) : (xs.map fun _ => 0).foldr max (0 : Nat) = 0 := by
    induction xs <;> simp_all only [List.map_nil, List.foldr_nil, List.map_cons, List.foldr_cons, max_self]
  have depth (n fuel d) : rhoF c.prog A n fuel d = 0 := by
    induction fuel generalizing d with
    | zero => rfl
    | succ k ih =>
      simp only [rhoF, rhoStep, ih, zero, lt_self_iff_false, ↓reduceIte, ite_self, max_self]
      exact fold _
  have units (n) : rhoU c.prog A n = 0 := by
    unfold rhoU
    refine Eq.trans ?_ (fold (List.range c.prog.definitions.length))
    congr 2
    funext d
    split <;> simp [rho, depth]
  have noRoots (n) : rootsMet c.prog A n = fun _ => 0 := funext (roots n)
  have same : producerCharge c.prog A L.rows = producerCharge c.prog A 0 := by
    simp [producerCharge, pathClosureCharge, siteCharge, TWL, units, meets, entMax,
      Hpath, routeRoom, Sw, Hren, noRoots, dc]
  rw [same]
  exact Finset.le_sup (f := producerCharge c.prog A) (Finset.mem_range.mpr (Nat.succ_pos _))

/-- The two passes count subsets of the same distinct input support. -/
theorem direct_paths (hs : Setup c A L) {π : Place} {b : AClosed}
    (sem : ClosedSem (c.widening A L) b π .reaches) :
    rowBudget c L b + QueryGraphKnown.reqParts c.req ≤ 2 * suppliedPathWeight c L := by
  obtain ⟨ks, keys, wt⟩ := PatternGraph.input_paths hs
  rw [wt, two_mul]
  apply Nat.add_le_add
  · apply Finset.sum_le_sum_of_subset
    intro k hk
    obtain ⟨g, hg, D, m, rv, -, -, supplied, -, row, depth⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨tm, et, core⟩ := sem
    obtain ⟨Φ, l, fb, -, -, -, -, -, -, -, eq, -⟩ := (core.givens g).mp hg
    rw [eq] at supplied
    split at supplied
    · exact (keys k).mpr (.inr ⟨Φ.keyOf l, rv, supplied, row, depth⟩)
    · contradiction
  · obtain ⟨s, sub, -⟩ := hs.intake.2.2
    simp only [QueryGraphKnown.reqParts, show ∃ s : Finset Key, ∀ k, c.req k ≠ none → k ∈ s
      from ⟨s, sub⟩, ↓reduceDIte]
    exact Finset.sum_le_sum_of_subset fun k hk => (keys k).mpr (.inl (Finset.mem_filter.mp hk).2)

end Lemma.Link.QueryTop
