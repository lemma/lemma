module
public import Proofs.Query.RoomLedgerGraphPaths
public import Proofs.Query.RoomLedgerCloseCanon

/-! The proper suffixes which the graph builder interns for record routes. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.Closure
  Lemma.Link.QueryWorld Lemma.Link.QueryClose Lemma.Link.QueryCanon Lemma.Link.QueryMust
  Lemma.Link.QueryGraph Lemma.Link.RoomLedger Lemma.Link.RoomCount

/-- The allocated graph nodes realizing a suffix in the catalogue. -/
noncomputable def internedSuffixNodes (b : eval.query.graph.GraphBuilder) (catalogue : Finset (Key × Nat)) :
    Finset Nat :=
  catalogue.biUnion fun kd => (Finset.range b.nodes.val).filter fun n =>
    SuffixPath (builderGraph b) (IsSuffix b) n (kd.1.map SegPat.ofSegment) kd.2

theorem internedSuffixNodes_card {b : eval.query.graph.GraphBuilder} {A : Built} (rep : BuilderRep b A)
    (catalogue : Finset (Key × Nat)) : (internedSuffixNodes b catalogue).card ≤ catalogue.card := by
  refine LE.le.trans (b := catalogue.card * 1) ?_ (by simp)
  apply Finset.card_biUnion_le_card_mul
  intro kd _
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  exact (interned_suffix_eq rep (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2).mpr ⟨rfl, rfl⟩

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
  {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
  {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
  {M : eval.query.machine.Machine} {a : AClosed} {kind : ClosureKind}

/-- For a fixed original read, entering it from several nodes always selects the same
destination. The entry place and its innermost canonical base identify the machine node. -/
theorem read_destination_unique
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    {ρ x y : Place} {n m : Nat} {z z' : Nat × Key × Nat} (done : Done (c.widening A L) T ρ x)
    (done' : Done (c.widening A L) T ρ y) (route : RouteEdge a n ρ x z)
    (route' : RouteEdge a m ρ y z') : z.2.2 = z'.2.2 := by
  cases done_unique done done'
  obtain ⟨len, t, -, -, rfl, ht, et⟩ := route
  obtain ⟨len', t', -, -, rfl, ht', et'⟩ := route'
  obtain ⟨h, pos, base⟩ := inv.eb t x ht et
  obtain ⟨h', pos', base'⟩ := inv.eb t' x ht' et'
  refine node_eq inv.mach inv.world.wf inv.world.rep.table.2.1 ht ht' ?_ (et.trans et'.symm) ?_
  · rw [base, base', innermost_unique h h']
  · have nz : t ≠ 0 := fun eq => pos (by rw [eq, inv.nodeBases.1]; rfl)
    have nz' : t' ≠ 0 := fun eq => pos' (by rw [eq, inv.nodeBases.1]; rfl)
    simp [nz, nz']

/-- Each represented pair is a proper, nonempty suffix of a stored entry edge and its
destination. Cardinality includes equal spellings at different destinations. -/
noncomputable def entrySuffixes (a : AClosed) : Finset (Key × Nat) :=
  ((a.edges.filter fun z => (a.entry z.2.2).isSome).toFinset).biUnion fun z =>
    (Finset.Ico 1 z.2.1.length).image (fun i => (z.2.1.drop i, z.2.2))

/-- The raw place IDs for which the finished machine contains an entry route.
An ID may have several source nodes and exactly one canonical destination. -/
noncomputable def entryReadIds (nodes : List ir.program.Node) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (w : World) (T : List Key) (a : AClosed) : Finset Place :=
  ps.toFinset.filter fun ρ => ∃ z ∈ a.edges, ∃ n < a.nodes, ∃ σ ∈ a.places n,
    ρ ∈ (QueryWorld.recOf nodes W heap ps σ).reads ∧ ∃ τ, Done w T ρ τ ∧ RouteEdge a n ρ τ z

/-- Each terminal suffix and destination comes from a raw read ID and a position in its
original root. Revisiting that read from another source adds no positions to this bound. -/
theorem terminal_entry_suffixes (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a) :
    (entrySuffixes a).card ≤ ∑ ρ ∈ entryReadIds nodes W heap ps (c.widening A L) T a,
      min (innerOf (Place.path ρ)) (Kd c.prog (rhoMax c.prog A L.rows)) := by
  let w := c.widening A L
  let target (ρ : Place) (t : Nat) : Prop :=
    ∃ n τ z, Done w T ρ τ ∧ RouteEdge a n ρ τ z ∧ z.2.2 = t
  let slots (ρ : Place) : Finset (Key × Nat) :=
    if h : ∃ t, target ρ t then
      let R := (Place.path ρ).take (innerOf (Place.path ρ))
      (Finset.range (min (innerOf (Place.path ρ)) (Kd c.prog (rhoMax c.prog A L.rows)))).image
        (fun i => (R.drop i, h.choose))
    else ∅
  apply LE.le.trans (b := ((entryReadIds nodes W heap ps w T a).biUnion slots).card)
  · apply Finset.card_le_card
    intro pair hm
    obtain ⟨z, hz, hm'⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm'
    obtain ⟨mem, isEntry⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
    rcases inv.inserted z mem with ⟨n, σ, ar, ρ, τ, hn, met, fin, read, done, route⟩ | classEdge
    · obtain ⟨pre, ha, hd⟩ := (inv.met n σ hn met).1
      have id := List.mem_toFinset.mpr (finished_read_slot fin read)
      have asked := read_asked ha hd (Record.mayReadOwn_mayRead ((finRec_exact inv.world.rep fin).readsOwn ρ read))
      have existsTarget : ∃ t, target ρ t := ⟨_, n, τ, z, done, route, rfl⟩
      obtain ⟨m, τ', z', done', route', dst'⟩ := existsTarget.choose_spec
      have dst := (read_destination_unique inv done done' route route').trans dst'
      have used : ρ ∈ entryReadIds nodes W heap ps w T a := by
        refine Finset.mem_filter.mpr ⟨id, z, mem, n, hn, σ, met, ?_, τ, done, route⟩
        rwa [QueryWorld.recOf_eq inv.world.rep.table.2.1 fin]
      obtain ⟨len, t, deeper, inner, rfl, -, -⟩ := route
      have root : RootAt (Place.path ρ) len := by
        rcases inner with ⟨zero, -⟩ | ⟨hr, -⟩
        · omega
        · exact hr
      have parts := (qRun_raw_root_bounds hS hT he inv.world.run asked root).2
      rw [List.length_take_of_le root.le_length] at parts
      refine Finset.mem_biUnion.mpr ⟨ρ, used, ?_⟩
      simp only [slots, dite_eq_left existsTarget, innermost_unique (innermost_innerOf _) inner]
      refine Finset.mem_image.mpr ⟨(a.base n).length + i, Finset.mem_range.mpr ?_, ?_⟩
      · have idx := (Finset.mem_Ico.mp hi).2
        simp only [List.length_take] at idx
        omega
      · dsimp only at dst ⊢
        rw [← dst, ← List.drop_take, List.drop_drop]
    · simp [classEdge.2.2.2.1] at isEntry
  · apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro ρ _
    unfold slots
    split
    · exact Finset.card_image_le.trans (Finset.card_range _).le
    · simp

/-- For a met given place the innermost root fixes where its own key starts.
All visits to that place therefore end in the same string, across source nodes. -/
theorem given_own_key_eq
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    (sem : ClosedSem (c.widening A L) a e.place kind)
    {g h : AGiven} (hg : g ∈ a.givens) (hh : h ∈ a.givens) (place : g.place = h.place) :
    ownKey g = ownKey h := by
  obtain ⟨tm, et, core⟩ := sem
  obtain ⟨Φ, l, fb, pg, mg, -, lg, -, -, pathG, -⟩ := (core.givens g).mp hg
  obtain ⟨Ψ, m, fb', ph, mh, -, lh, -, -, pathH, -⟩ := (core.givens h).mp hh
  have eq := pg.symm.trans (place.trans ph)
  cases eq
  have baseLen := innermost_unique (inv.met g.node g.place (core.graph.2.2 g hg) mg).2.2.1
    (place.symm ▸ (inv.met h.node h.place (core.graph.2.2 h hh) mh).2.2.1)
  have tail := congrArg (List.drop (a.base g.node).length) (pathG.symm.trans pathH)
  rw [List.drop_left, baseLen, List.drop_left] at tail
  simp [ownKey, tail, lg, lh]

/-- Every distinct given place needs at most one copy of each proper suffix
before the common end. First edges from the different contexts are separate. -/
noncomputable def memberSuffixes (gs : List AGiven) : Finset Key :=
  gs.toFinset.biUnion fun g =>
    (Finset.Ico 1 (ownKey g).length).image (fun i => (ownKey g).drop i)

theorem member_suffixes_of_length
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    (sem : ClosedSem (c.widening A L) a e.place kind) (select : AGiven → Bool) {K : Nat}
    (lengths : ∀ g ∈ a.givens.filter select, g.inst.length ≤ K) :
    (memberSuffixes (a.givens.filter select)).card ≤
      ((a.givens.filter select).map AGiven.place).toFinset.card * K := by
  let gs := a.givens.filter select
  let slots (π : Place) : Finset Key :=
    if h : ∃ g ∈ gs, g.place = π then
      (Finset.Ico 1 (ownKey h.choose).length).image (fun i => (ownKey h.choose).drop i)
    else ∅
  apply LE.le.trans (b := ((gs.map AGiven.place).toFinset.biUnion slots).card)
  · apply Finset.card_le_card
    intro k hk
    obtain ⟨g, hg, index⟩ := Finset.mem_biUnion.mp hk
    have mem : g ∈ gs := List.mem_toFinset.mp hg
    have ex : ∃ x ∈ gs, x.place = g.place := ⟨g, mem, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨g.place, List.mem_toFinset.mpr (List.mem_map_of_mem mem), ?_⟩
    unfold slots
    rw [dite_eq_left ex, given_own_key_eq inv sem (List.mem_filter.mp ex.choose_spec.1).1
      (List.mem_filter.mp mem).1 ex.choose_spec.2]
    exact index
  · apply Finset.card_biUnion_le_card_mul
    intro π _
    unfold slots
    split
    · rename_i h
      have len := lengths _ h.choose_spec.1
      refine Finset.card_image_le.trans ?_
      simp only [Nat.card_Ico, ownKey, List.length_append, List.length_singleton]
      omega
    · simp

theorem terminal_member_suffixes (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    (sem : ClosedSem (c.widening A L) a e.place kind) (select : AGiven → Bool) :
    (memberSuffixes (a.givens.filter select)).card ≤
      ((a.givens.filter select).map AGiven.place).toFinset.card * Kq c.prog A L.rows := by
  exact member_suffixes_of_length inv sem select (fun g hg =>
    terminal_given_length hS hT he inv sem (List.mem_filter.mp hg).1)

/-- The selected member places come from the planner's canonical place budget. -/
theorem terminal_member_places (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    (sem : ClosedSem (c.widening A L) a e.place kind) (select : AGiven → Bool) :
    ((a.givens.filter select).map AGiven.place).toFinset.card ≤ Dc c.prog A L.rows := by
  apply visitOrigin_card hS hT he inv.world.run
  intro π hm
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have mem := (List.mem_filter.mp hg).1
  obtain ⟨tm, et, core⟩ := sem
  obtain ⟨Φ, l, fb, pg, met, -⟩ := (core.givens g).mp mem
  exact inv.sources g.node g.place (core.graph.2.2 g mem) met

theorem terminal_member_suffixes_le_Dc (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    (sem : ClosedSem (c.widening A L) a e.place kind) (select : AGiven → Bool) :
    (memberSuffixes (a.givens.filter select)).card ≤ Dc c.prog A L.rows * Kq c.prog A L.rows := by
  exact (terminal_member_suffixes hS hT he inv sem select).trans
    (Nat.mul_le_mul_right _ (terminal_member_places hS hT he inv sem select))

/-- In a represented builder, count the actual nodes realizing the terminal entry and
member suffixes. The common member end is a single destination for the whole selection. -/
theorem terminal_interned_nonclass_suffixes (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    (sem : ClosedSem (c.widening A L) a e.place kind) (select : AGiven → Bool)
    {b : eval.query.graph.GraphBuilder} {B : Built} (rep : BuilderRep b B) (endNode : Nat) :
    (internedSuffixNodes b ((entrySuffixes a) ∪
      (memberSuffixes (a.givens.filter select)).image (fun k => (k, endNode)))).card ≤
      (∑ ρ ∈ entryReadIds nodes W heap ps (c.widening A L) T a,
        min (innerOf (Place.path ρ)) (Kd c.prog (rhoMax c.prog A L.rows))) +
      ((a.givens.filter select).map AGiven.place).toFinset.card * Kq c.prog A L.rows := by
  exact (internedSuffixNodes_card rep _).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (terminal_entry_suffixes hS hT he inv)
      (Finset.card_image_le.trans (terminal_member_suffixes hS hT he inv sem select))))

/-- A pattern in a chain catalogue is a proper suffix of the supplied label. -/
theorem mem_chain_slots {k : Key} {z : Nat} {q : List SegPat × Nat}
    (mem : q ∈ suffixSlots z (k.map SegPat.ofSegment).tail) :
    ∃ i ∈ Finset.Ico 1 k.length, q = ((k.drop i).map SegPat.ofSegment, z) := by
  have full (ps : Key) (m : q ∈ suffixSlots z (ps.map SegPat.ofSegment)) :
      ∃ j < ps.length, q = ((ps.drop j).map SegPat.ofSegment, z) := by
    induction ps with
    | nil => simp [suffixSlots] at m
    | cons p ps ih =>
      rcases Finset.mem_insert.mp m with rfl | rest
      · exact ⟨0, by simp, rfl⟩
      · obtain ⟨j, hj, eq⟩ := ih rest
        exact ⟨j + 1, by simpa using hj, eq⟩
  cases k with
  | nil => simp [suffixSlots] at mem
  | cons p ps =>
    obtain ⟨j, hj, eq⟩ := full ps mem
    exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by simpa using hj⟩, eq⟩

/-- Suffixes of all context and member runs, including their destinations.
Only class labels are charged by their full lengths. -/
theorem terminal_run_slots (a : AClosed) (gs : List AGiven) (E : Nat) :
    (runSlots (edgeRuns a ++ givenRuns E gs)).card ≤
      partsOf (a.edges.filter fun z => (a.entry z.2.2).isNone) +
      (entrySuffixes a).card + (memberSuffixes gs).card := by
  classical
  let classes := a.edges.filter fun z => (a.entry z.2.2).isNone
  let cls := runSlots (classes.map chainRun)
  let entries := (entrySuffixes a).image (fun p => (p.1.map SegPat.ofSegment, p.2))
  let members := (memberSuffixes gs).image (fun p => (p.map SegPat.ofSegment, E))
  have incl : runSlots (edgeRuns a ++ givenRuns E gs) ⊆ cls ∪ entries ∪ members := by
    intro q h
    obtain ⟨r, hr, slot⟩ := mem_runSlots.mp h
    rcases List.mem_append.mp hr with edge | member
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp edge
      refine Finset.mem_union_left _ ?_
      cases h : a.entry z.2.2 with
      | none =>
        apply Finset.mem_union_left
        exact mem_runSlots.mpr ⟨_, List.mem_map_of_mem (a := z) (List.mem_filter.mpr ⟨hz, by simp [h]⟩), slot⟩
      | some dest =>
        have isEntry : (a.entry z.2.2).isSome = true := by rw [h]; rfl
        obtain ⟨i, hi, rfl⟩ := mem_chain_slots slot
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(z.2.1.drop i, z.2.2), ?_, rfl⟩)
        exact Finset.mem_biUnion.mpr ⟨z, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hz, isEntry⟩),
          Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp member
      obtain ⟨i, hi, rfl⟩ := mem_chain_slots slot
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(ownKey g).drop i, ?_, rfl⟩)
      exact Finset.mem_biUnion.mpr ⟨g, List.mem_toFinset.mpr hg, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
  have classBound (es : List (Nat × Key × Nat)) :
      (runSlots (es.map chainRun)).card ≤ partsOf es := by
    induction es with
    | nil => simp [runSlots, partsOf]
    | cons z zs ih =>
      have u := Finset.card_union_le (suffixSlots z.2.2 (z.2.1.map SegPat.ofSegment).tail) (runSlots (zs.map chainRun))
      have c := suffixSlots_card_le (z.2.1.map SegPat.ofSegment).tail z.2.2
      simp only [List.length_tail, List.length_map] at c
      simp only [List.map_cons, runSlots, chainRun, partsOf, List.sum_cons] at ih ⊢
      omega
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add ((Finset.card_union_le ..).trans (Nat.add_le_add (classBound _) Finset.card_image_le))
      Finset.card_image_le))

end Lemma.Link.QueryTop
