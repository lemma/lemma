module
public import Proofs.Query.RoomLedgerCloseRoom
public import Proofs.Query.RoomLedgerCloseCanon
public import Proofs.Query.RoomCountCntEdges
public import Proofs.Query.RoomLedgerWalkGlobEdges
public import Proofs.Query.RoomCountRenGlob

/-! Count the distinct insertions made by the two closure machines. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Closure Lemma.Link.QueryClose
  Lemma.Link.QueryWorld Lemma.Link.QueryMust Lemma.Link.RoomLedger Lemma.Link.RoomCount
  Lemma.Link.RoomCount.CntS

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
  {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
  {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
  {M : eval.query.machine.Machine} {a : AClosed} {kind : ClosureKind}

/-- The original child root determines both class nodes and the stored route label. -/
theorem classInsertion_inj (hS : Setup c A L)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    {x y : Nat × Key × Nat} (hx : ClassInsertion (c.widening A L) T a x)
    (hy : ClassInsertion (c.widening A L) T a y)
    (same : a.base x.1 ++ x.2.1 = a.base y.1 ++ y.2.1) : x = y := by
  let w := c.widening A L
  let key (z : Nat × Key × Nat) := (a.base z.1, z.2.1, a.base z.2.2)
  have E := env_widening hS
  obtain ⟨xf, xt, xfe, xte, xwf, xfirst, -⟩ := hx
  obtain ⟨yf, yt, yfe, yte, ywf, yfirst, -⟩ := hy
  let ks := [key x] ++ [key y]
  have wf : EdgesWf w ks := ⟨fun f p t hm => (List.mem_append.mp hm).elim
    (xwf.1 f p t) (ywf.1 f p t), fun k hm => (List.mem_append.mp hm).elim (xwf.2 k) (ywf.2 k)⟩
  have first : EdgesFirstMet w T ks := fun f p t hm =>
    (List.mem_append.mp hm).elim (xfirst f p t) (yfirst f p t)
  have eq := edge_inj E wf first (e := key x) (e₂ := key y) (by simp [ks]) (by simp [ks]) same
  obtain ⟨fromEq, pathEq, toEq⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  have zero {n} (hn : n < a.nodes) : a.base n = [] ↔ n = 0 :=
    ⟨fun h => Classical.byContradiction fun ne => inv.nodeBases.2 n ne hn h,
      fun h => h ▸ inv.nodeBases.1⟩
  have unique {i j} (hi : i < a.nodes) (hj : j < a.nodes)
      (base : a.base i = a.base j) (entry : a.entry i = a.entry j) : i = j :=
    node_eq inv.mach inv.world.wf inv.world.rep.table.2.1 hi hj base entry
      (by rw [← zero hi, ← zero hj, base])
  exact Prod.ext (unique xf yf fromEq (xfe.trans yfe.symm))
    (Prod.ext pathEq (unique xt yt toEq (xte.trans yte.symm)))

/-- Class edges from every visit in the pass share one reached-root budget.
Equal raw roots fix both class nodes and the label, even across different walks. -/
theorem close_class_edges (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a) :
    ∃ cls : Finset (Nat × Key × Nat), cls.card ≤ Sw c.prog A L.rows ∧
      ∀ z ∈ a.edges, ClassInsertion (c.widening A L) T a z → z ∈ cls := by
  classical
  let w := c.widening A L
  let cls := a.edges.toFinset.filter (ClassInsertion w T a)
  have ins {z} (hz : z ∈ cls) := (Finset.mem_filter.mp hz).2
  have E := env_widening hS
  have roots := walkChoice_rootsQ E hS.intake.2.2 T
  have bound := roots_card_le E (run_query hS hT he inv.world.run).2.1 hS.intake.2.2 roots.1 roots.2.1
  refine ⟨cls, LE.le.trans ?_ bound, fun z hz h => Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hz, h⟩⟩
  apply Finset.card_le_card_of_injOn (fun z => a.base z.1 ++ z.2.1)
  · intro z hz
    obtain ⟨-, -, -, -, -, -, d, l, root⟩ := ins hz
    exact globalRoot_mem_walkXr E hS.intake.2.2 (fun _ _ h => h) root
  · intro x hx y hy same
    exact classInsertion_inj hS inv (ins hx) (ins hy) same

open Classical Lemma.Ir.BoundProof Lemma.Ir.Ren

/-- Only reads on a different instance path can enter a deeper root. -/
noncomputable def routeReads (nodes : List ir.program.Node) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (σ : Place) : List Place :=
  ((QueryWorld.recOf nodes W heap ps σ).reads).filter fun ρ => Place.path ρ ≠ Place.path σ

/-- Index the actual route insertions by the corresponding finished record, omitting
same-path reads. Equal indices at one node determine equal edges even across visits. -/
theorem close_edge_origin (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a) :
    ∃ cls : Finset (Nat × Key × Nat), cls.card ≤ Sw c.prog A L.rows ∧
      ∃ er, EdgeOrigin a (fun σ => (routeReads nodes W heap ps σ).length) er cls (0, [], 0) := by
  obtain ⟨cls, card, classes⟩ := close_class_edges hS hT he inv
  let R (n : Nat) (σ : Place) (i : Nat) (z : Nat × Key × Nat) :=
    ∃ ρ τ, (routeReads nodes W heap ps σ)[i]? = some ρ ∧ Done (c.widening A L) T ρ τ ∧
      RouteEdge a n ρ τ z
  let er n σ i := if h : ∃ z, R n σ i z then h.choose else (0, [], 0)
  refine ⟨cls, card, er, fun z hz => ?_⟩
  rcases inv.inserted z hz with ⟨n, σ, ar, ρ, τ, hn, met, fin, read, done, route⟩ | classEdge
  · have ne : Place.path ρ ≠ Place.path σ := by
      intro eq
      obtain ⟨len, t, lt, root, -⟩ := route
      have same := innermost_unique (eq ▸ (show Innermost (Place.path ρ) len from root))
        (inv.met n σ hn met).2.2.1
      omega
    have mem : ρ ∈ routeReads nodes W heap ps σ := by
      simp only [routeReads, List.mem_filter, decide_eq_true_eq, QueryWorld.recOf_eq inv.world.rep.table.2.1 fin]
      exact ⟨read, ne⟩
    obtain ⟨i, hi, val⟩ := List.getElem_of_mem mem
    have get := List.getElem?_eq_some_iff.mpr ⟨hi, val⟩
    have witness : ∃ z, R n σ i z := ⟨z, ρ, τ, get, done, route⟩
    refine Or.inl ⟨n, σ, i, hn, met, hi, ?_⟩
    simp only [er, dite_eq_left witness]
    obtain ⟨ρ', τ', get', done', route'⟩ := witness.choose_spec
    cases Option.some.inj (get.symm.trans get')
    exact routeEdge_unique inv.mach inv.world.wf inv.world.rep.table.2.1 inv.nodeBases inv.eb
      done done' route route'
  · exact Or.inr (Or.inl (classes z hz classEdge))

theorem routeReads_size {w : World} {wid : Bool} (rep : WorldRep nodes heap W w wid ps T)
    {σ : Place} (h : σ.expr.IsSizeOf) : routeReads nodes W heap ps σ = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro ρ mem
  obtain ⟨read, ne⟩ := List.mem_filter.mp mem
  rcases recOf_cases rep σ with empty | exactRec
  · rw [empty] at read
    cases read
  · obtain ⟨Φ, x⟩ := σ
    obtain ⟨m, u, rfl⟩ : ∃ m u, x = .sizeOf m u := by
      cases x <;> first | exact ⟨_, _, rfl⟩ | cases h
    obtain ⟨Ψ, m', u', D, row, eq, -, -, rfl⟩ := sizeOf_reads (exactRec.readsOwn ρ read)
    exact (decide_eq_true_eq.mp ne) (congrArg Place.path eq).symm

/-- It suffices to amortize the finished-record reads at each ordinary occurrence over
the distinct met places of this machine. Size records need no route slot. -/
theorem close_edges_of_occurrence_reads (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    (charge : ∀ d (D : Definition), c.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d,
      ∀ x ∈ (rootNodes (gMemo (c.widening A L) A) (instS (c.widening A L) A (closeMet a) d)
          (c.prog.framesOf A L.rows d) ro).zip (rootOccs c.prog A L.rows d ro),
        (x.1.2.2.2.2.toList.map fun Φ =>
          ∑ σ ∈ (closeMet a).filter (fun σ => liftP σ = ⟨Φ, x.1.1⟩),
            (routeReads nodes W heap ps σ).length).sum ≤ Cm * x.2.rr c.prog A L.rows) :
    M.out.edges.val.length ≤ edgesC c.prog A L.rows := by
  classical
  obtain ⟨cls, card, er, origin⟩ := close_edge_origin hS hT he inv
  obtain ⟨ents, bound, entries⟩ := closeInvL_entries hS hT he inv
  let ent (k : Key) := if k = [] then ∅ else ents k
  obtain ⟨total, region⟩ := edge_read_sums hS hT he (run_query hS hT he inv.world.run).2.1
    (fun _ _ h => h) (fun _ hm => closeMet_canon hS hT he inv hm)
    (fun σ => (routeReads nodes W heap ps σ).length) (fun σ _ h => by rw [routeReads_size inv.world.rep h]; rfl) charge
  apply edges_le_edgesC inv.mach inv.world.wf inv.world.rep.table.2.1
    (fun n σ hn hm => ⟨closeMet_mem.mpr ⟨n, hn, hm⟩, (inv.met n σ hn hm).2.2⟩)
    ent _ (by simp [ent]) _ inv.nodeBases _ total region er cls card _ origin inv.mach.edgesNd
  · intro k
    by_cases h : k = [] <;> simp [ent, h, bound]
  · intro n σ hn he
    have ne : a.base n ≠ [] := fun h => (inv.eb n σ hn he).2.1 (by simp [h])
    simpa [ent, ne] using entries n σ hn he

end Lemma.Link.QueryTop
