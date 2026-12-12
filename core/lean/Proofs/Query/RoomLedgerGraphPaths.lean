module
public import Proofs.Query.RoomLedgerCloseReadCharge
public import Proofs.Query.RoomLedgerEntryReads
public import Proofs.Query.RustGraphNeeded

/-! The segment counts of original class edges, finished-record routes and member keys. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.Closure
  Lemma.Link.QueryWorld Lemma.Link.QueryClose Lemma.Link.QueryMust Lemma.Link.QueryGraph
  Lemma.Link.RoomLedger Lemma.Link.RoomCount

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
  {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
  {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
  {M : eval.query.machine.Machine} {a : AClosed} {kind : ClosureKind}

/-- All stored edges going to class nodes, counted with their full label lengths.
The original child root identifies its unique class edge throughout the pass.
Pairing it with the segment index retains every occurrence, even equal segments. -/
theorem terminal_class_parts (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a) :
    partsOf (a.edges.filter fun z => (a.entry z.2.2).isNone) ≤ Hpath c.prog A L.rows := by
  let w := c.widening A L
  let edges := a.edges.filter fun z => (a.entry z.2.2).isNone
  let X := walkXr w A c.req L.rows T
  let root (z : Nat × Key × Nat) := a.base z.1 ++ z.2.1
  let slots (R : Key) := (Finset.range R.length).image (fun i => (R, i))
  have ins {z} (hz : z ∈ edges.toFinset) : ClassInsertion w T a z := by
    obtain ⟨mem, noEntry⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
    rcases inv.inserted z mem with ⟨n, σ, ar, ρ, τ, -, -, -, -, -, k, t, -, -, rfl, -, entry⟩ | h
    · simp [entry] at noEntry
    · exact h
  have E := env_widening hS
  have roots := walkChoice_rootsQ E hS.intake.2.2 T
  have bound : (X.biUnion slots).card ≤ Hpath c.prog A L.rows := by
    convert card_biUnion_roots E (run_query hS hT he inv.world.run).2.1 hS.intake.2.2 roots.1 slots
      (fun d => 3 * Kd c.prog (rho c.prog A L.rows d) + 4) (by
      intro R hm
      obtain ⟨q, l, shape, -⟩ := roots.1 R hm
      obtain ⟨d, site, lt, -, len, -⟩ := sited_root_len E (roots.2.1 R hm) ⟨q, l, shape⟩ (roots.2.2.1 R hm)
      refine ⟨d, site, lt, Finset.card_image_le.trans ?_⟩
      rw [Finset.card_range]
      change R.length ≤ Kd c.prog (rho c.prog A L.rows d) at len
      omega) using 1
    · congr 1
      ext x
      simp only [X, w, Finset.mem_biUnion]
    · rfl
  let S := edges.toFinset.sigma fun z => Finset.range z.2.1.length
  have count : partsOf edges = S.card := by
    simp only [S, Finset.card_sigma, Finset.card_range]
    exact (List.sum_toFinset _ (inv.mach.edgesNd.filter _)).symm
  rw [show partsOf _ = partsOf edges from rfl, count]
  refine LE.le.trans ?_ bound
  apply Finset.card_le_card_of_injOn (fun (zi : (z : Nat × Key × Nat) × Nat) => (root zi.1, zi.2))
  · rintro ⟨z,i⟩ hm
    obtain ⟨hz, hi⟩ := Finset.mem_sigma.mp hm
    obtain ⟨-, -, -, -, -, -, d, l, origin⟩ := ins hz
    refine Finset.mem_biUnion.mpr ⟨root z, globalRoot_mem_walkXr E hS.intake.2.2 (fun _ _ h => h) origin,
      Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr ?_, rfl⟩⟩
    have : i < z.2.1.length := Finset.mem_range.mp hi
    simp only [root, List.length_append]
    omega
  · rintro ⟨z,i⟩ hz ⟨v,j⟩ hv eq
    obtain ⟨rootEq, rfl⟩ := Prod.mk.inj eq
    obtain rfl := classInsertion_inj hS inv (ins (Finset.mem_sigma.mp hz).1)
      (ins (Finset.mem_sigma.mp hv).1) rootEq
    rfl

/-- Only routes to entry nodes and member instances require a further joint bound.
The route slice ends at the original read's innermost root, before renaming. -/
noncomputable def entryPathParts (P : Program) (A : Annotations) (N : Nat) (a : AClosed) (gs : List AGiven) : Nat :=
  (a.edges.filter fun z => (a.entry z.2.2).isSome).length * Kd P (rhoMax P A N) +
  gs.length * Kq P A N

theorem terminal_given_length (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    (sem : ClosedSem (c.widening A L) a e.place kind) {g : AGiven} (hg : g ∈ a.givens) :
    g.inst.length ≤ Kq c.prog A L.rows := by
  obtain ⟨tm, et, core⟩ := sem
  obtain ⟨Φ, l, fb, atPlace, mem, -, -, -, -, path, -⟩ := (core.givens g).mp hg
  have current := (closeMet_canon hS hT he inv
    (closeMet_mem.mpr ⟨g.node, core.graph.2.2 g hg, mem⟩)).1
  have choice := (run_query hS hT he inv.world.run).2.1
  have len := (ids_kb_query hS hT he choice (fun _ _ h => h) current).2.2
  rw [atPlace] at len
  simp only [path, List.length_append] at len
  omega

theorem terminal_path_parts (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es)
    (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
    (sem : ClosedSem (c.widening A L) a e.place kind) {gs : List AGiven} (sub : gs ⊆ a.givens) :
    edgeParts a + (gs.map fun g => g.inst.length).sum ≤
      Hpath c.prog A L.rows + entryPathParts c.prog A L.rows a gs := by
  let entries := a.edges.filter fun z => (a.entry z.2.2).isSome
  have classBound := terminal_class_parts hS hT he inv
  have routes := QueryClose.sum_map_le entries (fun z => z.2.1.length) (Kd c.prog (rhoMax c.prog A L.rows)) (by
    intro z hz
    obtain ⟨mem, isEntry⟩ := List.mem_filter.mp hz
    rcases inv.inserted z mem with ⟨n, σ, ar, ρ, τ, hn, met, fin, read, -, len, t, deeper, inner, rfl, -, -⟩ | cls
    · obtain ⟨pre, ha, hd⟩ := (inv.met n σ hn met).1
      have asked := read_asked ha hd (Record.mayReadOwn_mayRead ((finRec_exact inv.world.rep fin).readsOwn ρ read))
      rcases inner with ⟨zero, -⟩ | ⟨root, -⟩
      · omega
      · have maxLen := (qRun_raw_root_bounds hS hT he inv.world.run asked root).2
        rw [List.length_take_of_le root.le_length] at maxLen
        simp only [List.length_take]
        omega
    · simp [cls.2.2.2.1] at isEntry)
  have own := QueryClose.sum_map_le gs (fun g => g.inst.length) (Kq c.prog A L.rows) (by
    intro g hg
    exact terminal_given_length hS hT he inv sem (sub hg))
  have split : edgeParts a = partsOf entries + partsOf (a.edges.filter fun z => (a.entry z.2.2).isNone) := by
    unfold entries edgeParts partsOf
    induction a.edges with
    | nil => simp
    | cons z zs ih =>
      cases h : a.entry z.2.2 <;> simp [h, ih, Nat.add_left_comm, Nat.add_assoc]
  unfold entryPathParts
  change _ ≤ _ + (entries.length * _ + _)
  change partsOf entries ≤ _ at routes
  omega

end Lemma.Link.QueryTop
