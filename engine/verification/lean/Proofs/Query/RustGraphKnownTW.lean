module
public import Proofs.Query.RustGraphKnownKnown

/-! Part C6b of goal 5: the bound `TW` of a site walk by a Lean size, and `known_graph` refines
`Known` with a room of Lean sizes only (`known_graph_closed`).

The entries of the table of applications (`application_of`) are exactly the pairs of a definition
and a name of an application in it (`app_entries_eq`): an entry is an application of the program
(`ApplicationsRep`, `application_of_first`), every application has an entry (`app_entry_any`), and
no two entries have one key. So `TW` is `TWL` of the program and annotations of the world
(`tw_eq`). Only distinct open members whose walks lead to a unit enter `givenBudget`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable
  Lemma.Link.QueryGraph Lemma.Link.RoomUnit Lemma.Link.QueryClose

/-! ## The applications of a program -/

/-- The name of an expression that is an application. -/
def appName? : Expr → Option Nat
  | .apply _ n _ => some n
  | _ => none

/-- The names of the applications in a definition, each once: those of the expressions outside
the bodies of the roots of the definition (`Program.applicationsAt`). -/
noncomputable def appNames (P : Program) (A : Annotations) (d : Nat) : List Nat :=
  match P.definitions[d]? with
  | none => []
  | some D => ((D.rootsOf A d).flatMap fun r => r.2.1.outside.filterMap appName?).dedup

/-- The pairs of a definition and a name with an application in it. -/
noncomputable def appCount (P : Program) (A : Annotations) : Nat :=
  ((List.range P.definitions.length).map fun d => (appNames P A d).length).sum

theorem mem_appNames {P : Program} {A : Annotations} {d n : Nat} :
    n ∈ appNames P A d ↔ P.application A d n ≠ none := by
  unfold appNames Program.application
  rw [ne_eq, List.head?_eq_none_iff, ← ne_eq]
  constructor
  · intro h
    cases hD : P.definitions[d]? with
    | none => rw [hD] at h; simp at h
    | some D =>
      rw [hD] at h
      obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp (List.mem_dedup.mp h)
      obtain ⟨x, hxo, hxn⟩ := List.mem_filterMap.mp hx
      cases x with
      | apply f n' args =>
        simp only [appName?, Option.some.injEq] at hxn
        subst hxn
        exact List.ne_nil_of_mem (a := (r.1, .apply f n' args))
          (Program.mem_applicationsAt_outside.mpr ⟨D, hD, r, hr, rfl, hxo, f, args, rfl⟩)
      | _ => simp [appName?] at hxn
  · intro hne
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨D, hD, r, hr, -, hxo, f, args, hxe⟩ := Program.mem_applicationsAt_outside.mp hx
    rw [hD]
    refine List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨r, hr, List.mem_filterMap.mpr
      ⟨x.2, hxo, ?_⟩⟩)
    rw [hxe]; rfl

/-- The pairs of a definition and a name with an application in it, as a list without repeats. -/
noncomputable def appPairs (P : Program) (A : Annotations) : List (Nat × Nat) :=
  (List.range P.definitions.length).flatMap fun d => (appNames P A d).map fun n => (d, n)

theorem appPairs_length (P : Program) (A : Annotations) :
    (appPairs P A).length = appCount P A := by
  unfold appPairs appCount
  rw [List.length_flatMap]
  simp

theorem appPairs_nodup (P : Program) (A : Annotations) : (appPairs P A).Nodup := by
  unfold appPairs
  refine List.nodup_flatMap.mpr ⟨fun d _ => ?_, ?_⟩
  · unfold appNames
    split
    · simp
    · exact (List.nodup_dedup _).map fun a b h => by simpa using h
  · refine (List.nodup_range).pairwise_of_forall_ne fun d _ d' _ hne => ?_
    intro p hp hp'
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hp
    obtain ⟨n', -, h⟩ := List.mem_map.mp hp'
    exact hne (congrArg Prod.fst h).symm

theorem mem_appPairs {P : Program} {A : Annotations} {d n : Nat} :
    (d, n) ∈ appPairs P A ↔ P.application A d n ≠ none := by
  unfold appPairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨d', -, n', hn', rfl, rfl⟩
    exact mem_appNames.mp hn'
  · intro h
    refine ⟨d, ?_, n, mem_appNames.mpr h, rfl, rfl⟩
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨⟨D, hD⟩, -⟩ := Program.application_apply (P := P) (A := A) hx
    exact (List.getElem?_eq_some_iff.mp hD).1

/-- **The entries of the table of applications are the pairs of a definition and a name with an
application in it** (for any annotations: the search reads the expressions only). -/
theorem app_entries_eq {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {t : eval.context.Tables} {P : Program} (A : Annotations) (hprog : ProgramRep rp P)
    (hT : TablesRep rp ra t) (hb : TableSpec.PartsBelow rp.exprs.nodes.val) :
    t.application_of.entries.val.length = appCount P A := by
  have h := hT.2.2.2.2.1
  set es := t.application_of.entries.val
  have hc0 : ∀ e ∈ es, e.key.2.2.val = 0 := by
    intro e he
    obtain ⟨k, hk⟩ := QueryWorld.keyGet_of_mem he
    have := h.2 e.key.1.val e.key.2.1.val e.key.2.2.val
    rw [hk] at this
    exact this.1
  let f : eval.table.KeyEntry → Nat × Nat := fun e => (e.key.1.val, e.key.2.1.val)
  have hmap : es.map (fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)) =
      (es.map f).map (fun p => (p.1, p.2, 0)) := by
    rw [List.map_map]
    refine List.map_congr_left fun e he => ?_
    simp [f, hc0 e he]
  have hnd : (es.map f).Nodup := by
    have := h.1.1
    rw [hmap] at this
    exact this.of_map _
  have hperm : (es.map f).Perm (appPairs P A) := by
    refine (List.perm_ext_iff_of_nodup hnd (appPairs_nodup P A)).mpr fun p => ?_
    obtain ⟨d, n⟩ := p
    rw [mem_appPairs]
    constructor
    · intro hp
      obtain ⟨e, he, hfe⟩ := List.mem_map.mp hp
      simp only [f, Prod.mk.injEq] at hfe
      obtain ⟨rfl, rfl⟩ := hfe
      obtain ⟨k, hk⟩ := QueryWorld.keyGet_of_mem he
      have hA := h.2 e.key.1.val e.key.2.1.val e.key.2.2.val
      rw [hk] at hA
      obtain ⟨-, D, a, i, r, hD, -, hr, -, hfrom, hne, hfind⟩ := hA
      have h1 := Encode.forall₂_getElem?' hprog.1 e.key.1.val
      rw [hD] at h1
      cases hP : P.definitions[e.key.1.val]? with
      | none => rw [hP] at h1; simp at h1
      | some Dl =>
        rw [hP] at h1
        obtain ⟨X, -, happ⟩ := Encode.application_of_first (A := A) hb h1 hP hr hne hfind
        rw [happ]; simp
    · intro hp
      obtain ⟨⟨l, x⟩, hx⟩ := Option.ne_none_iff_exists'.mp hp
      obtain ⟨e, he, h1, h2⟩ := app_entry_any (A := A) hprog hT d n l x hx
      exact List.mem_map.mpr ⟨e, he, by simp [f, h1, h2]⟩
  rw [← appPairs_length, ← hperm.length_eq, List.length_map]

/-! ## The bound of a site walk -/

/-- The steps of a site walk, as a Lean size: the possible row depths on paths to units, times the pairs of a
definition and a name with an application in it and the members of the definitions. -/
noncomputable def TWL (P : Program) (A : Annotations) (Lr : Nat) : Nat :=
  (min Lr (Room.rhoU P A Lr) + 1) * (appCount P A + memBefore P P.definitions.length)

section Env

variable {nodes : List ir.program.Node} {W : eval.query.world.World} {w : World} {L : Limits}
  {heap : eval.heap.Heap} {ps : List Place}

/-- **`TW` is `TWL`** of the program and the annotations of the world. -/
theorem tw_eq (hC : CEnv nodes W w L heap ps) :
    TW W w.ctx L.rows = TWL w.ctx.prog w.ctx.ann L.rows := by
  unfold TW TWL
  rw [app_entries_eq w.ctx.ann hC.wc.agree.prog hC.wc.agree.tables
    (Encode.partsBelow_of_wf hC.wh.wfProg.1)]

end Env

/-! ## `known_graph` refines `Known` -/

section Known

variable {nodes : List ir.program.Node} {W : eval.query.world.World} {L : Limits}
  {heap : eval.heap.Heap} {ps : List Place} {cl : eval.query.machine.Closed} {a : AClosed}

/-- **`known_graph` refines `Known`** (C6b): from the closure `Reaches` of the place of an entry of
an answer that `ClosedRep` relates to `a` (`ClosedSem`, what `close` establishes), the graph that
`known_graph` builds spells exactly the keys that `Known` gives for the place. The room is of Lean
sizes: the context and member suffixes, first edges and distinct walked members (`givenBudget`), the parts of the keys the request supplies
(`reqParts`), and the distinct supplied paths used for row chains. The given keys are already held in the heap. -/
theorem known_graph_closed_build {c : Ctx} {A : Annotations} {es : List Entry} {e : Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hcl : ClosedSem (c.widening A L) a e.place .reaches)
    (hC : CEnv nodes W (c.widening A L) L heap ps) (held : OwnKeysHeld heap a)
    (hrep : ClosedRep W.ctx.request.values.val heap ps cl a)
    (hlab : ∀ g ∈ a.givens, g.label < nameLimit)
    (hroom : a.nodes + runCharge (edgeRuns a) + 1 + givenBudget allSel c (TWL c.prog c.ann L.rows) a.givens + rowBudget c L a + reqParts c.req + 6 ≤
      Usize.max)
    (hheap : heap.cells.val.length <
      Usize.max) :
    eval.query.graph.known_graph W heap cl ⦃ r =>
      (∃ spelled mid start av ctx kt fallback walked raw,
        KnownBuild nodes W (c.widening A L) L heap cl a r.1 r.2.2 spelled mid start av ctx kt fallback walked raw) ∧
      r.2.1 = W ∧ HeapExtends heap r.2.2 ∧ WfHeap nodes r.2.2 ∧
      r.2.2.cells.val.length ≤ heap.cells.val.length ∧
      (decodeGraph r.1).size ≤ knownSize c L (TWL c.prog c.ann L.rows) a ∧
      GraphWf r.1 ∧ ∀ k, (decodeGraph r.1).Spells k ↔ Known c A L e.place k ⦄ := by
  have hK := closed_known hS hT he hcl
  obtain ⟨time, etime, hc⟩ := hcl
  obtain ⟨hgd, hgc⟩ := givens_ok hc
  have steps := tw_eq hC
  refine spec_mono (known_graph_spec_build hC held hrep hc.graph hc.kindEq (closed_edge0 hc) hlab hgd hgc
    (by rw [steps]; exact hroom) hheap) ?_
  rintro r ⟨built,h1, h2, h3, h4, size, h5, h6⟩
  rw [steps] at size
  exact ⟨built,h1, h2, h3, h4, size, h5, fun k => (h6 k).trans (hK k).symm⟩

theorem known_graph_closed {c : Ctx} {A : Annotations} {es : List Entry} {e : Entry}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hcl : ClosedSem (c.widening A L) a e.place .reaches)
    (hC : CEnv nodes W (c.widening A L) L heap ps) (held : OwnKeysHeld heap a)
    (hrep : ClosedRep W.ctx.request.values.val heap ps cl a)
    (hlab : ∀ g ∈ a.givens, g.label < nameLimit)
    (hroom : a.nodes + runCharge (edgeRuns a) + 1 + givenBudget allSel c (TWL c.prog c.ann L.rows) a.givens + rowBudget c L a + reqParts c.req + 6 ≤
      Usize.max)
    (hheap : heap.cells.val.length <
      Usize.max) :
    eval.query.graph.known_graph W heap cl ⦃ r =>
      r.2.1 = W ∧ HeapExtends heap r.2.2 ∧ WfHeap nodes r.2.2 ∧
      r.2.2.cells.val.length ≤ heap.cells.val.length ∧
      (decodeGraph r.1).size ≤ knownSize c L (TWL c.prog c.ann L.rows) a ∧
      GraphWf r.1 ∧ ∀ k, (decodeGraph r.1).Spells k ↔ Known c A L e.place k ⦄ :=
  spec_mono (known_graph_closed_build hS hT he hcl hC held hrep hlab hroom hheap) fun _ h => h.2

end Known

end Lemma.Link.QueryGraphKnown
