module
public import Proofs.Query.CloseGrowth
public import Proofs.QueryClosure
public import Proofs.Query.RustWorldDemand
public import Proofs.Steps.GivenAccess

/-! Part C10a of goal 5, run 1: the data of `close` of `machine.rs` as the Lean closure `AClosed`
of B4 (`ClosedRep`), the state of the machine with its indexes (`MachRep`), and the functions of
the machine that only build the closure: `meet` and the parts of a place (`place_segments`) here,
`class_node`, the edge index and `class_edge` in RustCloseNode.lean, `node_of` in
RustCloseNodeOf.lean. Each keeps `MachRep` and changes the closure by one Lean step (`cMeet`,
`cNode`, `cEdge`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Closure Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld

/-! ## The closure of the Rust as `AClosed` -/

/-- The kind of a closure. -/
def KindRep : eval.query.machine.Closure → ClosureKind → Prop
  | .Reaches, .reaches => True
  | .Pending, .pending => True
  | _, _ => False

/-- The entry of a context: none, or the place of an id of the table `ps`. -/
def EntryRep (ps : List Place) : Option Usize → Option Place → Prop
  | none, none => True
  | some c, some π => ps[c.val]? = some π
  | _, _ => False

/-- A context of the Rust: its root `B` (a path id and its number of parts) and its entry. -/
def ContextRep (heap : eval.heap.Heap) (ps : List Place) (x : eval.query.machine.Context)
    (B : Key) (en : Option Place) : Prop :=
  PathRep heap x.base.val B ∧ x.base_len.val = B.length ∧ EntryRep ps x.entry en

/-- An edge of the Rust: its nodes and the key of its path. -/
def EdgeRep (heap : eval.heap.Heap) (x : eval.query.machine.Edge) (e : Nat × Key × Nat) : Prop :=
  x.from.val = e.1 ∧ PathRep heap x.path.val e.2.1 ∧ x.to.val = e.2.2

/-- The value a request supplies at the key of a `given`, as the request has it. -/
def SuppliedRep (vals : List eval.request.ReqVal) (heap : eval.heap.Heap) :
    Option Usize → Option ReqVal → Prop
  | none, none => True
  | some v, some x => ReqValRep vals heap v.val x
  | _, _ => False

/-- A `given` met (`GivenAt` of the Rust) and its fields as `AGiven`. -/
def GivenRep (vals : List eval.request.ReqVal) (heap : eval.heap.Heap) (ps : List Place)
    (x : eval.query.machine.GivenAt) (g : AGiven) : Prop :=
  x.node.val = g.node ∧ ps[x.place.val]? = some g.place ∧ PathRep heap x.instance.val g.inst ∧
    x.definition.val = g.definition ∧ x.label.val = g.label ∧ x.fallback = g.fallback ∧
    SuppliedRep vals heap x.supplied g.supplied ∧ x.open = g.opens

/-- The ids of a list stand for places of the table `ps`. -/
def IdsRep (ps : List Place) (xs : List Nat) (πs : List Place) : Prop :=
  List.Forall₂ (fun i π => ps[i]? = some π) xs πs

/-- **The closure of the Rust stands for the Lean closure `a`** over the places of the table `ps`
of the world and the values `vals` of its request: the kind, a context per node with its root and
entry, the edges, the places of each node in the order first met, and the `given`s. -/
structure ClosedRep (vals : List eval.request.ReqVal) (heap : eval.heap.Heap) (ps : List Place)
    (cl : eval.query.machine.Closed) (a : AClosed) : Prop where
  kind : KindRep cl.closure a.kind
  nodes : cl.contexts.val.length = a.nodes
  placesLen : cl.places.val.length = a.nodes
  ctx : ∀ n x, cl.contexts.val[n]? = some x → ContextRep heap ps x (a.base n) (a.entry n)
  edges : List.Forall₂ (EdgeRep heap) cl.edges.val a.edges
  places : ∀ n s, cl.places.val[n]? = some s → ∃ xs, IdSetRep s xs ∧ IdsRep ps xs (a.places n)
  givens : List.Forall₂ (GivenRep vals heap ps) cl.givens.val a.givens

/-- **The state of the machine**: its closure stands for `a`; the index `nodes` gives the node of
each entry, `classes` the node of each first root met in the global reads (no entry, not node 0),
`edge_index` the edges made; node 0 has no entry and the empty root (path id 0); every pair of the
work list is a place met in its node. -/
structure MachRep (vals : List eval.request.ReqVal) (heap : eval.heap.Heap) (ps : List Place)
    (M : eval.query.machine.Machine) (a : AClosed) : Prop where
  out : ClosedRep vals heap ps M.out a
  nodesWf : WfKeyTable M.nodes
  nodesGet : ∀ c b d n, keyGet M.nodes c b d = some n → b = 0 ∧ d = 0 ∧
    ∃ x, M.out.contexts.val[n]? = some x ∧ x.entry.map (·.val) = some c
  nodesAll : ∀ n x (c : Usize), M.out.contexts.val[n]? = some x → x.entry = some c →
    keyGet M.nodes c.val 0 0 = some n
  classesWf : WfKeyTable M.classes
  classesGet : ∀ r b d n, keyGet M.classes r b d = some n → b = 0 ∧ d = 0 ∧ n ≠ 0 ∧
    ∃ x, M.out.contexts.val[n]? = some x ∧ x.entry = none ∧ x.base.val = r
  classesAll : ∀ n x, n ≠ 0 → M.out.contexts.val[n]? = some x → x.entry = none →
    keyGet M.classes x.base.val 0 0 = some n
  edgesWf : WfKeyTable M.edge_index
  edgesGet : ∀ f p t, keyGet M.edge_index f p t ≠ none ↔
    ∃ x ∈ M.out.edges.val, x.from.val = f ∧ x.path.val = p ∧ x.to.val = t
  ctx0 : ∃ x, M.out.contexts.val[0]? = some x ∧ x.entry = none ∧ x.base.val = 0
  work : ∀ q ∈ M.work.val, ∃ s xs, M.out.places.val[q.1.val]? = some s ∧ IdSetRep s xs ∧
    q.2.val ∈ xs
  /-- The classes are of nonempty roots (rd-run-27): `class_node` returns node 0 for the path id 0
  and inserts only other roots. -/
  classesNz : ∀ r b d n, keyGet M.classes r b d = some n → r ≠ 0
  /-- The edges are distinct (rd-run-27): `route` and `class_edge` push an edge only when the
  index of edges lacks it (`cEdge`). -/
  edgesNd : a.edges.Nodup

/-! ## The steps of the Lean closure -/

/-- A place met in a node: added after its places when the node lacks it (`meet`). -/
noncomputable def cMeet (a : AClosed) (n : Nat) (π : Place) : AClosed :=
  let ys := if π ∈ a.places n then a.places n else a.places n ++ [π]
  { a with places := Function.update a.places n ys }

/-- A node made, with its root and entry and no place (`node_of`, `class_node`). -/
noncomputable def cNode (a : AClosed) (B : Key) (en : Option Place) : AClosed :=
  ⟨a.kind, a.nodes + 1, Function.update a.base a.nodes B, Function.update a.entry a.nodes en,
    a.edges, Function.update a.places a.nodes [], a.givens⟩

/-- An edge made, once (`route`, `class_edge`). -/
noncomputable def cEdge (a : AClosed) (e : Nat × Key × Nat) : AClosed :=
  { a with edges := if e ∈ a.edges then a.edges else a.edges ++ [e] }

/-! ## Lemmas on the representations -/

theorem idsRep_lt {ps : List Place} {xs : List Nat} {πs : List Place} (h : IdsRep ps xs πs) :
    ∀ i ∈ xs, i < ps.length := by
  induction h with
  | nil => intro i hi; cases hi
  | cons hx _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact (List.getElem?_eq_some_iff.mp hx).1
    · exact ih i hi

/-- Two ids of the same place of a table of distinct places are equal. -/
theorem ps_inj {ps : List Place} (hnd : ps.Nodup) {i j : Nat} {π : Place} (hi : ps[i]? = some π)
    (hj : ps[j]? = some π) : i = j :=
  (hnd.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1).mp (by rw [hi, hj])

/-- With the places of `ps` distinct, an id is in a list of ids exactly when its place is in the
places they stand for. -/
theorem idsRep_mem {ps : List Place} (hnd : ps.Nodup) {xs : List Nat} {πs : List Place}
    (h : IdsRep ps xs πs) {c : Nat} {π : Place} (hc : ps[c]? = some π) : c ∈ xs ↔ π ∈ πs := by
  induction h with
  | nil => simp
  | @cons i π' xs πs hx _ ih =>
    simp only [List.mem_cons]
    rw [ih]
    constructor
    · rintro (rfl | h)
      · rw [hc] at hx
        cases hx
        exact Or.inl rfl
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl (ps_inj hnd hc hx)
      · exact Or.inr h

/-- A list of distinct ids below `N` has at most `N` ids. -/
theorem nodup_length_le {xs : List Nat} {N : Nat} (hnd : xs.Nodup) (h : ∀ i ∈ xs, i < N) :
    xs.length ≤ N := by
  rw [← List.toFinset_card_of_nodup hnd]
  have : xs.toFinset ⊆ Finset.range N := fun i hi => by
    simpa using h i (List.mem_toFinset.mp hi)
  simpa using Finset.card_le_card this

/-! ## `Machine::meet` -/

/-- The fields of the machine but the places and the work list are kept. -/
def SameButPlaces (M M' : eval.query.machine.Machine) : Prop :=
  M'.out.closure = M.out.closure ∧ M'.out.contexts = M.out.contexts ∧ M'.out.edges = M.out.edges ∧
    M'.out.givens = M.out.givens ∧ M'.nodes = M.nodes ∧ M'.classes = M.classes ∧
    M'.edge_index = M.edge_index

/-- **`Machine::meet`**: the place of the id `c` is met in the node: added to the node when it
lacks it, and then put on the work list. -/
theorem meet_spec {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {ps : List Place}
    {M : eval.query.machine.Machine} {a : AClosed} (h : MachRep vals heap ps M a)
    (hnd : ps.Nodup) {node c : Usize} {π : Place} (hn : node.val < a.nodes)
    (hπ : ps[c.val]? = some π) (hroom : ps.length + 2 ≤ Usize.max)
    (hwork : M.work.val.length < Usize.max) :
    eval.query.machine.Machine.meet M node c ⦃ M' => MachRep vals heap ps M' (cMeet a node.val π) ∧
      Writes M M' ∧ SameButPlaces M M' ∧
      M'.work.val = (if π ∈ a.places node.val then M.work.val else M.work.val ++ [(node, c)]) ⦄ := by
  have hlt : node.val < M.out.places.val.length := by rw [h.out.placesLen]; exact hn
  obtain ⟨s, hs⟩ : ∃ s, M.out.places.val[node.val]? = some s := ⟨_, List.getElem?_eq_getElem hlt⟩
  obtain ⟨xs, hxs, hids⟩ := h.out.places _ _ hs
  have hxl : xs.length ≤ ps.length := nodup_length_le hxs.2.1 (idsRep_lt hids)
  have hmem := idsRep_mem hnd hids hπ
  unfold eval.query.machine.Machine.meet
  rw [vec_index_mut_ok hs, bind_ok]
  step with (with_call (idSet_insert_spec hxs c (by omega))) as ⟨b, s1, insertCall, hb, hs1⟩
  have hplaces : ∀ (v : alloc.vec.Vec eval.query.table.IdSet), v.val = M.out.places.val.set node.val s1 →
      ∀ n s', v.val[n]? = some s' → ∃ ys, IdSetRep s' ys ∧ IdsRep ps ys ((cMeet a node.val π).places n) := by
    intro v hv n s' hs'
    rw [hv] at hs'
    by_cases hnn : n = node.val
    · subst hnn
      rw [List.getElem?_set_self hlt] at hs'
      cases hs'
      refine ⟨_, hs1, ?_⟩
      simp only [cMeet, Function.update_self]
      by_cases hc : c.val ∈ xs
      · simp only [hc, (hmem.mp hc), ↓reduceIte]
        exact hids
      · have hπn : π ∉ a.places node.val := fun h' => hc (hmem.mpr h')
        simp only [hc, hπn, ↓reduceIte]
        exact List.rel_append hids (List.Forall₂.cons hπ List.Forall₂.nil)
    · rw [List.getElem?_set_ne (Ne.symm hnn)] at hs'
      simp only [cMeet, Function.update_of_ne hnn]
      exact h.out.places n s' hs'
  have hout : ∀ (v : alloc.vec.Vec eval.query.table.IdSet), v.val = M.out.places.val.set node.val s1 →
      ClosedRep vals heap ps { M.out with places := v } (cMeet a node.val π) := by
    intro v hv
    exact ⟨h.out.kind, h.out.nodes, by rw [hv, List.length_set]; exact h.out.placesLen, h.out.ctx,
      h.out.edges, hplaces v hv, h.out.givens⟩
  have hwork_old : ∀ (v : alloc.vec.Vec eval.query.table.IdSet), v.val = M.out.places.val.set node.val s1 →
      ∀ q ∈ M.work.val, ∃ s' ys, v.val[q.1.val]? = some s' ∧ IdSetRep s' ys ∧ q.2.val ∈ ys := by
    intro v hv q hq
    obtain ⟨s0, ys0, h0, hys0, hq0⟩ := h.work q hq
    by_cases hnn : q.1.val = node.val
    · rw [hnn] at h0
      rw [hs] at h0
      cases h0
      have := hxs.1.symm.trans hys0.1
      subst this
      refine ⟨s1, _, by rw [hv, hnn, List.getElem?_set_self hlt], hs1, ?_⟩
      split <;> simp_all
    · exact ⟨s0, ys0, by rw [hv, List.getElem?_set_ne (Ne.symm hnn)]; exact h0, hys0, hq0⟩
  by_cases hc : c.val ∈ xs
  · have hbf : b = false := by simpa [hc] using hb
    subst hbf
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    have hv : (alloc.vec.Vec.set M.out.places node s1).val = M.out.places.val.set node.val s1 :=
      alloc.vec.Vec.set_val_eq _ _ _
    refine ⟨⟨hout _ hv, h.nodesWf, h.nodesGet, h.nodesAll, h.classesWf, h.classesGet, h.classesAll,
      h.edgesWf, h.edgesGet, h.ctx0, hwork_old _ hv, h.classesNz, h.edgesNd⟩,
      .meet hs insertCall rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    simp only [hmem.mp hc, ↓reduceIte]
  · have hbt : b = true := by simpa [hc] using hb
    subst hbt
    simp only [↓reduceIte]
    obtain ⟨wv, hwv, hwvv⟩ := QuerySearch.vpush_ok M.work (node, c) hwork
    rw [hwv, bind_ok, spec_ok]
    have hv : (alloc.vec.Vec.set M.out.places node s1).val = M.out.places.val.set node.val s1 :=
      alloc.vec.Vec.set_val_eq _ _ _
    refine ⟨⟨hout _ hv, h.nodesWf, h.nodesGet, h.nodesAll, h.classesWf, h.classesGet, h.classesAll,
      h.edgesWf, h.edgesGet, h.ctx0, fun q hq => ?_, h.classesNz, h.edgesNd⟩,
      .meet hs insertCall hwv, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · rw [hwvv] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hwork_old _ hv q hq
      · simp only [List.mem_singleton] at hq
        subst hq
        refine ⟨s1, _, by rw [hv, List.getElem?_set_self hlt], hs1, ?_⟩
        simp [hc]
    · have hπn : π ∉ a.places node.val := fun h' => hc (hmem.mpr h')
      simp only [hπn, ↓reduceIte, hwvv]

/-! ## A larger heap, a new node -/

theorem suppliedRep_mono {vals : List eval.request.ReqVal} {heap heap' : eval.heap.Heap}
    (he : HeapExtends heap heap') {x : Option Usize} {y : Option ReqVal}
    (h : SuppliedRep vals heap x y) : SuppliedRep vals heap' x y := by
  cases x <;> cases y <;> simp only [SuppliedRep] at h ⊢
  exact gv_reqValRep_ext he h

theorem closedRep_mono {vals : List eval.request.ReqVal} {heap heap' : eval.heap.Heap}
    (he : HeapExtends heap heap') {ps : List Place} {cl : eval.query.machine.Closed}
    {a : AClosed} (h : ClosedRep vals heap ps cl a) : ClosedRep vals heap' ps cl a :=
  ⟨h.kind, h.nodes, h.placesLen,
    fun n x hx => let ⟨h1, h2, h3⟩ := h.ctx n x hx; ⟨pathRep_mono he h1, h2, h3⟩,
    h.edges.imp fun _ _ hx => ⟨hx.1, pathRep_mono he hx.2.1, hx.2.2⟩, h.places,
    h.givens.imp fun _ _ hx => ⟨hx.1, hx.2.1, pathRep_mono he hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1,
      hx.2.2.2.2.2.1, suppliedRep_mono he hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2⟩⟩

theorem machRep_mono {vals : List eval.request.ReqVal} {heap heap' : eval.heap.Heap}
    (he : HeapExtends heap heap') {ps : List Place} {M : eval.query.machine.Machine}
    {a : AClosed} (h : MachRep vals heap ps M a) : MachRep vals heap' ps M a :=
  ⟨closedRep_mono he h.out, h.nodesWf, h.nodesGet, h.nodesAll, h.classesWf, h.classesGet,
    h.classesAll, h.edgesWf, h.edgesGet, h.ctx0, h.work, h.classesNz, h.edgesNd⟩

/-- The closure with one more context and an empty set of places stands for the closure with one
more node. -/
theorem closedRep_addNode {vals : List eval.request.ReqVal} {heap : eval.heap.Heap}
    {ps : List Place} {cl : eval.query.machine.Closed} {a : AClosed}
    (h : ClosedRep vals heap ps cl a) {x : eval.query.machine.Context} {B : Key}
    {en : Option Place} (hx : ContextRep heap ps x B en) {is : eval.query.table.IdSet}
    (his : IdSetRep is []) {v1 : alloc.vec.Vec eval.query.machine.Context}
    {v2 : alloc.vec.Vec eval.query.table.IdSet} (hv1 : v1.val = cl.contexts.val ++ [x])
    (hv2 : v2.val = cl.places.val ++ [is]) :
    ClosedRep vals heap ps { cl with contexts := v1, places := v2 } (cNode a B en) := by
  refine ⟨h.kind, ?_, ?_, fun n y hy => ?_, h.edges, fun n s hs => ?_, h.givens⟩
  · simp only [cNode, hv1, List.length_append, List.length_singleton, h.nodes]
  · simp only [cNode, hv2, List.length_append, List.length_singleton, h.placesLen]
  · simp only [hv1] at hy
    by_cases hn : n = a.nodes
    · subst hn
      rw [← h.nodes, List.getElem?_append_right (le_refl _)] at hy
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hy
      subst hy
      simp only [cNode, Function.update_self]
      exact hx
    · have hlt : n < cl.contexts.val.length := by
        have := (List.getElem?_eq_some_iff.mp hy).1
        simp only [List.length_append, List.length_singleton] at this
        rw [h.nodes] at this ⊢
        omega
      rw [List.getElem?_append_left hlt] at hy
      simp only [cNode, Function.update_of_ne hn]
      exact h.ctx n y hy
  · simp only [hv2] at hs
    by_cases hn : n = a.nodes
    · subst hn
      rw [← h.placesLen, List.getElem?_append_right (le_refl _)] at hs
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hs
      subst hs
      refine ⟨[], his, ?_⟩
      simp only [cNode, Function.update_self]
      exact List.Forall₂.nil
    · have hlt : n < cl.places.val.length := by
        have := (List.getElem?_eq_some_iff.mp hs).1
        simp only [List.length_append, List.length_singleton] at this
        rw [h.placesLen] at this ⊢
        omega
      rw [List.getElem?_append_left hlt] at hs
      simp only [cNode, Function.update_of_ne hn]
      exact h.places n s hs

/-! ## The parts of the path of a place -/

/-- `place_segments`: the parts of the path of the instance of the frame of a place. -/
theorem place_segments_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) :
    eval.query.machine.place_segments heap p ⦃ segs =>
      List.Forall₂ SegRep segs.val π.frame.instance.path ⦄ := by
  unfold eval.query.machine.place_segments
  step with gv_frame_instance hp.1 as ⟨i, hi⟩
  step with gv_instance_path hi as ⟨q, hq⟩
  exact spec_mono (Encode.path_segments_spec heap hw q _ hq) fun _ h => h.1

/-! ## The empty root and node 0 -/

/-- In a well formed heap the path id `0` is the empty key, and only it. -/
theorem root_zero_iff {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {root : Usize} {R : Key} (hR : PathRep heap root.val R) :
    root = 0#usize ↔ R = [] := by
  constructor
  · rintro rfl
    exact Encode.pathRep_zero hw.1 hR
  · rintro rfl
    exact usize_ext (by simpa using Encode.pathRep_nil_zero hw hR)

/-- Node 0 of the machine has the empty root and no entry. -/
theorem node0 {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {ps : List Place}
    {M : eval.query.machine.Machine} {a : AClosed} (h : MachRep vals heap ps M a)
    (hw : WfHeap nodes heap) : 0 < a.nodes ∧ a.base 0 = [] ∧ a.entry 0 = none := by
  obtain ⟨x, hx, hen, hb⟩ := h.ctx0
  obtain ⟨h1, -, h3⟩ := h.out.ctx 0 x hx
  refine ⟨?_, ?_, ?_⟩
  · rw [← h.out.nodes]; exact (List.getElem?_eq_some_iff.mp hx).1
  · rw [hb] at h1; exact Encode.pathRep_zero hw.1 h1
  · rw [hen] at h3; cases he : a.entry 0 <;> simp_all [EntryRep]
end Lemma.Link.QueryClose
