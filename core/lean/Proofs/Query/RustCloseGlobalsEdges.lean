module
public import Proofs.Query.RustCloseGlobalsFollow

/-! Part C10a of goal 5, run 3: **the third loop of `Machine::globals`**: each edge of the global
reads whose `to` is needed made between the class nodes of its two roots (`class_edge`). The world
is kept; the closure grows by class nodes with no entry and no place, and by edges (`GEdge`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld

/-- An edge `(f, P, t)` of the closure between class nodes of the roots `F` and `T`: no entry at
either end, node 0 for the empty root. -/
def ClassEdge (a : AClosed) (F P T : Key) : Prop :=
  ∃ f t, (f, P, t) ∈ a.edges ∧ f < a.nodes ∧ t < a.nodes ∧ a.base f = F ∧ a.base t = T ∧
    a.entry f = none ∧ a.entry t = none ∧ (F = [] → f = 0) ∧ (T = [] → t = 0)

/-- **What the edges of the global reads do to the closure, from `a` to `a'`, for the first `e`
edges of `Es`, those of the indices `Nd`**: each made between class nodes; the nodes of `a` kept
with their places; each new node a node of a root of `Es` with no entry and no place; every new
edge between class nodes of the roots of an edge of `Es`; the `given`s and kind kept. -/
structure GEdge (a : AClosed) (Es : List (Key × Key × Key)) (Nd : Nat → Prop) (e : Nat)
    (a' : AClosed) : Prop where
  made : ∀ j k, j < e → Es[j]? = some k → Nd j → ClassEdge a' k.1 k.2.1 k.2.2
  old : a.nodes ≤ a'.nodes ∧ ∀ n, n < a.nodes → a'.base n = a.base n ∧ a'.entry n = a.entry n ∧
    a'.places n = a.places n
  fresh : ∀ n, a.nodes ≤ n → n < a'.nodes → a'.entry n = none ∧ a'.places n = [] ∧
    ∃ k ∈ Es, a'.base n = k.1 ∨ a'.base n = k.2.2
  edges : a.edges <+: a'.edges ∧ ∀ x ∈ a'.edges, x ∈ a.edges ∨ ∃ k ∈ Es, x.2.1 = k.2.1 ∧
    x.1 < a'.nodes ∧ x.2.2 < a'.nodes ∧ a'.base x.1 = k.1 ∧ a'.base x.2.2 = k.2.2 ∧
    a'.entry x.1 = none ∧ a'.entry x.2.2 = none
  same : a'.givens = a.givens ∧ a'.kind = a.kind
  beyond : ∀ n, a'.nodes ≤ n → a'.places n = a.places n

/-- A class edge stays one when the nodes are kept and edges only added. -/
theorem classEdge_mono {a a' : AClosed} {F P T : Key} (h : ClassEdge a F P T)
    (hn : a.nodes ≤ a'.nodes)
    (hk : ∀ n, n < a.nodes → a'.base n = a.base n ∧ a'.entry n = a.entry n)
    (he : a.edges <+: a'.edges) : ClassEdge a' F P T := by
  obtain ⟨f, t, hm, hf, ht, hbf, hbt, hef, het, h0f, h0t⟩ := h
  exact ⟨f, t, he.subset hm, by omega, by omega, by rw [(hk f hf).1, hbf],
    by rw [(hk t ht).1, hbt], by rw [(hk f hf).2, hef], by rw [(hk t ht).2, het], h0f, h0t⟩

theorem GEdge.refl (a : AClosed) (Es : List (Key × Key × Key)) (Nd : Nat → Prop) :
    GEdge a Es Nd 0 a :=
  ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), ⟨le_rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩,
    fun n h1 h2 => absurd h2 (by omega), ⟨List.prefix_refl _, fun _ h => Or.inl h⟩, ⟨rfl, rfl⟩,
    fun _ _ => rfl⟩

/-- An index not of `Nd`: nothing made. -/
theorem GEdge.skip {a a' : AClosed} {Es : List (Key × Key × Key)} {Nd : Nat → Prop} {e : Nat}
    (h : GEdge a Es Nd e a') (hn : ¬ Nd e) : GEdge a Es Nd (e + 1) a' := by
  refine ⟨fun j k hj hk hd => ?_, h.old, h.fresh, h.edges, h.same, h.beyond⟩
  have hje : j < e := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h' | h'
    · exact h'
    · subst h'; exact absurd hd hn
  exact h.made j k hje hk hd

/-- The nodes of `a1` kept by a class node made or found, and an edge. -/
theorem keep_nodes {a1 a2 : AClosed} {B : Key} (h : a2 = a1 ∨ a2 = cNode a1 B none) :
    a1.nodes ≤ a2.nodes ∧ ∀ n, n < a1.nodes → a2.base n = a1.base n ∧ a2.entry n = a1.entry n ∧
      a2.places n = a1.places n := by
  rcases h with rfl | rfl
  · exact ⟨le_rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  · refine ⟨by simp [cNode], fun n hn => ?_⟩
    have hne : n ≠ a1.nodes := by omega
    simp [cNode, Function.update_of_ne hne]

/-- The places beyond the nodes of a class node made or found are kept. -/
theorem keep_beyond {a1 a2 : AClosed} {B : Key} (h : a2 = a1 ∨ a2 = cNode a1 B none) :
    ∀ n, a2.nodes ≤ n → a2.places n = a1.places n := by
  rcases h with rfl | rfl
  · exact fun _ _ => rfl
  · intro n hn
    have hne : n ≠ a1.nodes := by simp [cNode] at hn; omega
    simp [cNode, Function.update_of_ne hne]

/-- One more index of `Nd`: the class nodes of its roots, and the edge. -/
theorem GEdge.snoc {a a0 a1 a2 : AClosed} {Es : List (Key × Key × Key)} {Nd : Nat → Prop}
    {e : Nat} {k : Key × Key × Key} {f t : Nat} (h : GEdge a Es Nd e a0) (hk : Es[e]? = some k)
    (h1 : a1 = a0 ∨ a1 = cNode a0 k.1 none) (h2 : a2 = a1 ∨ a2 = cNode a1 k.2.2 none)
    (hf : f < a2.nodes) (hbf : a2.base f = k.1) (hef : a2.entry f = none) (h0f : k.1 = [] → f = 0)
    (ht : t < a2.nodes) (hbt : a2.base t = k.2.2) (het : a2.entry t = none)
    (h0t : k.2.2 = [] → t = 0) :
    GEdge a Es Nd (e + 1) (cEdge a2 (f, k.2.1, t)) := by
  have hkm : k ∈ Es := List.mem_of_getElem? hk
  obtain ⟨n01, k01⟩ := keep_nodes h1
  obtain ⟨n12, k12⟩ := keep_nodes h2
  have hk02 : ∀ n, n < a0.nodes → a2.base n = a0.base n ∧ a2.entry n = a0.entry n ∧
      a2.places n = a0.places n := fun n hn => by
    obtain ⟨b1, e1, p1⟩ := k01 n hn
    obtain ⟨b2, e2, p2⟩ := k12 n (by omega)
    exact ⟨b2.trans b1, e2.trans e1, p2.trans p1⟩
  have hpre : a0.edges <+: (cEdge a2 (f, k.2.1, t)).edges := by
    have he2 : a2.edges = a0.edges := by
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rfl
    simp only [cEdge, he2]
    split
    · exact List.prefix_refl _
    · exact List.prefix_append _ _
  have hmem : (f, k.2.1, t) ∈ (cEdge a2 (f, k.2.1, t)).edges := by
    simp only [cEdge]; split <;> simp_all
  -- the new nodes: of `a1` (root `k.1`) or of `a2` (root `k.2.2`)
  have hnew : ∀ n, a0.nodes ≤ n → n < a2.nodes → a2.entry n = none ∧ a2.places n = [] ∧
      (a2.base n = k.1 ∨ a2.base n = k.2.2) := by
    intro n hn0 hn2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · omega
    · have : n = a1.nodes := by simp [cNode] at hn2; omega
      subst this; simp [cNode]
    · have : n = a0.nodes := by simp [cNode] at hn2; omega
      subst this; simp [cNode]
    · by_cases hna : n = (cNode a0 k.1 none).nodes
      · subst hna; simp [cNode]
      · have : n = a0.nodes := by simp [cNode] at hn2 hna; omega
        subst this
        simp [cNode]
  refine ⟨fun j k' hj hk' hd => ?_, ⟨?_, fun n hn => ?_⟩, fun n hn1 hn2 => ?_, ⟨?_, ?_⟩, ?_,
    fun n hn => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact classEdge_mono (h.made j k' hj hk' hd) (by simp only [cEdge]; omega)
        (fun n hn => ⟨(hk02 n hn).1, (hk02 n hn).2.1⟩) hpre
    · rw [hk] at hk'; cases hk'
      exact ⟨f, t, hmem, hf, ht, hbf, hbt, hef, het, h0f, h0t⟩
  · simp only [cEdge]; exact le_trans h.old.1 (by omega)
  · obtain ⟨b0, e0, p0⟩ := h.old.2 n hn
    obtain ⟨b2, e2, p2⟩ := hk02 n (by have := h.old.1; omega)
    exact ⟨b2.trans b0, e2.trans e0, p2.trans p0⟩
  · simp only [cEdge] at hn2 ⊢
    by_cases hn0 : n < a0.nodes
    · obtain ⟨e0, p0, kk, hkk, hb⟩ := h.fresh n hn1 hn0
      obtain ⟨b2, e2, p2⟩ := hk02 n hn0
      exact ⟨e2.trans e0, p2.trans p0, kk, hkk, by rw [b2]; exact hb⟩
    · obtain ⟨e2, p2, hb⟩ := hnew n (by omega) hn2
      exact ⟨e2, p2, k, hkm, hb⟩
  · exact h.edges.1.trans hpre
  · intro x hx
    have he2 : a2.edges = a0.edges := by
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rfl
    have hx' : x ∈ a0.edges ∨ x = (f, k.2.1, t) := by
      simp only [cEdge, he2] at hx
      split at hx
      · exact Or.inl hx
      · simpa using hx
    rcases hx' with hx' | rfl
    · rcases h.edges.2 x hx' with h' | ⟨kk, hkk, e1, e2, e3, e4, e5, e6, e7⟩
      · exact Or.inl h'
      · obtain ⟨b1, f1, -⟩ := hk02 _ e2
        obtain ⟨b3, f3, -⟩ := hk02 _ e3
        exact Or.inr ⟨kk, hkk, e1, by simp only [cEdge]; omega, by simp only [cEdge]; omega,
          by simp only [cEdge]; rw [b1, e4], by simp only [cEdge]; rw [b3, e5],
          by simp only [cEdge]; rw [f1, e6], by simp only [cEdge]; rw [f3, e7]⟩
    · exact Or.inr ⟨k, hkm, rfl, hf, ht, hbf, hbt, hef, het⟩
  · obtain ⟨s1, s2⟩ := h.same
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp [cEdge, cNode, s1, s2]
  · simp only [cEdge] at hn ⊢
    rw [keep_beyond h2 n hn, keep_beyond h1 n (by omega), h.beyond n (by omega)]

/-- The cells the roots of the edges `Es` may add. -/
def ew (Es : List (Key × Key × Key)) : List Nat := Es.map (fun k => k.1.length + k.2.2.length)

theorem ew_take_succ {Es : List (Key × Key × Key)} {i : Nat} {k : Key × Key × Key}
    (h : Es[i]? = some k) :
    ((ew Es).take (i + 1)).sum = ((ew Es).take i).sum + (k.1.length + k.2.2.length) := by
  have hi : i < (ew Es).length := by
    simp only [ew, List.length_map]; exact (List.getElem?_eq_some_iff.mp h).1
  rw [List.sum_take_succ _ _ hi]
  obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.mp h
  simp [ew, e]

theorem ew_take_le (Es : List (Key × Key × Key)) (i : Nat) :
    ((ew Es).take i).sum ≤ (ew Es).sum := by
  have := List.sum_take_add_sum_drop (ew Es) i
  omega

/-- The needed edges: those whose `to` is in `needed`. -/
def NdOf (v : List (Usize × Usize × Usize)) (needed : List Usize) (j : Nat) : Prop :=
  ∃ x, v[j]? = some x ∧ x.2.2 ∈ needed

/-- The keys the third loop of `globals` may intern: the prefixes of the keys `zeroToOne` of the two
roots of an edge of `Es`. -/
def EdgeKeys (Es : List (Key × Key × Key)) (k : Key) : Prop :=
  ∃ e ∈ Es, k <+: Demand.zeroToOne e.1 ∨ k <+: Demand.zeroToOne e.2.2

/-- The state of the third loop of `globals`. -/
def GEInv (nodes : List ir.program.Node) (vals : List eval.request.ReqVal) (w : World)
    (T : List Key) (ps : List Place) (M : eval.query.machine.Machine) (a : AClosed)
    (heap0 : eval.heap.Heap) (Es : List (Key × Key × Key)) (Nd : Nat → Prop)
    (v : ClassEdges) (needed : CloseIds)
    (W : eval.query.world.World) (q : eval.query.machine.Machine × WTup (eval.heap.Heap × Usize)) :
    Prop :=
  ∃ (M1 : eval.query.machine.Machine) (heap1 : eval.heap.Heap) (e : Usize) (a1 : AClosed),
    q = (M1, tup W (heap1, e)) ∧ EdgeScan false v needed W M heap0 e.val M1 heap1 ∧ e.val ≤ Es.length ∧
    HeapExtends heap0 heap1 ∧ WfHeap nodes heap1 ∧ (CellsSmall heap0 → CellsSmall heap1) ∧
    NewPaths heap0 heap1 ∧ NewKeysIn heap0 heap1 (EdgeKeys Es) ∧
    heap1.cells.val.length ≤ heap0.cells.val.length + ((ew Es).take e.val).sum ∧
    MachRep vals heap1 ps M1 a1 ∧ GEdge a Es Nd e.val a1 ∧ a1.nodes ≤ a.nodes + 2 * e.val ∧
    EntryBase a1 ∧ NodesFixed w T a1 ∧ pcount a1 = pcount a ∧
    M1.work = M.work ∧ M1.nodes = M.nodes ∧ M1.out.closure = M.out.closure ∧
    M1.out.givens = M.out.givens ∧
    M1.classes.entries.val.length ≤ M.classes.entries.val.length + 2 * e.val ∧
    M1.edge_index.entries.val.length ≤ M.edge_index.entries.val.length + e.val ∧
    M1.out.edges.val.length ≤ M.out.edges.val.length + e.val

/-- **The third loop of `globals`**: each edge whose `to` is needed made between the class nodes of
its roots; the world kept; the closure after `GEdge`. -/
theorem globals_edges_spec {nodes : List ir.program.Node} {vals : List eval.request.ReqVal}
    {w : World} {T : List Key} {heap : eval.heap.Heap} {ps : List Place}
    {M : eval.query.machine.Machine} {a : AClosed} (h : MachRep vals heap ps M a)
    (hw : WfHeap nodes heap) (hE : EntryBase a) (hFx : NodesFixed w T a)
    {W : eval.query.world.World} (hsite : SiteSpec nodes W.ctx w)
    (v : alloc.vec.Vec (Usize × Usize × Usize)) {Es : List (Key × Key × Key)}
    (hv : List.Forall₂ (fun (e : Usize × Usize × Usize) (k : Key × Key × Key) =>
      PathRep heap e.1.val k.1 ∧ PathRep heap e.2.1.val k.2.1 ∧ PathRep heap e.2.2.val k.2.2)
      v.val Es)
    (needed : alloc.vec.Vec Usize)
    (hsiteE : ∀ k ∈ Es, (k.1 ≠ [] → ∃ dd, w.ctx.evidence.site (Demand.zeroToOne k.1) = some dd) ∧
      (k.2.2 ≠ [] → ∃ dd, w.ctx.evidence.site (Demand.zeroToOne k.2.2) = some dd))
    (hroomH : ∀ heap', HeapExtends heap heap' → WfHeap nodes heap' →
      (CellsSmall heap → CellsSmall heap') → NewKeysIn heap heap' (EdgeKeys Es) →
      ∀ k ∈ Es, heap'.cells.val.length + k.1.length + k.2.2.length < Usize.max)
    (hroomN : a.nodes + 2 * Es.length + 2 < Usize.max)
    (hroomC : M.classes.entries.val.length + 2 * Es.length + 3 ≤ Usize.max)
    (hroomE : M.edge_index.entries.val.length + Es.length + 2 ≤ Usize.max)
    (hroomV : M.out.edges.val.length + Es.length < Usize.max) :
    eval.query.machine.Machine.globals_loop2 M W.ctx.program W.ctx.annotations W.ctx.tables
      W.ctx.request W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps W.finished
      W.waiting W.asked W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths
      W.globals W.global_sets heap v needed 0#usize ⦃ r => ∃ M' heap' a',
      r = (M', tup W heap') ∧ EdgeScan false v needed W M heap v.val.length M' heap' ∧ HeapExtends heap heap' ∧ WfHeap nodes heap' ∧
      (CellsSmall heap → CellsSmall heap') ∧ NewPaths heap heap' ∧ NewKeysIn heap heap' (EdgeKeys Es) ∧
      heap'.cells.val.length ≤ heap.cells.val.length + (ew Es).sum ∧
      MachRep vals heap' ps M' a' ∧ GEdge a Es (NdOf v.val needed.val) Es.length a' ∧
      a'.nodes ≤ a.nodes + 2 * Es.length ∧ EntryBase a' ∧ NodesFixed w T a' ∧
      pcount a' = pcount a ∧ M'.work = M.work ∧ M'.nodes = M.nodes ∧
      M'.out.closure = M.out.closure ∧ M'.out.givens = M.out.givens ∧
      M'.classes.entries.val.length ≤ M.classes.entries.val.length + 2 * Es.length ∧
      M'.edge_index.entries.val.length ≤ M.edge_index.entries.val.length + Es.length ∧
      M'.out.edges.val.length ≤ M.out.edges.val.length + Es.length ⦄ := by
  have hlen : v.val.length = Es.length := hv.length_eq
  unfold eval.query.machine.Machine.globals_loop2
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.machine.Machine × WTup (eval.heap.Heap × Usize) =>
      Es.length - (wx q.2).2.val)
    (inv := GEInv nodes vals w T ps M a heap Es (NdOf v.val needed.val) v needed W)
  · rintro x ⟨M1, heap1, e, a1, rfl, scan, hel, hext, hw1, hs1, hnp1, hnk1, hc1, hM1, hG1, hn1, hE1, hF1, hpc1,
      s1, s2, s3, s4, s5, s6, s7⟩
    dsimp only [tup]
    unfold eval.query.machine.Machine.globals_loop2.body
    have hsum := ew_take_le Es e.val
    by_cases hlt : e < alloc.vec.Vec.len v
    · have hlt' : e.val < Es.length := by
        have : e.val < v.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simp only [hlt, ↓reduceIte]
      obtain ⟨⟨fr, pa, tt⟩, hy⟩ : ∃ y, v.val[e.val]? = some y :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨k, hk⟩ : ∃ k, Es[e.val]? = some k := ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hkm : k ∈ Es := List.mem_of_getElem? hk
      obtain ⟨hF, hP, hT⟩ : PathRep heap fr.val k.1 ∧ PathRep heap pa.val k.2.1 ∧
          PathRep heap tt.val k.2.2 := by
        have := List.Forall₂.get hv (by omega) hlt'
        rw [List.getElem?_eq_some_iff] at hy hk
        obtain ⟨_, hy⟩ := hy
        obtain ⟨_, hk⟩ := hk
        simp only [List.get_eq_getElem] at this
        rw [hy, hk] at this
        exact this
      have hsum1 := ew_take_succ hk
      have hsumle := ew_take_le Es (e.val + 1)
      step with Lemma.Link.QueryWorld.index_usize_spec' hy as ⟨f', r0', t', hz⟩
      rename_i h2 h3
      subst f' r0' t'
      obtain ⟨e1, he1, he1v⟩ := usize_add_ok (x := e) (y := 1#usize) (by simp; omega)
      replace he1v : e1.val = e.val + 1 := by simpa using he1v
      simp only [Lemma.Link.RoomUnit.contains_usize, bind_ok]
      by_cases hb : tt ∈ needed.val
      · have hd : decide (tt ∈ (alloc.vec.Vec.deref needed).val) = true := by
          simpa [alloc.vec.Vec.deref] using hb
        have hnd : NdOf v.val needed.val e.val := ⟨_, hy, hb⟩
        simp only [hd, ↓reduceIte]
        step with (with_call (class_edge_spec hM1 hw1 hsite (pathRep_mono hext hF) (pathRep_mono hext hP)
          (pathRep_mono hext hT) (hsiteE k hkm).1 (hsiteE k hkm).2 (hroomH heap1 hext hw1 hs1 hnk1 k hkm)
          (by omega) (by omega) (by omega) (by omega))) as
          ⟨rM, edgeCall, hW2, hext2, hw2, hs2, hnp2, hnk2, hc2, t1, t2, t3, t4, edgeWork, t5, t6, t7, a2, a3, f, t, ha2, ha3, hM3, hf,
            hbf, hef, hf0, ht, hbt, het, ht0, hold⟩
        clear hold
        obtain ⟨M2, W2, heap2⟩ := rM
        dsimp only at hW2 hext2 hw2 hs2 hnp2 hnk2 hc2 t1 t2 t3 t4 t5 t6 t7 hM3
        subst W2
        simp only [Std.uncurry_apply_pair, bind_ok, he1]
        show (ok (cont (M2, tup W (heap2, e1))) : Result _) ⦃ _ ⦄
        rw [spec_ok]
        have hn3 : a3.nodes ≤ a1.nodes + 2 := by
          rcases ha2 with rfl | rfl <;> rcases ha3 with rfl | rfl <;> simp [cNode]
        have hE3 : EntryBase a3 := by
          have hE2 : EntryBase a2 := by
            rcases ha2 with rfl | rfl
            · exact hE1
            · exact entryBase_nodeNone hE1 _
          rcases ha3 with rfl | rfl
          · exact hE2
          · exact entryBase_nodeNone hE2 _
        have hF3 : NodesFixed w T a3 := by
          have hF2 : NodesFixed w T a2 := by
            rcases ha2 with rfl | rfl
            · exact hF1
            · exact nodesFixed_node_none hF1 _
          rcases ha3 with rfl | rfl
          · exact hF2
          · exact nodesFixed_node_none hF2 _
        have hpc3 : pcount a3 = pcount a1 := by
          rcases ha2 with rfl | rfl <;> rcases ha3 with rfl | rfl <;> simp only [pcount_node]
        refine ⟨⟨M2, heap2, e1, cEdge a3 (f, k.2.1, t), rfl,
          by rw [he1v]; exact .next scan hy (by rw [ite_eq_left hb]; exact ⟨edgeCall,edgeWork⟩) hext2,
          by omega, heapExtends_trans hext hext2, hw2, fun h0 => hs2 (hs1 h0),
          newPaths_trans hext2.1 hnp1 hnp2,
          newKeysIn_trans hext2 hnk1 (newKeysIn_mono (fun _ hx => ⟨k, hkm, hx⟩) hnk2), ?_, hM3,
          ?_, ?_, hE3, nodesFixed_edge hF3 _, ?_, by rw [t3, s1], by rw [t4, s2],
          by rw [t1, s3], by rw [t2, s4], by omega, by omega, by omega⟩, ?_⟩
        · rw [he1v, hsum1]; omega
        · rw [he1v]
          exact GEdge.snoc hG1 hk ha2 ha3 hf hbf hef hf0 ht hbt het ht0
        · simp only [cEdge]; omega
        · rw [pcount_edge, hpc3, hpc1]
        · simp [wx, tup]; omega
      · have hd : decide (tt ∈ (alloc.vec.Vec.deref needed).val) = false := by
          simpa [alloc.vec.Vec.deref] using hb
        have hnd : ¬ NdOf v.val needed.val e.val := by
          rintro ⟨y, hy', hy2⟩
          rw [hy] at hy'; cases hy'
          exact hb hy2
        simp only [hd, Bool.false_eq_true, ↓reduceIte, bind_ok, he1, Std.uncurry_apply_pair]
        show (ok (cont (M1, tup W (heap1, e1))) : Result _) ⦃ _ ⦄
        rw [spec_ok]
        refine ⟨⟨M1, heap1, e1, a1, rfl,
          by rw [he1v]; exact .next scan hy (by rw [ite_eq_right hb]; exact ⟨rfl,rfl⟩) (heapExtends_refl _),
          by omega, hext, hw1, hs1, hnp1, hnk1, by rw [he1v, hsum1]; omega,
          hM1, by rw [he1v]; exact hG1.skip hnd, by omega, hE1, hF1, hpc1, s1, s2, s3, s4,
          by omega, by omega, by omega⟩, ?_⟩
        simp [wx, tup]; omega
    · have hge : Es.length ≤ e.val := by
        have : ¬ e.val < v.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      have hie : e.val = Es.length := by omega
      rw [hie, List.take_of_length_le (by simp [ew])] at hc1
      exact ⟨M1, heap1, a1, rfl, by rw [hlen,← hie]; exact scan, hext, hw1, hs1, hnp1, hnk1, hc1, hM1, by rw [← hie]; exact hG1, by omega, hE1,
        hF1, hpc1, s1, s2, s3, s4, by omega, by omega, by omega⟩
  · exact ⟨M, heap, 0#usize, a, rfl, .start, by simp, heapExtends_refl _, hw, id, newPaths_refl heap,
      newKeysIn_refl _ _, by simp, h,
      GEdge.refl a Es _, by simp, hE, hFx, rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp⟩

end Lemma.Link.QueryClose
