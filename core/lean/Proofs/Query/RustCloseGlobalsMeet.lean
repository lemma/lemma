module
public import Proofs.Query.RustCloseNeeded
public import Proofs.Query.RustCloseWork

/-! Part C10a of goal 5, run 3: **the last loop of `Machine::globals`**: each place followed of the
global reads is met in the class node of its innermost root (node 0 for the empty root). The world
is kept; the closure grows by class nodes (no entry) and meets only (`GMeet`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld

/-- The pairs `met` of the Rust (a root path id, a place id) as the Lean roots and places. -/
def MetRep (heap : eval.heap.Heap) (ps : List Place) (met : List (Usize × Usize))
    (ms : List (Key × Place)) : Prop :=
  List.Forall₂ (fun (x : Usize × Usize) (m : Key × Place) => PathRep heap x.1.val m.1 ∧
    ps[x.2.val]? = some m.2) met ms

theorem metRep_mono {heap heap' : eval.heap.Heap} (he : HeapExtends heap heap') {ps : List Place}
    {met : List (Usize × Usize)} {ms : List (Key × Place)} (h : MetRep heap ps met ms) :
    MetRep heap' ps met ms :=
  h.imp fun _ _ hx => ⟨pathRep_mono he hx.1, hx.2⟩

theorem entryBase_nodeNone {a : AClosed} (h : EntryBase a) (B : Key) :
    EntryBase (cNode a B none) := by
  intro n π hn hen
  by_cases hna : n = a.nodes
  · subst hna; simp [cNode] at hen
  · have hn' : n < a.nodes := by simp [cNode] at hn; omega
    simp only [cNode, Function.update_of_ne hna] at hen ⊢
    exact h n π hn' hen

/-- **What the meets of the global reads do to the closure, from `a` to `a'`, for the pairs `ms`
met so far**: every pair met in a node of its root with no entry (node 0 for the empty root); the
nodes of `a` kept with their places as a prefix; each new node a node of a root of `ms` with no
entry; every place of `a'` one of `a` or a place of `ms` in a node of its root with no entry; the
edges, `given`s and kind kept. -/
structure GMeet (a : AClosed) (ms : List (Key × Place)) (a' : AClosed) : Prop where
  met : ∀ m ∈ ms, ∃ n, n < a'.nodes ∧ a'.base n = m.1 ∧ a'.entry n = none ∧ (m.1 = [] → n = 0) ∧
    m.2 ∈ a'.places n
  old : a.nodes ≤ a'.nodes ∧ ∀ n, n < a.nodes → a'.base n = a.base n ∧ a'.entry n = a.entry n ∧
    a.places n <+: a'.places n
  fresh : ∀ n, a.nodes ≤ n → n < a'.nodes → a'.entry n = none ∧ ∃ m ∈ ms, a'.base n = m.1
  places : ∀ n π, π ∈ a'.places n → π ∈ a.places n ∨
    ∃ m ∈ ms, π = m.2 ∧ a'.base n = m.1 ∧ a'.entry n = none ∧ (m.1 = [] → n = 0)
  same : a'.edges = a.edges ∧ a'.givens = a.givens ∧ a'.kind = a.kind
  beyond : ∀ n, a'.nodes ≤ n → a'.places n = a.places n

theorem GMeet.refl (a : AClosed) : GMeet a [] a :=
  ⟨fun _ h => absurd h (by simp), ⟨le_rfl, fun _ _ => ⟨rfl, rfl, List.prefix_refl _⟩⟩,
    fun n h1 h2 => absurd h2 (by omega), fun _ _ h => Or.inl h, ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- One more pair: its class node (made or found) and the meet. -/
theorem GMeet.snoc {a a1 a2 : AClosed} {ms : List (Key × Place)} {R : Key} {π : Place} {n : Nat}
    (h : GMeet a ms a1) (ha2 : a2 = a1 ∨ a2 = cNode a1 R none) (hn : n < a2.nodes)
    (hb : a2.base n = R) (he : a2.entry n = none) (h0 : R = [] → n = 0) :
    GMeet a (ms ++ [(R, π)]) (cMeet a2 n π) := by
  have hkeep : ∀ k, k < a1.nodes → a2.base k = a1.base k ∧ a2.entry k = a1.entry k ∧
      a2.places k = a1.places k := by
    intro k hk
    rcases ha2 with rfl | rfl
    · exact ⟨rfl, rfl, rfl⟩
    · have : k ≠ a1.nodes := by omega
      simp [cNode, Function.update_of_ne this]
  have hnodes : a1.nodes ≤ a2.nodes := by rcases ha2 with rfl | rfl <;> simp [cNode]
  have hmeetP : ∀ k σ, σ ∈ (cMeet a2 n π).places k → σ ∈ a2.places k ∨ (k = n ∧ σ = π) := by
    intro k σ hσ
    by_cases hk : k = n
    · subst hk
      simp only [cMeet, Function.update_self] at hσ
      split at hσ
      · exact Or.inl hσ
      · rcases List.mem_append.mp hσ with h' | h'
        · exact Or.inl h'
        · simp at h'; exact Or.inr ⟨rfl, h'⟩
    · simp only [cMeet, Function.update_of_ne hk] at hσ
      exact Or.inl hσ
  have hmeetSub : ∀ k, a2.places k <+: (cMeet a2 n π).places k := by
    intro k
    by_cases hk : k = n
    · subst hk
      simp only [cMeet, Function.update_self]
      split
      · exact List.prefix_refl _
      · exact List.prefix_append _ _
    · simp [cMeet, Function.update_of_ne hk]
  have hπ : π ∈ (cMeet a2 n π).places n := by
    simp only [cMeet, Function.update_self]
    split
    · assumption
    · simp
  refine ⟨?_, ⟨?_, fun k hk => ?_⟩, fun k h1 h2 => ?_, fun k σ hσ => ?_, ?_, ?_⟩
  · intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨k, hk, hkb, hke, hk0, hkp⟩ := h.met m hm
      obtain ⟨e1, e2, e3⟩ := hkeep k hk
      refine ⟨k, by simp [cMeet]; omega, ?_, ?_, hk0, ?_⟩
      · simp only [cMeet]; rw [e1]; exact hkb
      · simp only [cMeet]; rw [e2]; exact hke
      · exact (hmeetSub k).subset (by rw [e3]; exact hkp)
    · simp only [List.mem_singleton] at hm
      subst hm
      exact ⟨n, by simp [cMeet]; exact hn, by simp [cMeet, hb], by simp [cMeet, he], h0, hπ⟩
  · simp only [cMeet]; have := h.old.1; omega
  · obtain ⟨e1, e2, e3⟩ := h.old.2 k hk
    obtain ⟨f1, f2, f3⟩ := hkeep k (by have := h.old.1; omega)
    refine ⟨by simp only [cMeet]; rw [f1, e1], by simp only [cMeet]; rw [f2, e2], ?_⟩
    exact e3.trans (by rw [← f3]; exact hmeetSub k)
  · simp only [cMeet] at h2 ⊢
    by_cases hk1 : k < a1.nodes
    · obtain ⟨f1, f2, -⟩ := hkeep k hk1
      obtain ⟨g1, m, hm, g2⟩ := h.fresh k h1 hk1
      exact ⟨by rw [f2]; exact g1, m, List.mem_append_left _ hm, by rw [f1]; exact g2⟩
    · rcases ha2 with rfl | rfl
      · exact absurd h2 hk1
      · have hk : k = a1.nodes := by simp [cNode] at h2; omega
        subst hk
        exact ⟨by simp [cNode], (R, π), by simp, by simp [cNode]⟩
  · have hall : ∀ k, (a2.places k = a1.places k ∧ a2.base k = a1.base k ∧
        a2.entry k = a1.entry k) ∨ a2.places k = [] := by
      intro k
      rcases ha2 with rfl | rfl
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · by_cases hk : k = a1.nodes
        · subst hk; right; simp [cNode]
        · left; simp [cNode, Function.update_of_ne hk]
    rcases hmeetP k σ hσ with hσ | ⟨rfl, rfl⟩
    · rcases hall k with ⟨f3, f1, f2⟩ | f3
      · rw [f3] at hσ
        rcases h.places k σ hσ with h' | ⟨m, hm, e1, e2, e3, e4⟩
        · exact Or.inl h'
        · exact Or.inr ⟨m, List.mem_append_left _ hm, e1, by simp only [cMeet]; rw [f1]; exact e2,
            by simp only [cMeet]; rw [f2]; exact e3, e4⟩
      · rw [f3] at hσ; simp at hσ
    · exact Or.inr ⟨(R, σ), by simp, rfl, by simp [cMeet, hb], by simp [cMeet, he], h0⟩
  · obtain ⟨e1, e2, e3⟩ := h.same
    refine ⟨?_, ?_, ?_⟩ <;> rcases ha2 with rfl | rfl <;> simp [cMeet, cNode, e1, e2, e3]
  · intro k hk
    have hk2 : a2.nodes ≤ k := by simpa [cMeet] using hk
    have hkn : k ≠ n := by omega
    simp only [cMeet, Function.update_of_ne hkn]
    rcases ha2 with rfl | rfl
    · exact h.beyond k hk2
    · have hk1 : k ≠ a1.nodes := by simp [cNode] at hk2; omega
      simp only [cNode, Function.update_of_ne hk1]
      exact h.beyond k (by simp [cNode] at hk2; omega)

/-- The state of the last loop of `globals` after `i` pairs. -/
structure GMInv (nodes : List ir.program.Node) (vals : List eval.request.ReqVal) (w : World)
    (T : List Key) (ps : List Place) (M : eval.query.machine.Machine) (a : AClosed)
    (heap0 : eval.heap.Heap) (ms : List (Key × Place)) (W : eval.query.world.World) (met : MetPairs)
    (q : eval.query.machine.Machine × eval.query.world.World × eval.heap.Heap × Usize) : Prop where
  world : q.2.1 = W
  scan : MeetScan false met W M heap0 q.2.2.2.val q.1 q.2.2.1
  ext : HeapExtends heap0 q.2.2.1
  wf : WfHeap nodes q.2.2.1
  small : CellsSmall heap0 → CellsSmall q.2.2.1
  paths : NewPaths heap0 q.2.2.1
  keys : NewKeysIn heap0 q.2.2.1 (fun k => ∃ m ∈ ms, k <+: Demand.zeroToOne m.1)
  cells : q.2.2.1.cells.val.length ≤ heap0.cells.val.length +
    ((ms.take q.2.2.2.val).map (·.1.length)).sum
  idx : q.2.2.2.val ≤ ms.length
  rep : ∃ a1, MachRep vals q.2.2.1 ps q.1 a1 ∧ GMeet a (ms.take q.2.2.2.val) a1 ∧
    a1.nodes ≤ a.nodes + q.2.2.2.val ∧ EntryBase a1 ∧ NodesFixed w T a1 ∧
    WorkMet ps M.work.val q.1.work.val a a1 ∧ q.1.work.val.length ≤ M.work.val.length + q.2.2.2.val
  classes : q.1.classes.entries.val.length ≤ M.classes.entries.val.length + q.2.2.2.val
  same : q.1.nodes = M.nodes ∧ q.1.out.closure = M.out.closure ∧ q.1.out.edges = M.out.edges ∧
    q.1.out.givens = M.out.givens ∧ q.1.edge_index = M.edge_index

theorem sum_take_succ {ms : List (Key × Place)} {i : Nat} (h : i < ms.length) :
    ((ms.take (i + 1)).map (·.1.length)).sum = ((ms.take i).map (·.1.length)).sum +
      (ms[i]'h).1.length := by
  have h' : i < (ms.map (·.1.length)).length := by simpa using h
  rw [List.map_take, List.map_take, List.sum_take_succ _ _ h']
  simp

theorem sum_take_le (ms : List (Key × Place)) (i : Nat) :
    ((ms.take i).map (·.1.length)).sum ≤ (ms.map (·.1.length)).sum := by
  have := List.sum_take_add_sum_drop (ms.map (·.1.length)) i
  rw [List.map_take]
  omega

/-- **The last loop of `globals`**: each pair `(R, π)` of `ms` met in the class node of `R`; the
world kept; the closure after `GMeet`. -/
theorem globals_meet_spec {nodes : List ir.program.Node} {vals : List eval.request.ReqVal}
    {w : World} {T : List Key} {heap : eval.heap.Heap} {ps : List Place}
    {M : eval.query.machine.Machine} {a : AClosed} (h : MachRep vals heap ps M a)
    (hw : WfHeap nodes heap) (hnd : ps.Nodup) (hE : EntryBase a) (hFx : NodesFixed w T a)
    {W : eval.query.world.World} (hsite : SiteSpec nodes W.ctx w)
    (met : alloc.vec.Vec (Usize × Usize)) {ms : List (Key × Place)}
    (hm : MetRep heap ps met.val ms)
    (hsiteR : ∀ m ∈ ms, m.1 ≠ [] → ∃ dd, w.ctx.evidence.site (Demand.zeroToOne m.1) = some dd)
    (hfixR : ∀ m ∈ ms, FixedIn w T m.1.length m.1 ∧ (m.1 = [] ∨ RootAt m.1 m.1.length))
    (hroomH : ∀ heap', HeapExtends heap heap' → WfHeap nodes heap' →
      (CellsSmall heap → CellsSmall heap') → NewKeysIn heap heap' (fun k => ∃ m ∈ ms, k <+: Demand.zeroToOne m.1) →
      ∀ m ∈ ms, heap'.cells.val.length + m.1.length < Usize.max)
    (hroomN : a.nodes + ms.length + 1 < Usize.max)
    (hroomC : M.classes.entries.val.length + ms.length + 2 ≤ Usize.max)
    (hroomP : ps.length + 2 ≤ Usize.max)
    (hroomW : M.work.val.length + ms.length < Usize.max) :
    eval.query.machine.Machine.globals_loop3 M W heap met 0#usize ⦃ r => ∃ M' heap' a',
      r = (M', tup W heap') ∧ MeetScan false met W M heap met.val.length M' heap' ∧ HeapExtends heap heap' ∧ WfHeap nodes heap' ∧
      (CellsSmall heap → CellsSmall heap') ∧ NewPaths heap heap' ∧
      NewKeysIn heap heap' (fun k => ∃ m ∈ ms, k <+: Demand.zeroToOne m.1) ∧
      heap'.cells.val.length ≤ heap.cells.val.length + (ms.map (·.1.length)).sum ∧
      MachRep vals heap' ps M' a' ∧ GMeet a ms a' ∧ a'.nodes ≤ a.nodes + ms.length ∧
      EntryBase a' ∧ NodesFixed w T a' ∧
      WorkMet ps M.work.val M'.work.val a a' ∧ M'.work.val.length ≤ M.work.val.length + ms.length ∧
      M'.classes.entries.val.length ≤ M.classes.entries.val.length + ms.length ∧
      M'.nodes = M.nodes ∧ M'.out.closure = M.out.closure ∧ M'.out.edges = M.out.edges ∧
      M'.out.givens = M.out.givens ∧ M'.edge_index = M.edge_index ⦄ := by
  have hlen : met.val.length = ms.length := hm.length_eq
  unfold eval.query.machine.Machine.globals_loop3
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.machine.Machine × eval.query.world.World × eval.heap.Heap ×
      Usize => ms.length - q.2.2.2.val)
    (inv := GMInv nodes vals w T ps M a heap ms W met)
  · rintro ⟨M1, W1, heap1, i⟩ I
    obtain ⟨hW1, scan, hext, hw1, hs1, hnp1, hnk1, hc1, hil, ⟨a1, hM1, hG1, hn1, hE1, hF1, hWM, hxl⟩,
      hcl1, ⟨s1, s2, s3, s4, s5⟩⟩ := I
    dsimp only at *
    subst hW1
    unfold eval.query.machine.Machine.globals_loop3.body
    by_cases hlt : i < alloc.vec.Vec.len met
    · have hlt' : i.val < ms.length := by
        have : i.val < met.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simp only [hlt, ↓reduceIte]
      have hml : i.val < met.val.length := by omega
      obtain ⟨⟨root, c⟩, hrc⟩ : ∃ x, met.val[i.val]? = some x :=
        ⟨_, List.getElem?_eq_getElem hml⟩
      obtain ⟨⟨R, π⟩, hRπ⟩ : ∃ m, ms[i.val]? = some m := ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hrep := List.forall₂_iff_get.mp hm
      obtain ⟨hR, hπ⟩ : PathRep heap root.val R ∧ ps[c.val]? = some π := by
        have := List.Forall₂.get hm (by omega) hlt'
        rw [List.getElem?_eq_some_iff] at hrc hRπ
        obtain ⟨_, hrc⟩ := hrc
        obtain ⟨_, hRπ⟩ := hRπ
        simp only [List.get_eq_getElem] at this
        rw [hrc, hRπ] at this
        exact this
      have hR1 : PathRep heap1 root.val R := pathRep_mono hext hR
      have hmR : (R, π) ∈ ms := List.mem_of_getElem? hRπ
      have hRi : (ms[i.val]'hlt').1.length = R.length := by
        rw [List.getElem?_eq_some_iff] at hRπ; obtain ⟨_, e⟩ := hRπ; rw [e]
      have hsum := sum_take_le ms i.val
      have hsum1 := sum_take_succ hlt'
      rw [hRi] at hsum1
      have hsumle := sum_take_le ms (i.val + 1)
      step with Lemma.Link.QueryWorld.index_usize_spec' hrc as ⟨root', c', hz⟩
      rename_i h2
      subst root' c'
      step with (with_call (class_node_spec hM1 hw1 hsite hR1 (hsiteR _ hmR) (hroomH heap1 hext hw1 hs1 hnk1 _ hmR)
        (by omega) (by omega))) as
        ⟨n, M2, W2, heap2, nodeCall, hW2, hext2, hw2, hs2, hnp2, hnk2, hc2, nodeWork, hg2, hn2, hcl2, a2, hM2, ha2, hnl, hnb,
          hne, hn0, hcg⟩
      clear hcg
      subst hW2
      obtain ⟨g1, g2, g3, g4, g5⟩ := hg2
      have ha2n : a2.nodes ≤ a1.nodes + 1 := by rcases ha2 with rfl | rfl <;> simp [cNode]
      step with (with_call (meet_spec hM2 hnd hnl hπ hroomP (by rw [g5]; omega))) as
        ⟨M3, meetCall, hM3, meetWrites, hsame3, hwork3⟩
      obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hsame3
      obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      replace hi1v : i1.val = i.val + 1 := by simpa using hi1v
      rw [hi1, bind_ok, spec_ok]
      dsimp only
      have htake : ms.take (i.val + 1) = ms.take i.val ++ [(R, π)] := by
        rw [List.take_add_one, hRπ]; rfl
      have hE2 : EntryBase a2 := by
        rcases ha2 with rfl | rfl
        · exact hE1
        · exact entryBase_nodeNone hE1 R
      have hF2 : NodesFixed w T a2 := by
        rcases ha2 with rfl | rfl
        · exact hF1
        · exact nodesFixed_node_none hF1 R
      have hcells2 : heap2.cells.val.length ≤ heap.cells.val.length +
          ((ms.take (i.val + 1)).map (·.1.length)).sum := by
        rw [hsum1]; omega
      have hWM2 : WorkMet ps M.work.val M2.work.val a a2 := by
        rw [g5]
        rcases ha2 with rfl | rfl
        · exact hWM
        · exact workMet_trans hWM (workMet_node _ _ _ _ _) (aExt_node _ _ _)
      have hWM3 : WorkMet ps M.work.val M3.work.val a (cMeet a2 n.val π) :=
        workMet_trans hWM2 (workMet_meet hnl hπ hwork3) (aExt_meet _ _ _)
      refine ⟨⟨rfl, by dsimp only; rw [hi1v]; exact .next scan hrc nodeCall nodeWork meetCall meetWrites hext2,
        heapExtends_trans hext hext2, hw2, fun h0 => hs2 (hs1 h0),
        newPaths_trans hext2.1 hnp1 hnp2,
        newKeysIn_trans hext2 hnk1 (newKeysIn_mono (fun _ hx => ⟨_, hmR, hx⟩) hnk2),
        by dsimp only; rw [hi1v]; exact hcells2, by dsimp only; omega, ⟨cMeet a2 n.val π, hM3, ?_, ?_,
        entryBase_meet hE2 _ _,
        nodesFixed_meet hF2 _ _ (Or.inr (by rw [hnb]; exact hfixR _ hmR)), ?_⟩, ?_, ?_⟩, by omega⟩
      · dsimp only; rw [hi1v, htake]
        exact GMeet.snoc hG1 ha2 hnl hnb hne hn0
      · dsimp only; simp only [cMeet]; rw [hi1v]; omega
      · refine ⟨hWM3, ?_⟩
        dsimp only
        rw [hwork3, g5, hi1v]
        split
        · omega
        · simp only [List.length_append, List.length_singleton]; omega
      · dsimp only; rw [t6, hi1v]; omega
      · dsimp only
        exact ⟨by rw [t5, hn2, s1], by rw [t1, g1, s2], by rw [t3, g2, s3],
          by rw [t4, g3, s4], by rw [t7, g4, s5]⟩
    · have hge : ms.length ≤ i.val := by
        have : ¬ i.val < met.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      have hi : i.val = ms.length := by omega
      rw [hi, List.take_length] at hG1 hc1
      rw [hi] at hn1 hcl1 hxl
      exact ⟨M1, heap1, a1, rfl, by rw [hlen,← hi]; exact scan, hext, hw1, hs1, hnp1, hnk1, hc1, hM1, hG1, hn1, hE1, hF1, hWM, hxl,
        hcl1, s1, s2, s3, s4, s5⟩
  · refine ⟨rfl, .start, heapExtends_refl _, hw, id, newPaths_refl heap, newKeysIn_refl _ _, by simp, by simp,
      ⟨a, h, GMeet.refl a, by simp, hE, hFx, workMet_refl _ _ _, by simp⟩, by simp, rfl, rfl, rfl,
      rfl, rfl⟩

end Lemma.Link.QueryClose
