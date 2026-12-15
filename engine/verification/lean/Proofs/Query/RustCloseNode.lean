module
public import Proofs.Query.RustClose
public import Proofs.Query.RustCanonWalkSmall
public import Proofs.Query.RustCloseKeys

/-! Part C10a of goal 5: the functions of the machine of `close` that make nodes and edges of the
global reads: `class_node`, the edge index (`machRep_edge`) and `class_edge`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Closure Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld

/-! ## `Machine::class_node` -/

/-- The fields of the machine that `class_node` and `node_of` keep. -/
def SameGraph (M M' : eval.query.machine.Machine) : Prop :=
  M'.out.closure = M.out.closure ∧ M'.out.edges = M.out.edges ∧ M'.out.givens = M.out.givens ∧
    M'.edge_index = M.edge_index ∧ M'.work = M.work

theorem sameGraph_refl (M : eval.query.machine.Machine) : SameGraph M M :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **`Machine::class_node`**: the node of the first root `R` of a class met in the global reads:
node 0 for the empty root, the node the index `classes` has for it, or a new node with the root
`R` and no entry. -/
theorem class_node_spec {nodes : List ir.program.Node} {vals : List eval.request.ReqVal}
    {heap : eval.heap.Heap} {ps : List Place} {M : eval.query.machine.Machine} {a : AClosed}
    (h : MachRep vals heap ps M a) (hw : WfHeap nodes heap) {W : eval.query.world.World}
    {w : World} (hsite : SiteSpec nodes W.ctx w) {root : Usize} {R : Key}
    (hR : PathRep heap root.val R)
    (hex : R ≠ [] → ∃ dd, w.ctx.evidence.site (Demand.zeroToOne R) = some dd)
    (hroom : heap.cells.val.length + R.length < Usize.max) (hroomN : a.nodes + 1 < Usize.max)
    (hroomC : M.classes.entries.val.length + 2 ≤ Usize.max) :
    eval.query.machine.Machine.class_node M W heap root ⦃ r =>
      r.2.2.1 = W ∧ HeapExtends heap r.2.2.2 ∧ WfHeap nodes r.2.2.2 ∧
      (CellsSmall heap → CellsSmall r.2.2.2) ∧ NewPaths heap r.2.2.2 ∧
      NewKeysIn heap r.2.2.2 (· <+: Demand.zeroToOne R) ∧
      r.2.2.2.cells.val.length ≤ heap.cells.val.length + R.length ∧ ClassWork false M heap root r.2.1 r.2.2.2 ∧ SameGraph M r.2.1 ∧
      r.2.1.nodes = M.nodes ∧
      r.2.1.classes.entries.val.length ≤ M.classes.entries.val.length + 1 ∧
      ∃ a', MachRep vals r.2.2.2 ps r.2.1 a' ∧ (a' = a ∨ a' = cNode a R none) ∧
        r.1.val < a'.nodes ∧ a'.base r.1.val = R ∧ a'.entry r.1.val = none ∧
        (R = [] → r.1.val = 0) ∧ (R ≠ [] → keyGet r.2.1.classes root.val 0 0 = some r.1.val) ⦄ := by
  obtain ⟨h0n, h0b, h0e⟩ := node0 h hw
  unfold eval.query.machine.Machine.class_node
  by_cases hr0 : root = 0#usize
  · have hRn : R = [] := (root_zero_iff hw hR).mp hr0
    simp only [hr0, ↓reduceIte]
    rw [spec_ok]
    refine ⟨rfl, heapExtends_refl _, hw, id, newPaths_refl heap, newKeysIn_refl _ _,
      Nat.le_add_right _ _,
      ⟨.refl,fun _ => .inl ⟨rfl,rfl⟩⟩, sameGraph_refl M, rfl, Nat.le_add_right _ _, a, h, Or.inl rfl, ?_,
      ?_, h0e, fun _ => rfl, fun h' => absurd hRn h'⟩
    · simpa using h0n
    · simpa [hRn] using h0b
  · have hRn : R ≠ [] := fun h' => hr0 ((root_zero_iff hw hR).mpr h')
    simp only [hr0, ↓reduceIte]
    step with get_spec M.classes (root, 0#usize, 0#usize) h.classesWf as ⟨o, ho⟩
    cases o with
    | some n =>
      rw [spec_ok]
      have hk : keyGet M.classes root.val 0 0 = some n.val := by simpa using ho.symm
      obtain ⟨-, -, hn0, x, hx, hxe, hxb⟩ := h.classesGet _ _ _ _ hk
      obtain ⟨h1, -, h3⟩ := h.out.ctx _ x hx
      refine ⟨rfl, heapExtends_refl _, hw, id, newPaths_refl heap, newKeysIn_refl _ _,
      Nat.le_add_right _ _,
        ⟨.refl,fun _ => .inl ⟨rfl,rfl⟩⟩, sameGraph_refl M, rfl, Nat.le_add_right _ _, a, h, Or.inl rfl, ?_, ?_,
        ?_, fun h' => absurd h' hRn, fun _ => hk⟩
      · rw [← h.out.nodes]; exact (List.getElem?_eq_some_iff.mp hx).1
      · rw [hxb] at h1; exact Lists.pathFun h1 _ hR
      · rw [hxe] at h3; cases he : a.entry n.val <;> simp_all [EntryRep]
    | none =>
      have hk : keyGet M.classes root.val 0 0 = none := by simpa using ho.symm
      step with Encode.path_segments_spec heap hw root R hR as ⟨segs, hsegs, _⟩
      step with (with_call (zero_to_one_new_spec heap hw root R hR hroom)) as
        ⟨one, heap1, normCall, hext1, hw1, hone, hlen1, hnp1, hnk1⟩
      have hnk1' : NewKeysIn heap heap1 (· <+: Demand.zeroToOne R) := by
        rw [← map_zeroToOne]; exact hnk1
      have hsm1 : CellsSmall heap → CellsSmall heap1 := cellsSmall_of_paths hext1 hnp1
      step with hsite heap1 one (Demand.zeroToOne R) hw1 (by rw [← map_zeroToOne]; exact hone) as
        ⟨o1, ho1, _⟩
      cases o1 with
      | none =>
        exfalso
        obtain ⟨dd, hdd⟩ := hex hRn
        simp [hdd] at ho1
      | some d =>
        have hR1 := pathRep_mono hext1 hR
        step with key_rows_spec heap1 hw1 root R hR1 as ⟨rows, _⟩
        have hcl : M.out.contexts.val.length < Usize.max := by rw [h.out.nodes]; omega
        obtain ⟨v1, hv1, hvv1⟩ := QuerySearch.vpush_ok M.out.contexts
          (⟨none, root, alloc.vec.Vec.len segs, d, rows⟩ : eval.query.machine.Context) hcl
        rw [hv1, bind_ok]
        step with (with_call idSet_new_spec) as ⟨is, newCall, his⟩
        have hpl : M.out.places.val.length < Usize.max := by rw [h.out.placesLen]; omega
        obtain ⟨v2, hv2, hvv2⟩ := QuerySearch.vpush_ok M.out.places is hpl
        rw [hv2, bind_ok]
        have hnew : ∀ e ∈ M.classes.entries.val,
            e.key ≠ (root, 0#usize, (0#usize : Usize)) := by
          intro e he hek
          have := keyGet_entry he
          rw [hek] at this
          simp [hk] at this
        step with (with_call (insert_spec M.classes (root, 0#usize, 0#usize)
          (alloc.vec.Vec.len M.out.contexts) h.classesWf (fun _ => hroomC))) as ⟨added, kt, insertCall, hins, hkt⟩
        have hget := keyGet_inserted hins
        have hlenc : (alloc.vec.Vec.len M.out.contexts).val = a.nodes := by
          simp [alloc.vec.Vec.len, h.out.nodes]
        have hctxR : ContextRep heap1 ps
            (⟨none, root, alloc.vec.Vec.len segs, d, rows⟩ : eval.query.machine.Context) R none :=
          ⟨hR1, by simp [alloc.vec.Vec.len, hsegs.length_eq], trivial⟩
        have hout := closedRep_addNode (closedRep_mono hext1 h.out) hctxR his hvv1 hvv2
        have hclen : kt.entries.val.length ≤ M.classes.entries.val.length + 1 := by
          rcases hins with ⟨-, -, he⟩ | ⟨-, -, he⟩
          · rw [he]; simp
          · rw [he]; omega
        refine ⟨hext1, hw1, hsm1, hnp1, hnk1', hlen1,
          ⟨((Writes.contexts (m := M) hv1).trans (.places newCall hv2)).trans (.classRoot insertCall),
            fun cap => .inr ⟨by
              obtain ⟨v,_,space,_⟩ := spec_imp_exists (segmentSpace hw hR (hext1.1.length_le.trans cap))
              exact ⟨v,space⟩,rootCopies hw hR hext1 hw1 ⟨_,hone⟩ normCall cap⟩⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, hclen, cNode a R none,
          ⟨hout, h.nodesWf, fun c b dd n hn => ?_, fun n x c hx hxe => ?_, hkt,
            fun r b dd n hn => ?_, fun n x hn0 hx hxe => ?_, h.edgesWf, h.edgesGet, ?_,
            fun q hq => ?_, fun r b dd n hn => ?_, h.edgesNd⟩, Or.inr rfl, ?_, ?_, ?_, fun h' => absurd h' hRn, fun _ => ?_⟩
        · obtain ⟨hb, hd, x, hx, hxe⟩ := h.nodesGet c b dd n hn
          exact ⟨hb, hd, x, by rw [hvv1]; exact getElem?_append_of hx, hxe⟩
        · rw [hvv1] at hx
          by_cases hn : n < M.out.contexts.val.length
          · rw [List.getElem?_append_left hn] at hx
            exact h.nodesAll n x c hx hxe
          · rw [List.getElem?_append_right (by omega)] at hx
            have : n - M.out.contexts.val.length = 0 := by
              have := (List.getElem?_eq_some_iff.mp hx).1
              simp at this
              omega
            rw [this] at hx
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
            subst hx
            cases hxe
        · rw [hget] at hn
          cases hold : keyGet M.classes r b dd with
          | some n0 =>
            rw [hold] at hn
            simp only [Option.some_or, Option.some.injEq] at hn
            subst hn
            obtain ⟨hb, hd, hn0, x, hx, hxe, hxb⟩ := h.classesGet r b dd n0 hold
            exact ⟨hb, hd, hn0, x, by rw [hvv1]; exact getElem?_append_of hx, hxe, hxb⟩
          | none =>
            rw [hold] at hn
            simp only [Option.none_or] at hn
            split at hn
            · rename_i hkey
              obtain ⟨hr, hb, hd⟩ := hkey
              simp only [Option.some.injEq] at hn
              subst hn
              refine ⟨by simpa using hb.symm, by simpa using hd.symm, ?_,
                (⟨none, root, alloc.vec.Vec.len segs, d, rows⟩ : eval.query.machine.Context), ?_, rfl,
                hr⟩
              · rw [hlenc]; omega
              · rw [hvv1]
                simp [alloc.vec.Vec.len]
            · cases hn
        · rw [hvv1] at hx
          rw [hget]
          by_cases hn : n < M.out.contexts.val.length
          · rw [List.getElem?_append_left hn] at hx
            rw [h.classesAll n x hn0 hx hxe]
            rfl
          · rw [List.getElem?_append_right (by omega)] at hx
            have hnl : n = M.out.contexts.val.length := by
              have := (List.getElem?_eq_some_iff.mp hx).1
              simp at this
              omega
            rw [hnl, Nat.sub_self] at hx
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
            subst hx
            have hn' : keyGet M.classes root.val 0 0 = none := hk
            simp only [hn', Option.none_or]
            simp [hnl, alloc.vec.Vec.len]
        · obtain ⟨x, hx, hxe, hxb⟩ := h.ctx0
          exact ⟨x, by rw [hvv1]; exact getElem?_append_of hx, hxe, hxb⟩
        · obtain ⟨s0, ys, h0, hys, hq0⟩ := h.work q hq
          exact ⟨s0, ys, by rw [hvv2]; exact getElem?_append_of h0, hys, hq0⟩
        · rw [hget] at hn
          cases hold : keyGet M.classes r b dd with
          | some n0 => exact h.classesNz r b dd n0 hold
          | none =>
            rw [hold] at hn
            simp only [Option.none_or] at hn
            split at hn
            · rename_i hkey
              rw [← hkey.1]
              exact fun h0 => hr0 (UScalar.eq_of_val_eq (by simpa using h0))
            · cases hn
        · rw [hlenc]; simp [cNode]
        · rw [hlenc]; simp [cNode]
        · rw [hlenc]; simp [cNode]
        · rw [hget, hk, hlenc]
          simp

/-! ## An edge made -/

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {x : α} (hx : x ∈ l1) : ∃ y ∈ l2, R x y := by
  induction h with
  | nil => cases hx
  | cons hr _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hr⟩
    · obtain ⟨y, hy, hxy⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {y : β} (hy : y ∈ l2) : ∃ x ∈ l1, R x y := by
  induction h with
  | nil => cases hy
  | cons hr _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self .., hr⟩
    · obtain ⟨x, hx, hxy⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

/-- **An edge made by the index of edges** (the end of `route` and of `class_edge`): the index takes
the key `(f, path, t)`; when it lacked it, the edge is pushed. The machine then stands for the
closure with the edge `(f, P, t)` made once. -/
theorem machRep_edge {nodes : List ir.program.Node} {vals : List eval.request.ReqVal}
    {heap : eval.heap.Heap} {ps : List Place} {M : eval.query.machine.Machine} {a : AClosed}
    (h : MachRep vals heap ps M a) (hw : WfHeap nodes heap) {f path t : Usize} {P : Key}
    (hP : PathRep heap path.val P) {i : Usize} {b : Bool} {kt : eval.table.KeyTable}
    (hins : Inserted M.edge_index (f, path, t) i (b, kt)) (hkt : WfKeyTable kt)
    {v : alloc.vec.Vec eval.query.machine.Edge}
    (hv : v.val = if b then M.out.edges.val ++ [⟨f, path, t⟩] else M.out.edges.val) :
    MachRep vals heap ps { M with out := { M.out with edges := v }, edge_index := kt }
      (cEdge a (f.val, P, t.val)) := by
  have hget := keyGet_inserted hins
  have hmemA : (f.val, P, t.val) ∈ a.edges ↔ keyGet M.edge_index f.val path.val t.val ≠ none := by
    rw [h.edgesGet]
    constructor
    · intro hm
      obtain ⟨x, hx, hf, hp, ht⟩ := forall₂_mem_right h.out.edges hm
      exact ⟨x, hx, hf, (hw.2.2.1 _ _ _ hp hP), ht⟩
    · rintro ⟨x, hx, hf, hp, ht⟩
      obtain ⟨y, hy, hf', hp', ht'⟩ := forall₂_mem_left h.out.edges hx
      have : y.2.1 = P := Lists.pathFun hp' _ (by rw [hp]; exact hP)
      have hy' : y = (f.val, P, t.val) := by
        obtain ⟨y1, y2, y3⟩ := y
        simp_all
      rw [← hy']
      exact hy
  have hedges : List.Forall₂ (EdgeRep heap) v.val (cEdge a (f.val, P, t.val)).edges := by
    rcases hins with ⟨rfl, hnew, -⟩ | ⟨rfl, ⟨e, he, hek⟩, rfl⟩
    · have hnot : (f.val, P, t.val) ∉ a.edges := by
        rw [hmemA]
        intro hk
        obtain ⟨e, he, h1, h2, h3⟩ := entry_of_keyGet hk
        exact hnew e he (Prod.ext (usize_ext h1) (Prod.ext (usize_ext h2) (usize_ext h3)))
      simp only [cEdge, hnot, ↓reduceIte, hv]
      exact List.rel_append h.out.edges (List.Forall₂.cons ⟨rfl, hP, rfl⟩ List.Forall₂.nil)
    · have hin : (f.val, P, t.val) ∈ a.edges := by
        rw [hmemA]
        have := keyGet_entry he
        rw [hek] at this
        exact this
      simp only [cEdge, hin, ↓reduceIte, hv, Bool.false_eq_true]
      exact h.out.edges
  refine ⟨⟨h.out.kind, h.out.nodes, h.out.placesLen, h.out.ctx, hedges, h.out.places,
    h.out.givens⟩, h.nodesWf, h.nodesGet, h.nodesAll, h.classesWf, h.classesGet, h.classesAll, hkt,
    fun f' p' t' => ?_, h.ctx0, h.work, h.classesNz, ?_⟩
  swap
  · simp only [cEdge]
    split
    · exact h.edgesNd
    · rename_i hn
      exact List.nodup_append.mpr ⟨h.edgesNd, List.nodup_singleton _,
        fun x hx y hy hxy => hn (by rw [List.mem_singleton.mp hy] at hxy; exact hxy ▸ hx)⟩
  dsimp only
  rw [hget]
  by_cases hk : f.val = f' ∧ path.val = p' ∧ t.val = t'
  · obtain ⟨rfl, rfl, rfl⟩ := hk
    simp only [and_self, ↓reduceIte, ne_eq]
    constructor
    · intro _
      rcases hins with ⟨rfl, -, -⟩ | ⟨rfl, ⟨e, he, hek⟩, -⟩
      · exact ⟨⟨f, path, t⟩, by rw [hv]; simp, rfl, rfl, rfl⟩
      · have hne : keyGet M.edge_index f.val path.val t.val ≠ none := by
          have := keyGet_entry he
          rw [hek] at this
          exact this
        obtain ⟨x, hx, hxx⟩ := (h.edgesGet f.val path.val t.val).mp hne
        exact ⟨x, by rw [hv]; simpa using hx, hxx⟩
    · intro _
      cases keyGet M.edge_index f.val path.val t.val <;> simp
  · simp only [hk, ↓reduceIte, Option.or_none]
    rw [h.edgesGet]
    constructor
    · rintro ⟨x, hx, hxx⟩
      exact ⟨x, by rw [hv]; split <;> simp [hx], hxx⟩
    · rintro ⟨x, hx, hf, hp, ht⟩
      refine ⟨x, ?_, hf, hp, ht⟩
      rw [hv] at hx
      split at hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact absurd ⟨hf, hp, ht⟩ hk
      · exact hx

/-! ## `Machine::class_edge` -/

/-- **`Machine::class_edge`**: the nodes `f`, `t` of the first roots `RF`, `RT` of two classes met
in the global reads (`class_node` twice), and the edge `(f, P, t)` made once. -/
theorem class_edge_spec {nodes : List ir.program.Node} {vals : List eval.request.ReqVal}
    {heap : eval.heap.Heap} {ps : List Place} {M : eval.query.machine.Machine} {a : AClosed}
    (h : MachRep vals heap ps M a) (hw : WfHeap nodes heap) {W : eval.query.world.World}
    {w : World} (hsite : SiteSpec nodes W.ctx w) {fr path tt : Usize} {RF P RT : Key}
    (hF : PathRep heap fr.val RF) (hP : PathRep heap path.val P) (hT : PathRep heap tt.val RT)
    (hexF : RF ≠ [] → ∃ dd, w.ctx.evidence.site (Demand.zeroToOne RF) = some dd)
    (hexT : RT ≠ [] → ∃ dd, w.ctx.evidence.site (Demand.zeroToOne RT) = some dd)
    (hroom : heap.cells.val.length + RF.length + RT.length < Usize.max)
    (hroomN : a.nodes + 2 < Usize.max) (hroomC : M.classes.entries.val.length + 3 ≤ Usize.max)
    (hroomE : M.edge_index.entries.val.length + 2 ≤ Usize.max)
    (hroomV : M.out.edges.val.length < Usize.max) :
    eval.query.machine.Machine.class_edge M W heap fr path tt ⦃ r =>
      r.2.1 = W ∧ HeapExtends heap r.2.2 ∧ WfHeap nodes r.2.2 ∧
      (CellsSmall heap → CellsSmall r.2.2) ∧ NewPaths heap r.2.2 ∧
      NewKeysIn heap r.2.2 (fun k => k <+: Demand.zeroToOne RF ∨ k <+: Demand.zeroToOne RT) ∧
      r.2.2.cells.val.length ≤ heap.cells.val.length + RF.length + RT.length ∧
      r.1.out.closure = M.out.closure ∧ r.1.out.givens = M.out.givens ∧ r.1.work = M.work ∧
      r.1.nodes = M.nodes ∧
      EdgeWork false M W heap fr path tt r.1 r.2.2 ∧
      r.1.classes.entries.val.length ≤ M.classes.entries.val.length + 2 ∧
      r.1.edge_index.entries.val.length ≤ M.edge_index.entries.val.length + 1 ∧
      r.1.out.edges.val.length ≤ M.out.edges.val.length + 1 ∧
      ∃ (a1 a2 : AClosed) (f t : Nat), (a1 = a ∨ a1 = cNode a RF none) ∧ (a2 = a1 ∨ a2 = cNode a1 RT none) ∧
        MachRep vals r.2.2 ps r.1 (cEdge a2 (f, P, t)) ∧
        f < a2.nodes ∧ a2.base f = RF ∧ a2.entry f = none ∧ (RF = [] → f = 0) ∧
        t < a2.nodes ∧ a2.base t = RT ∧ a2.entry t = none ∧ (RT = [] → t = 0) ∧
        (∀ n, n < a.nodes → a2.base n = a.base n ∧ a2.entry n = a.entry n) ⦄ := by
  unfold eval.query.machine.Machine.class_edge
  step with (with_call (class_node_spec h hw hsite hF hexF (by omega) (by omega) (by omega))) as
    ⟨f, M1, W1, heap1, firstCall, hW1, hext1, hw1, hs1, hnp1, hnk1, hc1, firstWork, hg1, hn1, hcl1, a1, h1, ha1, hf1, hfb, hfe, hf0, hcg1⟩
  have hgrow1 : a.nodes ≤ a1.nodes ∧ a1.nodes ≤ a.nodes + 1 := by
    rcases ha1 with rfl | rfl <;> simp [cNode]
  have hkeep1 : ∀ n, n < a.nodes → a1.base n = a.base n ∧ a1.entry n = a.entry n := by
    intro n hn
    rcases ha1 with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · simp [cNode, Function.update_of_ne (Nat.ne_of_lt hn)]
  subst hW1
  step with (with_call (class_node_spec h1 hw1 hsite (pathRep_mono hext1 hT) hexT (by omega) (by omega)
    (by omega))) as ⟨t, M2, W2, heap2, secondCall, hW2, hext2, hw2, hs2, hnp2, hnk2, hc2, secondWork, hg2, hn2, hcl2, a2, h2, ha2, ht2, htb, hte,
      ht0, hcg2⟩
  subst hW2
  have hgrow2 : a1.nodes ≤ a2.nodes ∧ a2.nodes ≤ a1.nodes + 1 := by
    rcases ha2 with rfl | rfl <;> simp [cNode]
  have hkeep2 : ∀ n, n < a1.nodes → a2.base n = a1.base n ∧ a2.entry n = a1.entry n := by
    intro n hn
    rcases ha2 with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · simp [cNode, Function.update_of_ne (Nat.ne_of_lt hn)]
  obtain ⟨g1a, g1b, g1c, g1d, g1e⟩ := hg1
  obtain ⟨g2a, g2b, g2c, g2d, g2e⟩ := hg2
  have hP2 : PathRep heap2 path.val P := pathRep_mono (heapExtends_trans hext1 hext2) hP
  have hEi : M2.edge_index = M.edge_index := g2d.trans g1d
  have hEv : M2.out.edges = M.out.edges := g2b.trans g1b
  step with (with_call (insert_spec M2.edge_index (f, path, t) (alloc.vec.Vec.len M2.out.edges) h2.edgesWf
    (fun _ => by rw [hEi]; exact hroomE))) as ⟨b, kt, edgeCall, hins, hkt⟩
  have hfin : ∀ (v : alloc.vec.Vec eval.query.machine.Edge),
      v.val = (if b then M2.out.edges.val ++ [⟨f, path, t⟩] else M2.out.edges.val) →
      MachRep vals heap2 ps { M2 with out := { M2.out with edges := v }, edge_index := kt }
        (cEdge a2 (f.val, P, t.val)) := fun v hv => machRep_edge h2 hw2 hP2 hins hkt hv
  have hklen : kt.entries.val.length ≤ M.edge_index.entries.val.length + 1 := by
    rw [← hEi]
    rcases hins with ⟨-, -, he⟩ | ⟨-, -, he⟩
    · rw [he]; simp
    · rw [he]; omega
  have hft : f.val < a2.nodes ∧ a2.base f.val = RF ∧ a2.entry f.val = none := by
    obtain ⟨e1, e2⟩ := hkeep2 f.val hf1
    exact ⟨by omega, e1.trans hfb, e2.trans hfe⟩
  have hkeep : ∀ n, n < a.nodes → a2.base n = a.base n ∧ a2.entry n = a.entry n := by
    intro n hn
    obtain ⟨e1, e2⟩ := hkeep1 n hn
    obtain ⟨e3, e4⟩ := hkeep2 n (by omega)
    exact ⟨e3.trans e1, e4.trans e2⟩
  have hnk : NewKeysIn heap heap2
      (fun k => k <+: Demand.zeroToOne RF ∨ k <+: Demand.zeroToOne RT) :=
    newKeysIn_trans hext2 (newKeysIn_mono (fun _ h => Or.inl h) hnk1)
      (newKeysIn_mono (fun _ h => Or.inr h) hnk2)
  cases b with
  | true =>
    simp only [↓reduceIte]
    obtain ⟨v, hv, hvv⟩ := QuerySearch.vpush_ok M2.out.edges
      (⟨f, path, t⟩ : eval.query.machine.Edge) (by rw [hEv]; exact hroomV)
    rw [hv, bind_ok, spec_ok]
    dsimp only
    refine ⟨by simp, heapExtends_trans hext1 hext2, hw2, fun h0 => hs2 (hs1 h0),
      newPaths_trans hext2.1 hnp1 hnp2, hnk, by omega, g2a.trans g1a, g2c.trans g1c,
      g2e.trans g1e, hn2.trans hn1,
      ⟨f,t,M1,heap1,M2,firstCall,firstWork,secondCall,secondWork,
        ⟨.edge edgeCall (by simpa using hvv),true,kt,v,edgeCall,hv,rfl⟩,hext2⟩,
      by omega, hklen, by rw [hvv, hEv]; simp, a1, a2, f.val, t.val,
      ha1, ha2, hfin v (by simpa using hvv), hft.1, hft.2.1, hft.2.2, hf0, ht2, htb, hte, ht0, hkeep⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    have := hfin M2.out.edges (by simp)
    refine ⟨by simp, heapExtends_trans hext1 hext2, hw2, fun h0 => hs2 (hs1 h0),
      newPaths_trans hext2.1 hnp1 hnp2, hnk, by omega, g2a.trans g1a, g2c.trans g1c,
      g2e.trans g1e, hn2.trans hn1,
      ⟨f,t,M1,heap1,M2,firstCall,firstWork,secondCall,secondWork,
        ⟨.edge edgeCall (by simp),false,kt,M2.out.edges,edgeCall,rfl,rfl⟩,hext2⟩,
      by omega, hklen, by rw [hEv]; omega, a1, a2, f.val, t.val,
      ha1, ha2, this, hft.1, hft.2.1, hft.2.2, hf0, ht2, htb, hte, ht0, hkeep⟩

end Lemma.Link.QueryClose
