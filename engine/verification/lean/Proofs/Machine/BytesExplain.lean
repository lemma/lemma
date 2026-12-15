module
public import Proofs.Machine.Bytes
public import Proofs.Machine.Explain
public import Proofs.Machine.BytesScan
public import Proofs.Machine.BytesStacks
public import Proofs.Bytes.Reads
public import Proofs.Machine.BytesStep

/-! Package M (the machine): the heap of `explain`, in bytes.

`explain` steps the rule of every entry it reaches once more, in the heap that `total` returned
(`explain_place_spec`: at most `explCost` cells for each entry). Its cost is at most
`16 + 4 * longest + 2 * largest` cells for each entry and the supplied values they read
(`explCost_sum_le`), so with `L = longest` the heap of `explain` has at most
`24912738987802596 + 4575068149514228 = 29487807137316824` cells: within the
`(2^63 - 1) / 192 = 48038396025285290` that the cells need at `cellBytes`
(`explain_cells_fit`). Its `lookups` are those of the heap of `total` (`explain_place_spec`: a rule
stepped again is done with the outcome of its entry, which is a cell of that heap, so it adds no
index, `step_done_lookups`), which are no more than its cells, within the `(2^63 - 1) / 336 =
27450512014448737` that they need at `keyedIndexBytes`. So every vector of the heap of `explain`
fits in bytes (`explain_bytes`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir

/-- The vectors of a well-formed heap with small cells fit in bytes when its cells do at
`cellBytes` and its `lookups` at `keyedIndexBytes`: every other vector has at most as many items as
the cells (or four times, or a range of a cell) of at most `cellBytes` bytes. -/
theorem heapBytes_of_cells_lookups {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (hsm : CellsSmall heap)
    (h : VecFits heap.cells.val.length cellBytes)
    (hl : VecFits heap.lookups.val.length keyedIndexBytes) :
    HeapBytes heap := by
  have hL := fun c hc => lens_le hw hsm (c := c) hc
  have hKI : ∀ L ∈ heap.lookups.val, KeyedIndexFits L := by
    intro L hL
    obtain ⟨i, r, v, hi, hs⟩ := hw.sized.2.2.1 L hL
    have hc := hsm _ (List.mem_of_getElem? hi)
    simp only [CellSmall] at hc
    exact hs.fits hc.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hch, -, hlk, hsz⟩ := hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hch
  obtain ⟨-, ⟨-, h9, -⟩, -⟩ := hlk
  obtain ⟨hs1, hs2, -, hci, hcw, hcd, hcr, hca, hce⟩ := hsz
  have hsl : ∀ {s n : Nat}, s ≤ max 16 (4 * n) → n ≤ heap.cells.val.length →
      VecFits s slotBytes := by
    intro s n hs hn
    unfold VecFits cellBytes at h
    unfold VecFits slotBytes
    omega
  have hB : ∀ b, b ≤ 24 → VecFits (max 65536 (2 ^ 51 + heap.cells.val.length)) b := by
    intro b hb
    unfold VecFits cellBytes isizeMax at h
    unfold VecFits isizeMax
    have : (2 * max 65536 (2 ^ 51 + heap.cells.val.length) + 4) * b ≤
        (2 * max 65536 (2 ^ 51 + heap.cells.val.length) + 4) * 24 := Nat.mul_le_mul_left _ hb
    omega
  have hk : chunkBytes ≤ cellBytes := by unfold chunkBytes cellBytes; omega
  have ht : tyBytes ≤ cellBytes := by unfold tyBytes cellBytes; omega
  have he : keyEntryBytes ≤ cellBytes := by unfold keyEntryBytes cellBytes; omega
  exact ⟨h, VecFits.mono h h1 hk, VecFits.mono h h2 hk,
    VecFits.mono h h3 hk, VecFits.mono h h4 hk, VecFits.mono h h5 hk, VecFits.mono h h6 hk,
    VecFits.mono h h7 ht, hl, VecFits.mono h h9 he, hsl hs1 le_rfl,
    hsl hs2 h9,
    chunksFit_of hci (fun c hc => (hL c hc).1) (hB idBytes (by unfold idBytes; omega)),
    chunksFit_of hcw (fun c hc => (hL c hc).2.1) (hB wordBytes (by unfold wordBytes; omega)),
    chunksFit_of hcd (fun c hc => (hL c hc).2.2.1) (hB dimBytes (by unfold dimBytes; omega)),
    chunksFit_of hcr (fun c hc => (hL c hc).2.2.2.1) (hB rowBytes (by unfold rowBytes; omega)),
    chunksFit_of hca (fun c hc => (hL c hc).2.2.2.2.1) (hB argBytes (by unfold argBytes; omega)),
    chunksFit_of hce (fun c hc => (hL c hc).2.2.2.2.2) (hB enclosingBytes
      (by unfold enclosingBytes; omega)), hKI⟩

/-- A sum of costs each at most `K` and the supplied value of its place. -/
theorem sum_le_supSum {c : Ctx} {f : Entry → Nat} {K : Nat} :
    ∀ {l : List Entry}, (∀ e ∈ l, f e ≤ K + suppliedCost c e.place) →
      (l.map f).sum ≤ K * l.length + supSum c l
  | [], _ => by simp [supSum]
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have h2 := sum_le_supSum (l := l) (fun e he => h e (List.mem_cons_of_mem a he))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, supSum] at h2 ⊢
    omega

/-- The cells that `explain` adds for the entries of an answer within a reference answer: at most
`16 + 4 * longest + 2 * largest` for each entry (`CostOk`, `ShapeCostOk`) and the supplied values
they read. -/
theorem explCost_sum_le {c : Ctx} {E es : List Entry} (hA : IsAnswer c es)
    (hsub : ∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) (hCost : CostOk c E) (hSh : ShapeCostOk E) :
    (es.map (explCost c)).sum ≤ (16 + 4 * longest + 2 * largest) * es.length + supSum c es := by
  refine sum_le_supSum fun e he => ?_
  have h1 := hCost es hA hsub e he
  obtain ⟨e', he', hpe⟩ := hsub e he
  have h2 := hSh e' he'
  rw [hpe] at h2
  unfold explCost
  omega

/-- The cells of the heap of `explain` after `total`, for an answer of reference within `longest`,
fit at `cellBytes`. -/
theorem explain_cells_fit {E es n : Nat} (hE : E ≤ longest) (hes : es ≤ E) {s1 s2 : Nat}
    (hs1 : s1 ≤ 2 ^ 40) (hs2 : s2 ≤ 2 ^ 40)
    (h : n ≤ 2 ^ 40 + 2 ^ 32 + 1 + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es + s1 + 3 * E +
      2 * (E * E) + ((16 + 4 * longest + 2 * largest) * es + s2)) :
    VecFits n cellBytes := by
  have hEE : E * E ≤ longest * longest := Nat.mul_le_mul hE hE
  unfold longest largest at *
  unfold VecFits cellBytes isizeMax
  omega

/-- `explain`, run on a place of the answer of `total` (as in `ExplainRefines`), returns a heap
whose cells fit in bytes, and whose every vector does when its `lookups` do. -/
theorem explain_bytes_of_lookups (hS : StepRefines) (hC : StepCursor)
    (hdet : ∀ c, Determinism c) (ctx : eval.context.Ctx) (heap heap1 : eval.heap.Heap) (c : Ctx)
    (L : Limits) (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place)
    (π : Place) (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hinit : InitialHeap heap)
    (hrepr : c.Representable) (hδ : c.δ = δRust) (hset : Setup c c.ann L)
    (hsw : eval.total ctx heap = .ok (memo, heap1))
    (hmem : MemoRep c ctx.program.exprs.nodes.val heap1 memo es)
    (hpl : PlaceRep ctx.program.exprs.nodes.val heap1 place π) (hentry : HasEntry es π) :
    ∃ xs heap2, eval.explain ctx heap1 memo place = .ok (xs, heap2) ∧
      VecFits heap2.cells.val.length cellBytes ∧
      (VecFits heap2.lookups.val.length keyedIndexBytes → HeapBytes heap2) := by
  obtain ⟨E, m2, h2, es2, ⟨hEl, hE30, hDB, hNum, hCost, hHas, hPC⟩, hev, -, hgrow, henv,
    hsub, -, -⟩ := total_run_cells hS hC hdet hrep hwf hinit hrepr hδ hset
  rw [hev] at hsw
  obtain ⟨hm1, hh1⟩ : m2 = memo ∧ h2 = heap1 := by simpa using hsw
  subst hm1 hh1
  have hes : es = es2 := memoRep_fun hmem henv.2.2.2.2.2.1
  subst hes
  have hmax := usizeMax_of hrepr
  have hA : IsAnswer c es := henv.2.2.2.2.2.2.1
  have hesl := entries_le hEl.1 hA hsub
  have hE : E.length ≤ longest := le_trans hEl.2.2.1 hset.planned.hlimit
  have hSh := shapeCostOk_answer hset hEl.1 hEl.placedIn
  have hSes := supSum_le_of_ref hA hsub (supSum_le hset hrepr hEl.1 hEl.placedIn)
  have hcost := explCost_sum_le hA hsub hCost hSh
  have hEE : E.length * E.length ≤ longest * longest := Nat.mul_le_mul hE hE
  have F : WalkFix ctx c L m2 es E h2 :=
    { step := hS, det := hdet c, ansE := hEl.1, allE := hEl.placedIn, db := hDB, num := hNum,
      has := hHas, sub := hsub, env := henv,
      room := by unfold longest largest at *; omega,
      small := by unfold longest at hE; omega }
  obtain ⟨⟨xs, heap2⟩, hr, hwf2, hcs2, hcells2, -⟩ :=
    spec_imp_exists (explain_place_spec F place hpl hentry)
  have hex : eval.explain ctx h2 m2 place = ok (xs, heap2) := by
    unfold eval.explain
    exact hr
  have hfit : VecFits heap2.cells.val.length cellBytes :=
    explain_cells_fit hE hesl hSes hSes (by simp only at hcells2; omega)
  exact ⟨xs, heap2, hex, hfit, fun hl => heapBytes_of_cells_lookups hwf2 hcs2 hfit hl⟩

/-- `explain`, run on a place of the answer of `total`, returns a heap whose vectors fit in bytes: its
cells by `explain_cells_fit`, its `lookups` as those of the heap of `total`. -/
theorem explain_bytes (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) :
    ExplainBytes := by
  intro ctx heap heap1 c L memo es place π hrep hwf hinit hrepr hδ hset hsw hmem hpl hentry
  obtain ⟨E, m2, h2, es2, ⟨hEl, hE30, hDB, hNum, hCost, hHas, hPC⟩, hev, -, hgrow, henv,
    hsub, -, -⟩ := total_run_cells hS hC hdet hrep hwf hinit hrepr hδ hset
  rw [hev] at hsw
  obtain ⟨hm1, hh1⟩ : m2 = memo ∧ h2 = heap1 := by simpa using hsw
  subst hm1 hh1
  have hes : es = es2 := memoRep_fun hmem henv.2.2.2.2.2.1
  subst hes
  have hmax := usizeMax_of hrepr
  have hA : IsAnswer c es := henv.2.2.2.2.2.2.1
  have hesl := entries_le hEl.1 hA hsub
  have hE : E.length ≤ longest := le_trans hEl.2.2.1 hset.planned.hlimit
  have hSh := shapeCostOk_answer hset hEl.1 hEl.placedIn
  have hSes := supSum_le_of_ref hA hsub (supSum_le hset hrepr hEl.1 hEl.placedIn)
  have hcost := explCost_sum_le hA hsub hCost hSh
  have hEE : E.length * E.length ≤ longest * longest := Nat.mul_le_mul hE hE
  have F : WalkFix ctx c L m2 es E h2 :=
    { step := hS, det := hdet c, ansE := hEl.1, allE := hEl.placedIn, db := hDB, num := hNum,
      has := hHas, sub := hsub, env := henv,
      room := by unfold longest largest at *; omega,
      small := by unfold longest at hE; omega }
  obtain ⟨⟨xs, heap2⟩, hr, hwf2, hcs2, hcells2, hlk2, -⟩ :=
    spec_imp_exists (explain_place_spec F place hpl hentry)
  have hex : eval.explain ctx h2 m2 place = ok (xs, heap2) := by
    unfold eval.explain
    exact hr
  have hfit : VecFits heap2.cells.val.length cellBytes :=
    explain_cells_fit hE hesl hSes hSes (by simp only at hcells2; omega)
  have hw2 : WfHeap ctx.program.exprs.nodes.val h2 := henv.2.1.2.2.1
  have hlkc : h2.lookups.val.length ≤ h2.cells.val.length := hw2.lookups.2.1.1
  have hc2 : VecFits h2.cells.val.length keyedIndexBytes := vecFits_of_machine hE hesl (by omega)
  have hl : VecFits heap2.lookups.val.length keyedIndexBytes := by
    simp only at hlk2
    rw [hlk2]
    exact VecFits.mono hc2 hlkc le_rfl
  exact ⟨xs, heap2, hex, heapBytes_of_cells_lookups hwf2 hcs2 hfit hl⟩

/-! ## Every state of `explain`

The loop of the walk (`explain_place_loop0`) keeps the heap, the memo `seen`, the places, indices and
reads of the entries visited (`D`) and the stack; the loop over the reads of an entry
(`explain_place_loop0_loop0`) keeps `seen` and the stack; `order_by_keys` keeps an order of the
indices visited. The entries visited are distinct entries of the answer, the heap has at most the
cells of the heap of `total` and those of the entries visited, and its `lookups` are those of the
heap of `total`. -/

/-- The cells of the entries at distinct indices of an answer are at most those of all of its
entries. -/
theorem costAt_sum_le {c : Ctx} {es : List Entry} {D : List Nat} (hnd : D.Nodup)
    (hl : ∀ j ∈ D, j < es.length) :
    (D.map (costAt c es)).sum ≤ (es.map (explCost c)).sum := by
  have hs : D ⊆ List.range es.length := fun j hj => List.mem_range.mpr (hl j hj)
  obtain ⟨K', hp, hsb⟩ := hnd.subperm hs
  rw [← (hp.map _).sum_eq]
  have hr : (List.range es.length).map (costAt c es) = es.map (explCost c) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.length_map, List.length_range] at h1
    simp [costAt, List.getElem?_eq_getElem h1]
  rw [← hr]
  exact (hsb.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- The memo `seen` and the stack of a walk over the entries of an answer of at most `2 ^ 56`
entries fit in bytes. -/
theorem walk_bytes {v : List eval.outcome.Entry} {n : Nat} {seen : eval.outcome.Memo}
    {stack : eval.stacks.PlaceStack} {D S : List Nat} (hW : Walk v n seen stack D S)
    (hn : n ≤ 2 ^ 56) :
    (VecFits seen.entries.val.length entryBytes ∧ VecFits seen.slots.val.length slotBytes) ∧
      VecFits stack.items.val.length pendingBytes :=
  ⟨walk_seen_bytes hW hn, hW.2.1.bytes (by omega)⟩

/-- Every vector of a state of the walk of an explanation fits in bytes: the heap, the memo
`seen`, the places, indices and reads of the entries visited, and the stack. -/
def WalkFits (q : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec eval.outcome.Place ×
    alloc.vec.Vec Usize × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
    eval.stacks.PlaceStack) : Prop :=
  HeapBytes q.1 ∧
    (VecFits q.2.1.entries.val.length entryBytes ∧ VecFits q.2.1.slots.val.length slotBytes) ∧
    VecFits q.2.2.1.val.length placeBytes ∧ VecFits q.2.2.2.1.val.length slotBytes ∧
    (VecFits q.2.2.2.2.1.val.length chunkBytes ∧ ChunksFit q.2.2.2.2.1.val placeBytes) ∧
    VecFits q.2.2.2.2.2.items.val.length pendingBytes

/-- Every state of the walk of an explanation of an answer of places of the answer of reference, in
the heap of `total` (at most the cells that `total_run_cells` bounds), fits in bytes. -/
theorem walkInv_bytes {ctx : eval.context.Ctx} {c : Ctx} {memo : eval.outcome.Memo}
    {E es : List Entry} {h0 : eval.heap.Heap} {π : Place}
    {q : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec eval.outcome.Place ×
      alloc.vec.Vec Usize × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      eval.stacks.PlaceStack}
    (hdet : Determinism c) (hE : IsAnswer c E)
    (hR : ∀ e ∈ E, e.reads.length ≤ Lemma.Bytes.readsCap) (hEl : E.length ≤ longest)
    (hCost : CostOk c E) (hSh : ShapeCostOk E) (hSupE : supSum c E ≤ 2 ^ 40)
    (hA : IsAnswer c es) (hsub : ∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place)
    (hw0 : WfHeap ctx.program.exprs.nodes.val h0)
    (h0c : h0.cells.val.length ≤ 2 ^ 40 + 2 ^ 32 + 1 + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es.length +
      supSum c es + 3 * E.length + 2 * (E.length * E.length))
    (h : WalkInv ctx c memo es h0 π q) : WalkFits q := by
  obtain ⟨D, S, hW, -, hw, hcs, hlen, hind, hpl, hro, -, -, -, hlk⟩ := h
  have hesl := entries_le hE hA hsub
  have hn : es.length ≤ 2 ^ 56 := by unfold longest at hEl; omega
  have hDnd : D.Nodup := (List.nodup_append.mp hW.2.2.2.1).1
  have hDl : ∀ j ∈ D, j < es.length := fun j hj => hW.2.2.2.2.1 j (List.mem_append_left S hj)
  have hD : D.length ≤ es.length := nodup_length_le hDnd hDl
  have hsum := costAt_sum_le (c := c) hDnd hDl
  have hcost := explCost_sum_le hA hsub hCost hSh
  have hSes := supSum_le_of_ref hA hsub hSupE
  have hfit : VecFits q.1.cells.val.length cellBytes :=
    explain_cells_fit hEl hesl hSes hSes (by omega)
  have hlkc : h0.lookups.val.length ≤ h0.cells.val.length := hw0.lookups.2.1.1
  have hc0 : VecFits h0.cells.val.length keyedIndexBytes := vecFits_of_machine hEl hesl (by omega)
  have hl : VecFits q.1.lookups.val.length keyedIndexBytes := by
    rw [hlk]
    exact VecFits.mono hc0 hlkc le_rfl
  have hsmall : ∀ m, m ≤ es.length → ∀ b, b ≤ 24 → VecFits m b := by
    intro m hm b hb
    have : (2 * m + 4) * b ≤ (2 * m + 4) * 24 := Nat.mul_le_mul_left _ hb
    unfold longest at hEl
    unfold VecFits isizeMax
    omega
  refine ⟨heapBytes_of_cells_lookups hw hcs hfit hl, walk_seen_bytes hW hn,
    hsmall _ (by rw [hpl.length_eq]; exact hD) placeBytes (by unfold placeBytes; omega),
    hsmall _ (by rw [← List.length_map (f := fun x : Usize => x.val), hind]; exact hD) slotBytes
      (by unfold slotBytes; omega),
    ⟨hsmall _ (by rw [hro.length_eq]; exact hD) chunkBytes (by unfold chunkBytes; omega),
      fun rs hrs => ?_⟩, (walk_bytes hW hn).2⟩
  obtain ⟨j, -, e, he, hrep⟩ := Lemma.Bytes.forall₂_mem_left hro hrs
  have hem := List.mem_of_getElem? he
  obtain ⟨e', he', hp⟩ := hsub e hem
  have hr := (hdet es E hA hE e hem e' he' hp.symm).2
  rw [hrep.length_eq, hr]
  exact Lemma.Bytes.readsCap_fits (hR e' he')

/-- Every state of the loop over the reads of an entry in the walk of an explanation
(`explain_place_loop0_loop0`) has a memo `seen` and a stack that fit in bytes, for an answer of at
most `2 ^ 56` entries. -/
theorem readsInv_walk_bytes {memo : eval.outcome.Memo} {n : Nat} {D S0 : List Nat}
    {q : eval.outcome.Memo × eval.stacks.PlaceStack × Usize} (hn : n ≤ 2 ^ 56)
    (h : ∃ N, Walk memo.entries.val n q.1 q.2.1 D (S0 ++ N)) :
    (VecFits q.1.entries.val.length entryBytes ∧ VecFits q.1.slots.val.length slotBytes) ∧
      VecFits q.2.1.items.val.length pendingBytes := by
  obtain ⟨N, hW⟩ := h
  exact walk_bytes hW hn

/-- Every state of each loop of `order_by_keys`, for at most `2 ^ 56` keys, has an order (or a
merge) that fits in bytes: the order of the first positions (`order_by_keys_loop0`), the order of
each pass (`order_by_keys_loop1`), the merge of a pass (`order_by_keys_loop1_loop0`) and the merge
of two runs (`order_by_keys_loop1_loop0_loop0`), each with its invariant as its spec writes it. -/
def OrderFits (keys : Slice Usize) : Prop :=
  (∀ (n : Usize) (q : alloc.vec.Vec Usize × Usize), n.val = keys.val.length →
    q.2.val ≤ n.val ∧ q.1.val.map (·.val) = List.range q.2.val →
    VecFits q.1.val.length slotBytes) ∧
  (∀ q : alloc.vec.Vec Usize × Usize,
    (q.1.val.map (·.val)).Perm (List.range keys.val.length) ∧ 0 < q.2.val ∧
      OrderKeys.Blocks keys.val q.2.val q.1.val → VecFits q.1.val.length slotBytes) ∧
  (∀ (n : Usize) (w : Usize) (q : alloc.vec.Vec Usize × Usize), n.val = keys.val.length →
    q.2.val ≤ n.val ∧ (q.2.val = n.val ∨ q.2.val % (2 * w.val) = 0) ∧
      q.1.val.length = q.2.val → VecFits q.1.val.length slotBytes) ∧
  (∀ (order : alloc.vec.Vec Usize) (start : Nat) (mid e : Usize) (M0 : List Usize)
    (q : alloc.vec.Vec Usize × Usize × Usize), order.val.length = keys.val.length →
    M0.length = start → e.val ≤ order.val.length →
    start ≤ q.2.1.val ∧ q.2.1.val ≤ mid.val ∧ mid.val ≤ q.2.2.val ∧ q.2.2.val ≤ e.val ∧
      (∃ m, q.1.val = M0 ++ m ∧ OrderKeys.Merged keys.val order.val start q.2.1.val mid.val q.2.2.val e.val m) →
    VecFits q.1.val.length slotBytes)

theorem orderFits {keys : Slice Usize} (hk : keys.val.length ≤ 2 ^ 56) : OrderFits keys := by
  have hv : ∀ m, m ≤ 2 * 2 ^ 56 → VecFits m slotBytes := by
    intro m hm
    unfold VecFits slotBytes isizeMax
    omega
  refine ⟨fun n q hn hq => hv _ ?_, fun q hq => hv _ ?_,
    fun n w q hn hq => hv _ (by omega), fun order start mid e M0 q ho hM0 he hq => hv _ ?_⟩
  · have := congrArg List.length hq.2
    simp only [List.length_map, List.length_range] at this
    omega
  · have := hq.1.length_eq
    simp only [List.length_map, List.length_range] at this
    omega
  · obtain ⟨hsa, ham, hmb, hbe, m, hq1, hM⟩ := hq
    have hml := hM.1.length_eq
    rw [List.length_append, OrderKeys.seg_length _ (by omega),
      OrderKeys.seg_length _ (by omega)] at hml
    rw [hq1, List.length_append]
    omega

/-- The size in bytes of an item of an explanation (`Explained`: a place, an outcome and a `Vec` of
places), pinned by the size test of the heap (`engine/src/core/eval/heap.rs`). -/
def explainedBytes : Nat := 56

/-- The invariant of the loop that builds the explanation (`explain_place_loop1`), as its spec
(`explain_out_spec`) writes it, in the heap `heapF` that the walk returns, with the indices
`indices` it visited, in the order `order`. -/
abbrev ExplainedInv (nodes : List ir.program.Node) (heapF : eval.heap.Heap) (es : List Entry)
    (indices order : alloc.vec.Vec Usize) (q : alloc.vec.Vec eval.outcome.Explained × Usize) :
    Prop :=
  q.2.val ≤ order.val.length ∧
    List.Forall₂ (ExplainedRep nodes heapF) q.1.val
      (entriesAt es ((order.val.take q.2.val).map (OrderKeys.keyOf indices.val)))

/-- Every state of every loop of `explain`, run on a place of the answer of `total` (on the memo and
in the heap that `total` returns), fits in bytes: the walk (`WalkFits`), with the states of the call
of `step` in each of its states (`StepStatesFit` on its heap), and the loop over the reads of an
entry; and with what the walk returns (`WalkOut`), `order_by_keys` on the indices it visited,
and with an order of them (the post of `order_by_keys_spec`), the loop that builds the explanation
(each item and its reads) and the copy of the reads of each entry visited (`copy_places_loop`,
whose invariant `copy_places_spec` writes). -/
def ExplainStatesFit (ctx : eval.context.Ctx) (c : Ctx) (memo : eval.outcome.Memo)
    (es : List Entry) (heap1 : eval.heap.Heap) (π : Place) : Prop :=
  (∀ q, WalkInv ctx c memo es heap1 π q → WalkFits q ∧
    ∀ L memo' es', StepEnv ctx q.1 c L memo' es' → StepStatesFit ctx q.1 c) ∧
  (∀ (D S0 : List Nat) (q : eval.outcome.Memo × eval.stacks.PlaceStack × Usize),
    (∃ N, Walk memo.entries.val es.length q.1 q.2.1 D (S0 ++ N)) →
    (VecFits q.1.entries.val.length entryBytes ∧ VecFits q.1.slots.val.length slotBytes) ∧
      VecFits q.2.1.items.val.length pendingBytes) ∧
  ∀ q4, WalkOut ctx c memo es heap1 π q4 →
    OrderFits (alloc.vec.Vec.deref q4.2.2.1) ∧
    (∀ order : alloc.vec.Vec Usize,
      (order.val.map (·.val)).Perm (List.range q4.2.2.1.val.length) →
      ∀ q, ExplainedInv ctx.program.exprs.nodes.val q4.1 es q4.2.2.1 order q →
        VecFits q.1.val.length explainedBytes ∧ ∀ x ∈ q.1.val, VecFits x.reads.val.length placeBytes) ∧
    ∀ rs ∈ q4.2.2.2.val, ∀ q : alloc.vec.Vec eval.outcome.Place × Usize,
      q.2.val ≤ (alloc.vec.Vec.deref rs).val.length ∧ q.1.val = (alloc.vec.Vec.deref rs).val.take q.2.val →
      VecFits q.1.val.length placeBytes

/-- The replay loops use the reference answer and the available heap space. -/
theorem explain_states_of_answer {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap}
    {c : Ctx} {L : Limits} {memo : eval.outcome.Memo} {es E : List Entry} {π : Place}
    (hdet : ∀ c, Determinism c) (hrepr : c.Representable) (hset : Setup c c.ann L)
    (hEl : IsAnswer c E) (hplaced : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hE : E.length ≤ longest) (hCost : CostOk c E) (henv : AnswerEnv ctx heap1 c L memo es)
    (hsub : ∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place)
    (hgrow : heap1.cells.val.length ≤ 2 ^ 40 + 2 ^ 32 + 1 +
      (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es.length + supSum c es +
      3 * E.length + 2 * (E.length * E.length)) :
    ExplainStatesFit ctx c memo es heap1 π := by
  have hA : IsAnswer c es := henv.2.2.2.2.2.2.1
  have hesl := entries_le hEl hA hsub
  have hSh := shapeCostOk_answer hset hEl hplaced
  have hSupE := supSum_le hset hrepr hEl hplaced
  have hR := Lemma.Bytes.readsLen_of_plan hrepr hset hEl hplaced
  have hn : es.length ≤ 2 ^ 56 := by unfold longest at hE; omega
  have hrd : ∀ e ∈ es, e.reads.length ≤ Lemma.Bytes.readsCap := by
    intro e hem
    obtain ⟨e', he', hp⟩ := hsub e hem
    rw [(hdet c es E hA hEl e hem e' he' hp.symm).2]
    exact hR e' he'
  refine ⟨fun q h => ?_, fun D S0 q h => readsInv_walk_bytes hn h, fun q4 h4 => ?_⟩
  · have hq := walkInv_bytes (hdet c) hEl hR hE hCost hSh hSupE hA hsub henv.2.1.2.2.1 hgrow h
    exact ⟨hq, fun L' memo' es' hE' => stepStatesBytes ctx q.1 c L' memo' es' hE' hq.1⟩
  obtain ⟨D, hDnd, hDl, -, -, -, hind, -, hro, -⟩ := h4
  have hD : D.length ≤ es.length := nodup_length_le hDnd hDl
  have hil : q4.2.2.1.val.length = D.length := by rw [← hind, List.length_map]
  refine ⟨orderFits (by simp [alloc.vec.Vec.deref]; omega), fun order hperm q hq => ?_,
    fun rs hrs q hq => ?_⟩
  · obtain ⟨hk, hxs⟩ := hq
    have hol : order.val.length = q4.2.2.1.val.length := by
      have := hperm.length_eq
      simpa using this
    have hl : q.1.val.length ≤ es.length := by
      rw [hxs.length_eq]
      unfold entriesAt
      refine (List.length_filterMap_le _ _).trans ?_
      simp only [List.length_map, List.length_take]
      omega
    refine ⟨?_, fun x hx => ?_⟩
    · unfold longest at hE
      unfold VecFits explainedBytes isizeMax
      omega
    · obtain ⟨e, he, hrep⟩ := Lemma.Bytes.forall₂_mem_left hxs hx
      obtain ⟨k, -, hk⟩ := mem_entriesAt.mp he
      rw [hrep.2.2.length_eq]
      exact Lemma.Bytes.readsCap_fits (hrd e (List.mem_of_getElem? hk))
  · obtain ⟨j, -, e, he, hrep⟩ := Lemma.Bytes.forall₂_mem_left hro hrs
    have hl : q.1.val.length ≤ rs.val.length := by
      rw [hq.2, List.length_take]
      simp [alloc.vec.Vec.deref]
    rw [hrep.length_eq] at hl
    exact VecFits.mono (Lemma.Bytes.readsCap_fits (hrd e (List.mem_of_getElem? he))) hl le_rfl

/-- `explain` run on a place of the answer of `total`: every state of its loops fits in bytes
(`ExplainStatesFit`). -/
theorem explain_states_bytes (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    (ctx : eval.context.Ctx) (heap heap1 : eval.heap.Heap) (c : Ctx)
    (L : Limits) (memo : eval.outcome.Memo) (es : List Entry) (π : Place)
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hinit : InitialHeap heap)
    (hrepr : c.Representable) (hδ : c.δ = δRust) (hset : Setup c c.ann L)
    (hsw : eval.total ctx heap = .ok (memo, heap1))
    (hmem : MemoRep c ctx.program.exprs.nodes.val heap1 memo es) :
    ExplainStatesFit ctx c memo es heap1 π := by
  obtain ⟨E, m2, h2, es2, ⟨hEl, -, -, -, hCost, -, -⟩, hev, -, hgrow, henv,
    hsub, -, -⟩ := total_run_cells hS hC hdet hrep hwf hinit hrepr hδ hset
  rw [hev] at hsw
  obtain ⟨hm1, hh1⟩ : m2 = memo ∧ h2 = heap1 := by simpa using hsw
  subst hm1 hh1
  have hes : es = es2 := memoRep_fun hmem henv.2.2.2.2.2.1
  subst hes
  exact explain_states_of_answer hdet hrepr hset hEl.1 hEl.placedIn
    (le_trans hEl.2.2.1 hset.planned.hlimit) hCost henv hsub hgrow

/-- Every state of every loop of `explain` that its specs bound fits in bytes, run on the answer of
`total` of every accepted request of a plan (`ExplainStatesFit`). -/
def ExplainStatesBytes : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap heap1 : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (π : Place),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap heap → c.Representable → c.δ = δRust →
    Setup c c.ann L → eval.total ctx heap = .ok (memo, heap1) →
    MemoRep c ctx.program.exprs.nodes.val heap1 memo es → ExplainStatesFit ctx c memo es heap1 π

theorem explainStatesBytes (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) :
    ExplainStatesBytes :=
  fun ctx heap heap1 c L memo es π hrep hwf hinit hrepr hδ hset hsw hmem =>
    explain_states_bytes hS hC hdet ctx heap heap1 c L memo es π hrep hwf hinit hrepr hδ hset hsw
      hmem

end Lemma.Machine
