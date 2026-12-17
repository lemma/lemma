module
public import Proofs.Heap.Same
public import Proofs.Heap.Nodes

/-! The parts of a well formed heap, its cells closed (their parts are earlier cells and their
ranges lie in chunks), and the representations at the old ids of an extension of the heap or of the
table of the program, which are those of the heap (`Down`). -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir Lemma.Link

/-! ## The parts of a well formed heap -/

/-- The heap is well formed but for the empty key at 0: what `Heap::intern` keeps. -/
def HeapInv (nodes : List ir.program.Node) (heap : eval.heap.Heap) : Prop :=
  (∀ i c, heap.cells.val[i]? = some c → ∀ j ∈ cellParts heap c, j < i) ∧
    (∀ i j k, PathRep heap i k → PathRep heap j k → i = j) ∧
    (∀ i j v, ValueRep nodes heap i v → ValueRep nodes heap j v → i = j) ∧
    (∀ i j t, ThunkRep nodes heap i t → ThunkRep nodes heap j t → i = j) ∧
    (∀ i j I, InstanceRep nodes heap i I → InstanceRep nodes heap j I → i = j) ∧
    (∀ i j Φ, FrameRep nodes heap i Φ → FrameRep nodes heap j Φ → i = j) ∧
    (∀ i j s, SubjectRep nodes heap i s → SubjectRep nodes heap j s → i = j) ∧
    (∀ i j s, SourceRep nodes heap i s → SourceRep nodes heap j s → i = j) ∧
    (∀ i j ss, SourcesRep nodes heap i ss → SourcesRep nodes heap j ss → i = j) ∧
    (∀ (i : Nat) (c : eval.heap.Cell), heap.cells.val[i]? = some c → CellValid heap c) ∧
    (∀ (i : Nat) (c : eval.heap.Cell), heap.cells.val[i]? = some c →
      CellInRange heap nodes.length c) ∧
    IndexAgrees heap ∧ ChunksFew heap ∧
    (∀ (i j : Nat) (ci cj : eval.heap.Cell), heap.cells.val[i]? = some ci →
      heap.cells.val[j]? = some cj → eval.heap.view heap ci = eval.heap.view heap cj → i = j)

theorem wfHeap_iff {nodes : List ir.program.Node} {heap : eval.heap.Heap} :
    WfHeap nodes heap ↔
      heap.cells.val[0]? = some .PathEnd ∧ HeapInv nodes heap ∧ LookupsAgree heap ∧
        HeapSized heap := by
  constructor
  · rintro ⟨a, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, l, z⟩
    exact ⟨a, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩, l, z⟩
  · rintro ⟨a, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩, l, z⟩
    exact ⟨a, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, l, z⟩

section Parts

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem HeapInv.below (hw : HeapInv nodes heap) :
    ∀ i c, heap.cells.val[i]? = some c → ∀ j ∈ cellParts heap c, j < i := hw.1
theorem HeapInv.path (hw : HeapInv nodes heap) :
    ∀ i j k, PathRep heap i k → PathRep heap j k → i = j := hw.2.1
theorem HeapInv.value (hw : HeapInv nodes heap) :
    ∀ i j v, ValueRep nodes heap i v → ValueRep nodes heap j v → i = j := hw.2.2.1
theorem HeapInv.thunk (hw : HeapInv nodes heap) :
    ∀ i j t, ThunkRep nodes heap i t → ThunkRep nodes heap j t → i = j := hw.2.2.2.1
theorem HeapInv.inst (hw : HeapInv nodes heap) :
    ∀ i j I, InstanceRep nodes heap i I → InstanceRep nodes heap j I → i = j := hw.2.2.2.2.1
theorem HeapInv.frame (hw : HeapInv nodes heap) :
    ∀ i j Φ, FrameRep nodes heap i Φ → FrameRep nodes heap j Φ → i = j := hw.2.2.2.2.2.1
theorem HeapInv.subject (hw : HeapInv nodes heap) :
    ∀ i j s, SubjectRep nodes heap i s → SubjectRep nodes heap j s → i = j := hw.2.2.2.2.2.2.1
theorem HeapInv.source (hw : HeapInv nodes heap) :
    ∀ i j s, SourceRep nodes heap i s → SourceRep nodes heap j s → i = j := hw.2.2.2.2.2.2.2.1
theorem HeapInv.sources (hw : HeapInv nodes heap) :
    ∀ i j ss, SourcesRep nodes heap i ss → SourcesRep nodes heap j ss → i = j :=
  hw.2.2.2.2.2.2.2.2.1
theorem HeapInv.valid (hw : HeapInv nodes heap) :
    ∀ (i : Nat) (c : eval.heap.Cell), heap.cells.val[i]? = some c → CellValid heap c :=
  hw.2.2.2.2.2.2.2.2.2.1
theorem HeapInv.inRange (hw : HeapInv nodes heap) :
    ∀ (i : Nat) (c : eval.heap.Cell), heap.cells.val[i]? = some c →
      CellInRange heap nodes.length c := hw.2.2.2.2.2.2.2.2.2.2.1
theorem HeapInv.index (hw : HeapInv nodes heap) : IndexAgrees heap := hw.2.2.2.2.2.2.2.2.2.2.2.1
theorem HeapInv.few (hw : HeapInv nodes heap) : ChunksFew heap := hw.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- No two cells of the heap have the same view. -/
theorem HeapInv.views (hw : HeapInv nodes heap) :
    ∀ (i j : Nat) (ci cj : eval.heap.Cell), heap.cells.val[i]? = some ci →
      heap.cells.val[j]? = some cj → eval.heap.view heap ci = eval.heap.view heap cj → i = j :=
  hw.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem _root_.Lemma.Link.WfHeap.pathEnd (hw : WfHeap nodes heap) :
    heap.cells.val[0]? = some .PathEnd := hw.1
theorem _root_.Lemma.Link.WfHeap.inv (hw : WfHeap nodes heap) : HeapInv nodes heap :=
  (wfHeap_iff.mp hw).2.1
/-- Every table with keys of a well formed heap has its index. -/
theorem _root_.Lemma.Link.WfHeap.lookups (hw : WfHeap nodes heap) : LookupsAgree heap :=
  (wfHeap_iff.mp hw).2.2.1
/-- The vectors of a well formed heap are no longer than its contents need. -/
theorem _root_.Lemma.Link.WfHeap.sized (hw : WfHeap nodes heap) : HeapSized heap :=
  (wfHeap_iff.mp hw).2.2.2
/-- A heap well formed but for the indexes of its tables with keys, which agree, and for its sizes,
which hold. -/
theorem _root_.Lemma.Link.WfHeap.mk (h0 : heap.cells.val[0]? = some .PathEnd)
    (hi : HeapInv nodes heap) (hl : LookupsAgree heap) (hs : HeapSized heap) : WfHeap nodes heap :=
  wfHeap_iff.mpr ⟨h0, hi, hl, hs⟩

/-- A cell of a heap whose index agrees with it is a draft of the heap. -/
theorem _root_.Lemma.Link.IndexAgrees.view (hx : IndexAgrees heap) {i : Nat} {c : eval.heap.Cell}
    (hc : heap.cells.val[i]? = some c) : ∃ d, eval.heap.view heap c = ok d := by
  obtain ⟨x, hx, -⟩ := hx.2.2.2 i c hc
  exact hash_cell_ok_iff.mp ⟨x, hx⟩

/-- The ranges of a cell of a heap whose index agrees with it lie in chunks. -/
theorem _root_.Lemma.Link.IndexAgrees.spans (hx : IndexAgrees heap) {i : Nat} {c : eval.heap.Cell}
    (hc : heap.cells.val[i]? = some c) : CellSpans heap c :=
  (cellSpans_iff heap c).mpr (hx.view hc)

end Parts

/-! ## Closed heaps -/

/-- The parts of every cell are earlier cells and its ranges lie in chunks. -/
def HeapClosed (heap : eval.heap.Heap) : Prop :=
  ∀ i c, heap.cells.val[i]? = some c → (∀ j ∈ cellParts heap c, j < i) ∧ CellSpans heap c

theorem HeapInv.closed {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : HeapInv nodes heap) : HeapClosed heap :=
  fun _ _ hc => ⟨hw.below _ _ hc, hw.index.spans hc⟩

/-- A representation holds at the id of a cell. -/
theorem lt_of_cell {heap : eval.heap.Heap} {i : Nat} {c : eval.heap.Cell}
    (h : heap.cells.val[i]? = some c) : i < heap.cells.val.length :=
  (List.getElem?_eq_some_iff.mp h).1

section Lt

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}

theorem _root_.Lemma.Link.PathRep.lt {k : Key} (h : PathRep heap i k) : i < heap.cells.val.length := by
  cases h <;> exact lt_of_cell ‹_›
theorem _root_.Lemma.Link.ValueRep.lt {v : Value} (h : ValueRep nodes heap i v) : i < heap.cells.val.length := by
  cases h <;> exact lt_of_cell ‹_›
theorem _root_.Lemma.Link.ThunkRep.lt {v : Thunk} (h : ThunkRep nodes heap i v) : i < heap.cells.val.length := by
  cases h <;> exact lt_of_cell ‹_›
theorem _root_.Lemma.Link.InstanceRep.lt {v : Instance} (h : InstanceRep nodes heap i v) :
    i < heap.cells.val.length := by
  cases h; exact lt_of_cell ‹_›
theorem _root_.Lemma.Link.FrameRep.lt {v : Frame} (h : FrameRep nodes heap i v) : i < heap.cells.val.length := by
  cases h <;> exact lt_of_cell ‹_›
theorem _root_.Lemma.Link.SubjectRep.lt {v : Subject} (h : SubjectRep nodes heap i v) :
    i < heap.cells.val.length := by
  cases h; exact lt_of_cell ‹_›
theorem _root_.Lemma.Link.SourceRep.lt {v : Source} (h : SourceRep nodes heap i v) :
    i < heap.cells.val.length := by
  cases h; exact lt_of_cell ‹_›

theorem _root_.Lemma.Link.SourcesRep.lt {ss : List Source} (h : SourcesRep nodes heap i ss) :
    i < heap.cells.val.length :=
  lt_of_cell h.choose_spec.1

end Lt

/-! ## Cells in an extension of the heap -/

section ExtendCell

variable {h h' : eval.heap.Heap} (hh : HeapExtends h h')
include hh

theorem numberSpans_extend {x : eval.heap.Number} (hs : NumberSpans h x) : NumberSpans h' x := by
  cases x with
  | Small _ => trivial
  | Large _ s n => exact ⟨spanIn_extend hh.words hs.1, hs.2⟩

theorem measSpans_extend {m : eval.heap.Measure} (hs : MeasSpans h m) : MeasSpans h' m := by
  cases m with
  | Ratio => trivial
  | Dimension s => exact spanIn_extend hh.dims hs

theorem reqSpans_extend {r : eval.heap.Req} (hs : ReqSpans h r) : ReqSpans h' r := by
  cases r <;> simp only [ReqSpans] at hs ⊢
  all_goals first
    | exact Nat.lt_of_lt_of_le hs hh.types.length_le
    | exact spanIn_extend hh.ids hs
    | exact numberSpans_extend hh hs

/-- The ranges of a cell lie in chunks of an extension of the heap. -/
theorem cellSpans_extend {c : eval.heap.Cell} (hs : CellSpans h c) : CellSpans h' c := by
  cases c <;> simp only [CellSpans] at hs ⊢
  all_goals first
    | exact numberSpans_extend hh hs
    | exact ⟨numberSpans_extend hh hs.1, measSpans_extend hh hs.2⟩
    | exact spanIn_extend hh.words hs
    | exact spanIn_extend hh.dims hs
    | exact spanIn_extend hh.ids hs
    | exact ⟨spanIn_extend hh.rows hs.1, spanIn_extend hh.ids hs.2⟩
    | exact spanIn_extend hh.args hs
    | exact spanIn_extend hh.enclosings hs
    | exact reqSpans_extend hh hs

theorem reqParts_extend {r : eval.heap.Req} (hs : ReqSpans h r) : reqParts h' r = reqParts h r := by
  cases r <;> simp only [reqParts, ReqSpans] at hs ⊢
  all_goals exact hh.spanIds hs

/-- The parts of a cell whose ranges lie in chunks are kept in an extension of the heap. -/
theorem cellParts_extend {c : eval.heap.Cell} (hs : CellSpans h c) :
    cellParts h' c = cellParts h c := by
  cases c <;> simp only [cellParts, CellSpans] at hs ⊢
  all_goals first
    | exact hh.spanIds hs
    | rw [spanOf_extend hh.rows hs.1, hh.spanIds hs.2]
    | rw [spanOf_extend hh.args hs]
    | rw [reqParts_extend hh hs]

theorem keyedLayout_extend :
    ∀ (o : Nat) (rs : List eval.heap.Row) (vs : List Nat),
      KeyedLayout h o rs vs → KeyedLayout h' o rs vs
  | _, [], _, hk => hk
  | o, r :: rs, v :: vs, hk => by
    simp only [KeyedLayout] at hk ⊢
    exact ⟨hh.cell hk.1, hk.2.1, hk.2.2.1, keyedLayout_extend _ rs _ hk.2.2.2⟩
  | _, _ :: _, [], hk => hk

/-- A valid cell whose ranges lie in chunks is valid in an extension of the heap. -/
theorem cellValid_extend {c : eval.heap.Cell} (hs : CellSpans h c) (hv : CellValid h c) :
    CellValid h' c := by
  cases c with
  | Num x =>
    obtain ⟨r, hr, hv⟩ := hv
    exact ⟨r, numberRep_extend hh hr, hv⟩
  | Amount x m =>
    obtain ⟨r, hr, hv⟩ := hv
    exact ⟨r, numberRep_extend hh hr, hv⟩
  | Keyed s v =>
    have hs' : SpanIn h.rows.val s ∧ SpanIn h.ids.val v := hs
    show KeyedLayout h' 0 (spanOf h'.rows.val s) (spanIds h' v)
    rw [spanOf_extend hh.rows hs'.1, hh.spanIds hs'.2]
    exact keyedLayout_extend hh _ _ _ hv
  | Source j r =>
    cases r with
    | ScalePositive m u x =>
      obtain ⟨q, hq, hv⟩ := hv
      exact ⟨q, numberRep_extend hh hq, hv⟩
    | _ => trivial
  | _ => trivial

/-- A cell whose ranges lie in chunks is in range in an extension of the heap. -/
theorem cellInRange_extend {n : Nat} {c : eval.heap.Cell} (hs : CellSpans h c)
    (hr : CellInRange h n c) : CellInRange h' n c := by
  cases c with
  | Subject p m en =>
    have hs' : SpanIn h.enclosings.val en := hs
    show ∀ e ∈ spanOf h'.enclosings.val en, e.operator.val < n
    rw [spanOf_extend hh.enclosings hs']
    exact hr
  | _ => exact hr

end ExtendCell

theorem cellInRange_mono {heap : eval.heap.Heap} {n m : Nat} (hle : n ≤ m) {c : eval.heap.Cell}
    (hr : CellInRange heap n c) : CellInRange heap m c := by
  cases c <;> simp only [CellInRange] at hr ⊢
  all_goals first
    | omega
    | exact fun e he => Nat.lt_of_lt_of_le (hr e he) hle

/-! ## Representations at the old ids -/

/-- What a representation at an old id needs to be one of the heap `h` and the table `nodes`: the
expressions of `nodes'` at ids of `nodes` are those of `nodes`, `h'` extends `h`, the cells of `h`
are closed and their expressions are nodes of `nodes`. -/
structure Down (nodes nodes' : List ir.program.Node) (h h' : eval.heap.Heap) : Prop where
  expr : ∀ i e, ExprRep nodes' i e → i < nodes.length → ExprRep nodes i e
  ext : HeapExtends h h'
  closed : HeapClosed h
  range : ∀ (i : Nat) (c : eval.heap.Cell), h.cells.val[i]? = some c → CellInRange h nodes.length c

/-- The representations of a heap that keeps its invariant are of the heap at its own ids in every
extension. -/
theorem HeapInv.down {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (hw : HeapInv nodes h) (hh : HeapExtends h h') : Down nodes nodes h h' :=
  ⟨fun _ _ he _ => he, hh, hw.closed, hw.inRange⟩

/-- The representations of the heap with an extended table of the program are of the table at the
ids of the heap. -/
theorem HeapInv.down_nodes {nodes nodes' : List ir.program.Node} {h : eval.heap.Heap}
    (hw : HeapInv nodes h) (hext : nodes <+: nodes')
    (hp : ∀ i n, nodes'[i]? = some n → ∀ j ∈ nodeParts n, j < i) : Down nodes nodes' h h :=
  ⟨exprRep_trunc hext hp, heapExtends_refl h, hw.closed, hw.inRange⟩

section Down

variable {nodes nodes' : List ir.program.Node} {h h' : eval.heap.Heap}
  (hd : Down nodes nodes' h h')
include hd

theorem Down.cell {i : Nat} {c : eval.heap.Cell} (h0 : h'.cells.val[i]? = some c)
    (hi : i < h.cells.val.length) : h.cells.val[i]? = some c :=
  getElem?_of_prefix hd.ext.cells h0 hi

theorem Down.number {x : eval.heap.Number} {r : math.rationals.Rational} (hs : NumberSpans h x)
    (hr : NumberRep h' x r) : NumberRep h x r := by
  cases x with
  | Small _ => exact hr
  | Large neg s n =>
    obtain ⟨p, hp, hneg, -, hn, hnum, hden⟩ := hr
    have hs' : SpanIn h.words.val s := hs.1
    rw [spanOf_extend hd.ext.words hs'] at hnum hden
    exact ⟨p, hp, hneg, hs', hn, hnum, hden⟩

theorem Down.meas {m : eval.heap.Measure} {n : Meas} (hs : MeasSpans h m)
    (hm : CellMeasRep h' m n) : CellMeasRep h m n := by
  cases m <;> cases n <;> simp only [CellMeasRep, MeasSpans] at hm hs ⊢
  rw [spanOf_extend hd.ext.dims hs] at hm
  exact ⟨hs, hm.2⟩

theorem Down.path {i : Nat} {k : Key} (hp : PathRep h' i k) (hi : i < h.cells.val.length) :
    PathRep h i k := by
  revert hi
  induction hp with
  | nil h0 => exact fun hi => .nil (hd.cell h0 hi)
  | @push i p s k g h0 _ hs ih =>
    intro hi
    have c0 := hd.cell h0 hi
    have := (hd.closed _ _ c0).1 p.val (by simp [cellParts])
    exact .push c0 (ih (by omega)) hs

end Down

/-- The cases of the recursors of the values, thunks, instances and frames for `Down.reps`, given
`hd : Down nodes nodes' h h'`. -/
macro "down_cases" hd:ident : tactic => `(tactic| (
  case k_bool => intro i b h0 hi; exact .bool ((Down.cell $hd) h0 hi)
  case k_num =>
    intro i x r q h0 hr hv hq hi
    have c0 := (Down.cell $hd) h0 hi
    exact .num c0 ((Down.number $hd) ((Down.closed $hd) _ _ c0).2 hr) hv hq
  case k_amt =>
    intro i x r m q n h0 hr hv hq hm hi
    have c0 := (Down.cell $hd) h0 hi
    have hs : NumberSpans _ x ∧ MeasSpans _ m := ((Down.closed $hd) _ _ c0).2
    exact .amt c0 ((Down.number $hd) hs.1 hr) hv hq ((Down.meas $hd) hs.2 hm)
  case k_radical =>
    intro i id s d a D h0 hm hd _ _ _ ih0 ih1 ih2 hi
    have c0 := (Down.cell $hd) h0 hi
    have hc := (Down.closed $hd) _ _ c0
    exact .radical c0 ((Down.meas $hd) hc.2 hm) hd
      (ih0 (by have := hc.1 id.constant.val (by simp [cellParts]); omega))
      (ih1 (by have := hc.1 id.coefficient.val (by simp [cellParts]); omega))
      (ih2 (by have := hc.1 id.radicand.val (by simp [cellParts]); omega))
  case k_pair =>
    intro i id s d e a D h0 hm hd he _ _ _ _ _ _ ih0 ih1 ih2 ih3 ih4 ih5 hi
    have c0 := (Down.cell $hd) h0 hi
    have hc := (Down.closed $hd) _ _ c0
    exact .pair c0 ((Down.meas $hd) hc.2 hm) hd he
      (ih0 (by have := hc.1 id.base.constant.val (by simp [cellParts]); omega))
      (ih1 (by have := hc.1 id.base.coefficient.val (by simp [cellParts]); omega))
      (ih2 (by have := hc.1 id.base.radicand.val (by simp [cellParts]); omega))
      (ih3 (by have := hc.1 id.coefficient.val (by simp [cellParts]); omega))
      (ih4 (by have := hc.1 id.mixed.val (by simp [cellParts]); omega))
      (ih5 (by have := hc.1 id.radicand.val (by simp [cellParts]); omega))
  case k_text =>
    intro i s ps h0 hs hp hi
    have c0 := (Down.cell $hd) h0 hi
    have hs' : SpanIn _ s := ((Down.closed $hd) _ _ c0).2
    exact .text c0 hs' (by rw [← spanOf_extend (Down.ext $hd).words hs']; exact hp)
  case k_range =>
    intro i a b x y h0 hx hy ihx ihy hi
    have c0 := (Down.cell $hd) h0 hi
    have ha := ((Down.closed $hd) _ _ c0).1 a.val (by simp [cellParts])
    have hb := ((Down.closed $hd) _ _ c0).1 b.val (by simp [cellParts])
    exact .range c0 (ihx (by omega)) (ihy (by omega))
  case k_list =>
    intro i s ts h0 hs ht ih hi
    have c0 := (Down.cell $hd) h0 hi
    have hs' : SpanIn _ s := ((Down.closed $hd) _ _ c0).2
    have e := (Down.ext $hd).spanIds hs'
    refine .list c0 hs' ?_
    rw [← e]
    exact ih fun x hx => by
      have := ((Down.closed $hd) _ _ c0).1 x (by simp only [cellParts]; rw [← e]; exact hx)
      omega
  case k_inst =>
    intro i j I h0 hj ih hi
    have c0 := (Down.cell $hd) h0 hi
    have := ((Down.closed $hd) _ _ c0).1 j.val (by simp [cellParts])
    exact .inst c0 (ih (by omega))
  case k_keyed =>
    intro i s v rl h0 hs hv hr ih hi
    have c0 := (Down.cell $hd) h0 hi
    have hsp : SpanIn _ s ∧ SpanIn _ v := ((Down.closed $hd) _ _ c0).2
    have hb := ((Down.closed $hd) _ _ c0).1
    have e1 := spanOf_extend (Down.ext $hd).rows hsp.1
    have e2 := (Down.ext $hd).spanIds hsp.2
    refine .keyed c0 hsp.1 hsp.2 ?_
    rw [← e1, ← e2]
    refine ih (fun x hx => ?_) (fun r hr => ?_)
    · have := hb x (by simp only [cellParts]; rw [← e2]; exact List.mem_append_right _ hx)
      omega
    · have := hb r.instance.val (by
        simp only [cellParts]; rw [← e1]; exact List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
      omega
  case k_ready =>
    intro i v x h0 hv ih hi
    have c0 := (Down.cell $hd) h0 hi
    have := ((Down.closed $hd) _ _ c0).1 v.val (by simp [cellParts])
    exact .ready c0 (ih (by omega))
  case k_pending =>
    intro i e f x Φ h0 hx hf ih hi
    have c0 := (Down.cell $hd) h0 hi
    have := ((Down.closed $hd) _ _ c0).1 f.val (by simp [cellParts])
    have he : e.val < _ := (Down.range $hd) _ _ c0
    exact .pending c0 ((Down.expr $hd) _ _ hx he) (ih (by omega))
  case k_mk =>
    intro i d p s dl k al h0 hdl hp hs ha ih hi
    have c0 := (Down.cell $hd) h0 hi
    have hs' : SpanIn _ s := ((Down.closed $hd) _ _ c0).2
    have hb := ((Down.closed $hd) _ _ c0).1
    have e := spanOf_extend (Down.ext $hd).args hs'
    have := hb p.val (by simp [cellParts])
    refine .mk c0 hdl ((Down.path $hd) hp (by omega)) hs' ?_
    rw [← e]
    exact ih fun a ha => by
      have := hb a.thunk.val (by
        simp only [cellParts]; rw [← e]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
      omega
  case k_root =>
    intro i j o I ol h0 hj ho ih hi
    have c0 := (Down.cell $hd) h0 hi
    have := ((Down.closed $hd) _ _ c0).1 j.val (by simp [cellParts])
    exact .root c0 (ih (by omega)) ho
  case k_cons =>
    intro i j p o b I bl ol t n e h0 hj ho ht hk hx hp ihj iht ihp hi
    have c0 := (Down.cell $hd) h0 hi
    have hb := ((Down.closed $hd) _ _ c0).1
    have h1 := hb j.val (by simp [cellParts])
    have h2 := hb b.thunk.val (by simp [cellParts])
    have h3 := hb p.val (by simp [cellParts])
    have he : b.operator.val < _ := (Down.range $hd) _ _ c0
    exact .cons c0 (ihj (by omega)) ho (iht (by omega)) hk ((Down.expr $hd) _ _ hx he) (ihp (by omega))
  case k_argsNil => intro _; exact .nil
  case k_argsCons =>
    intro a xs l t rest hl ht hr iht ihr hb
    exact .cons hl (iht (hb a List.mem_cons_self)) (ihr fun x hx => hb x (List.mem_cons_of_mem _ hx))
  case k_rowsNil => intro vs _ _; exact .nil
  case k_rowsCons =>
    intro vs r xs I ks rest hi hs hk hr ihi ihk ihr hvs hrs
    exact .cons (ihi (hrs r List.mem_cons_self)) hs
      (ihk fun x hx => hvs x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
      (ihr hvs fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr'))
  case k_thNil => intro _; exact .nil
  case k_thCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 hb
    exact .cons (ih1 (hb a List.mem_cons_self)) (ih2 fun x hx => hb x (List.mem_cons_of_mem _ hx))
  case k_vNil => intro _; exact .nil
  case k_vCons =>
    intro a b l1 l2 h1 h2 ih1 ih2 hb
    exact .cons (ih1 (hb a List.mem_cons_self)) (ih2 fun x hx => hb x (List.mem_cons_of_mem _ hx))))

/-- The representations of the values, thunks, instances and frames at the old ids. -/
theorem Down.reps {nodes nodes' : List ir.program.Node} {h h' : eval.heap.Heap}
    (hd : Down nodes nodes' h h') :
    (∀ i v, ValueRep nodes' h' i v → i < h.cells.val.length → ValueRep nodes h i v) ∧
    (∀ i v, ThunkRep nodes' h' i v → i < h.cells.val.length → ThunkRep nodes h i v) ∧
    (∀ i v, InstanceRep nodes' h' i v → i < h.cells.val.length → InstanceRep nodes h i v) ∧
    (∀ i v, FrameRep nodes' h' i v → i < h.cells.val.length → FrameRep nodes h i v) := by
  refine ⟨fun i v hv => ?_, fun i v hv => ?_, fun i v hv => ?_, fun i v hv => ?_⟩
  · refine ValueRep.rec
      (motive_1 := fun i v _ => i < h.cells.val.length → ValueRep nodes h i v)
      (motive_2 := fun i v _ => i < h.cells.val.length → ThunkRep nodes h i v)
      (motive_3 := fun i v _ => i < h.cells.val.length → InstanceRep nodes h i v)
      (motive_4 := fun i v _ => i < h.cells.val.length → FrameRep nodes h i v)
      (motive_5 := fun a b _ => (∀ x ∈ a, x.thunk.val < h.cells.val.length) →
        InstArgsRep nodes h a b)
      (motive_6 := fun vs a b _ => (∀ x ∈ vs, x < h.cells.val.length) →
        (∀ r ∈ a, r.instance.val < h.cells.val.length) → RowsRep nodes h vs a b)
      (motive_7 := fun a b _ => (∀ x ∈ a, x < h.cells.val.length) →
        List.Forall₂ (ThunkRep nodes h) a b)
      (motive_8 := fun a b _ => (∀ x ∈ a, x < h.cells.val.length) →
        List.Forall₂ (ValueRep nodes h) a b)
      ?k_bool ?k_num ?k_amt ?k_radical ?k_pair ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
      ?k_root ?k_cons ?k_argsNil ?k_argsCons ?k_rowsNil ?k_rowsCons ?k_thNil ?k_thCons ?k_vNil
      ?k_vCons hv
    down_cases hd
  · refine ThunkRep.rec
      (motive_1 := fun i v _ => i < h.cells.val.length → ValueRep nodes h i v)
      (motive_2 := fun i v _ => i < h.cells.val.length → ThunkRep nodes h i v)
      (motive_3 := fun i v _ => i < h.cells.val.length → InstanceRep nodes h i v)
      (motive_4 := fun i v _ => i < h.cells.val.length → FrameRep nodes h i v)
      (motive_5 := fun a b _ => (∀ x ∈ a, x.thunk.val < h.cells.val.length) →
        InstArgsRep nodes h a b)
      (motive_6 := fun vs a b _ => (∀ x ∈ vs, x < h.cells.val.length) →
        (∀ r ∈ a, r.instance.val < h.cells.val.length) → RowsRep nodes h vs a b)
      (motive_7 := fun a b _ => (∀ x ∈ a, x < h.cells.val.length) →
        List.Forall₂ (ThunkRep nodes h) a b)
      (motive_8 := fun a b _ => (∀ x ∈ a, x < h.cells.val.length) →
        List.Forall₂ (ValueRep nodes h) a b)
      ?k_bool ?k_num ?k_amt ?k_radical ?k_pair ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
      ?k_root ?k_cons ?k_argsNil ?k_argsCons ?k_rowsNil ?k_rowsCons ?k_thNil ?k_thCons ?k_vNil
      ?k_vCons hv
    down_cases hd
  · refine InstanceRep.rec
      (motive_1 := fun i v _ => i < h.cells.val.length → ValueRep nodes h i v)
      (motive_2 := fun i v _ => i < h.cells.val.length → ThunkRep nodes h i v)
      (motive_3 := fun i v _ => i < h.cells.val.length → InstanceRep nodes h i v)
      (motive_4 := fun i v _ => i < h.cells.val.length → FrameRep nodes h i v)
      (motive_5 := fun a b _ => (∀ x ∈ a, x.thunk.val < h.cells.val.length) →
        InstArgsRep nodes h a b)
      (motive_6 := fun vs a b _ => (∀ x ∈ vs, x < h.cells.val.length) →
        (∀ r ∈ a, r.instance.val < h.cells.val.length) → RowsRep nodes h vs a b)
      (motive_7 := fun a b _ => (∀ x ∈ a, x < h.cells.val.length) →
        List.Forall₂ (ThunkRep nodes h) a b)
      (motive_8 := fun a b _ => (∀ x ∈ a, x < h.cells.val.length) →
        List.Forall₂ (ValueRep nodes h) a b)
      ?k_bool ?k_num ?k_amt ?k_radical ?k_pair ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
      ?k_root ?k_cons ?k_argsNil ?k_argsCons ?k_rowsNil ?k_rowsCons ?k_thNil ?k_thCons ?k_vNil
      ?k_vCons hv
    down_cases hd
  · refine FrameRep.rec
      (motive_1 := fun i v _ => i < h.cells.val.length → ValueRep nodes h i v)
      (motive_2 := fun i v _ => i < h.cells.val.length → ThunkRep nodes h i v)
      (motive_3 := fun i v _ => i < h.cells.val.length → InstanceRep nodes h i v)
      (motive_4 := fun i v _ => i < h.cells.val.length → FrameRep nodes h i v)
      (motive_5 := fun a b _ => (∀ x ∈ a, x.thunk.val < h.cells.val.length) →
        InstArgsRep nodes h a b)
      (motive_6 := fun vs a b _ => (∀ x ∈ vs, x < h.cells.val.length) →
        (∀ r ∈ a, r.instance.val < h.cells.val.length) → RowsRep nodes h vs a b)
      (motive_7 := fun a b _ => (∀ x ∈ a, x < h.cells.val.length) →
        List.Forall₂ (ThunkRep nodes h) a b)
      (motive_8 := fun a b _ => (∀ x ∈ a, x < h.cells.val.length) →
        List.Forall₂ (ValueRep nodes h) a b)
      ?k_bool ?k_num ?k_amt ?k_radical ?k_pair ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
      ?k_root ?k_cons ?k_argsNil ?k_argsCons ?k_rowsNil ?k_rowsCons ?k_thNil ?k_thCons ?k_vNil
      ?k_vCons hv
    down_cases hd

section Down

variable {nodes nodes' : List ir.program.Node} {h h' : eval.heap.Heap}
  (hd : Down nodes nodes' h h')
include hd

theorem Down.value {i : Nat} {v : Value} (hv : ValueRep nodes' h' i v)
    (hi : i < h.cells.val.length) : ValueRep nodes h i v := hd.reps.1 i v hv hi

theorem Down.thunk {i : Nat} {v : Thunk} (hv : ThunkRep nodes' h' i v)
    (hi : i < h.cells.val.length) : ThunkRep nodes h i v := hd.reps.2.1 i v hv hi

theorem Down.inst {i : Nat} {v : Instance} (hv : InstanceRep nodes' h' i v)
    (hi : i < h.cells.val.length) : InstanceRep nodes h i v := hd.reps.2.2.1 i v hv hi

theorem Down.frame {i : Nat} {v : Frame} (hv : FrameRep nodes' h' i v)
    (hi : i < h.cells.val.length) : FrameRep nodes h i v := hd.reps.2.2.2 i v hv hi

theorem Down.values {a : List Nat} {b : List Value} (hv : List.Forall₂ (ValueRep nodes' h') a b)
    (ha : ∀ x ∈ a, x < h.cells.val.length) : List.Forall₂ (ValueRep nodes h) a b := by
  induction hv with
  | nil => exact .nil
  | cons h1 _ ih =>
    exact .cons (hd.value h1 (ha _ List.mem_cons_self))
      (ih fun x hx => ha x (List.mem_cons_of_mem _ hx))

theorem Down.enclosings {a : List eval.heap.Enclosing} {b : List (Expr × Nat)}
    (hv : List.Forall₂ (EnclosingRep nodes') a b) (ha : ∀ e ∈ a, e.operator.val < nodes.length) :
    List.Forall₂ (EnclosingRep nodes) a b := by
  induction hv with
  | nil => exact .nil
  | cons h1 _ ih =>
    exact .cons ⟨hd.expr _ _ h1.1 (ha _ List.mem_cons_self), h1.2⟩
      (ih fun x hx => ha x (List.mem_cons_of_mem _ hx))

theorem Down.subject {i : Nat} {s : Subject} (hs : SubjectRep nodes' h' i s)
    (hi : i < h.cells.val.length) : SubjectRep nodes h i s := by
  cases hs with
  | @mk p m en k ml bl h0 hp hm _ hb =>
    have c0 := hd.cell h0 hi
    have hs' : SpanIn h.enclosings.val en := (hd.closed _ _ c0).2
    have := (hd.closed _ _ c0).1 p.val (by simp [cellParts])
    have hr : ∀ e ∈ spanOf h.enclosings.val en, e.operator.val < nodes.length := hd.range _ _ c0
    have e := spanOf_extend hd.ext.enclosings hs'
    rw [e] at hb
    exact .mk c0 (hd.path hp (by omega)) hm hs' (hd.enclosings hb hr)

theorem Down.req {r : eval.heap.Req} {q : Requirement} (hs : ReqSpans h r)
    (hp : ∀ x ∈ reqParts h r, x < h.cells.val.length) (hr : ReqRep nodes' h' r q) :
    ReqRep nodes h r q := by
  cases r <;> cases q <;> simp only [ReqRep, ReqSpans] at hr hs ⊢
  case Shape.shape u T =>
    obtain ⟨t, ht, hT⟩ := hr
    exact ⟨t, getElem?_of_prefix hd.ext.types ht hs, hT⟩
  case StepPositive.stepPositive u v => exact hd.value hr (hp _ (by simp [reqParts]))
  case ExactScalePositive.exactScalePositive =>
    exact ⟨hr.1, hr.2.1, hd.value hr.2.2 (hp _ (by simp [reqParts]))⟩
  case CountWhole.countWhole u v => exact hd.value hr (hp _ (by simp [reqParts]))
  case KeyContainsValue.keyContainsValue u v => exact hd.value hr (hp _ (by simp [reqParts]))
  case InsideDomain.insideDomain o vs op ws =>
    rw [hd.ext.spanIds hs] at hr
    exact ⟨hr.1, hs, hd.values hr.2.2 fun x hx => hp x (by simpa [reqParts] using hx)⟩
  case PrecisionEnough.precisionEnough o vs op ws =>
    rw [hd.ext.spanIds hs] at hr
    exact ⟨hr.1, hs, hd.values hr.2.2 fun x hx => hp x (by simpa [reqParts] using hx)⟩
  case Match.match_ vs ws =>
    rw [hd.ext.spanIds hs] at hr
    exact ⟨hs, hd.values hr.2 fun x hx => hp x (by simpa [reqParts] using hx)⟩
  case Stated.stated g vs g' ws =>
    rw [hd.ext.spanIds hs] at hr
    exact ⟨hr.1, hs, hd.values hr.2.2 fun x hx => hp x (by simpa [reqParts] using hx)⟩
  case KeysDistinct.keysDistinct vs ws =>
    rw [hd.ext.spanIds hs] at hr
    exact ⟨hs, hd.values hr.2 fun x hx => hp x (by simpa [reqParts] using hx)⟩
  case ScalePositive.scalePositive m u x m' u' s =>
    obtain ⟨a, b, q, hq, hv, hq'⟩ := hr
    exact ⟨a, b, q, hd.number hs hq, hv, hq'⟩
  case WithinExactLimit.withinExactLimit => exact hr

theorem Down.source {i : Nat} {s : Source} (hs : SourceRep nodes' h' i s)
    (hi : i < h.cells.val.length) : SourceRep nodes h i s := by
  cases hs with
  | @mk j r s q h0 hs hr =>
    have c0 := hd.cell h0 hi
    have hb := (hd.closed _ _ c0).1
    have hsp : ReqSpans h r := (hd.closed _ _ c0).2
    have := hb j.val (by simp [cellParts])
    exact .mk c0 (hd.subject hs (by omega))
      (hd.req hsp (fun x hx => by have := hb x (List.mem_cons_of_mem _ hx); omega) hr)

theorem Down.sourceList {a : List Nat} {b : List Source}
    (hv : List.Forall₂ (SourceRep nodes' h') a b) (ha : ∀ x ∈ a, x < h.cells.val.length) :
    List.Forall₂ (SourceRep nodes h) a b := by
  induction hv with
  | nil => exact .nil
  | cons h1 _ ih =>
    exact .cons (hd.source h1 (ha _ List.mem_cons_self))
      (ih fun x hx => ha x (List.mem_cons_of_mem _ hx))

theorem Down.sources {i : Nat} {ss : List Source} (hs : SourcesRep nodes' h' i ss)
    (hi : i < h.cells.val.length) : SourcesRep nodes h i ss := by
  obtain ⟨s, h0, -, hv⟩ := hs
  have c0 := hd.cell h0 hi
  have hs' : SpanIn h.ids.val s := (hd.closed _ _ c0).2
  have e := hd.ext.spanIds hs'
  refine ⟨s, c0, hs', ?_⟩
  rw [e] at hv
  exact hd.sourceList hv fun x hx => by
    have := (hd.closed _ _ c0).1 x (by simp only [cellParts]; exact hx)
    omega

end Down

/-! ## An extended table of the program -/

/-- The table of the program extended (`Ctx::new` adds the `sizeOf` nodes): the heap is well formed
for the extended table. -/
theorem wfHeap_extend_nodes {nodes nodes' : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (hext : nodes <+: nodes') (hwe : WfExprs nodes') :
    WfHeap nodes' heap := by
  have hi := hw.inv
  have hd := hi.down_nodes hext hwe.1
  refine ⟨hw.pathEnd, hi.below, hi.path, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hi.valid, ?_, hi.index, hi.few,
    hi.views, hw.lookups, hw.sized⟩
  · intro i j v a b; exact hi.value i j v (hd.value a a.lt) (hd.value b b.lt)
  · intro i j v a b; exact hi.thunk i j v (hd.thunk a a.lt) (hd.thunk b b.lt)
  · intro i j v a b; exact hi.inst i j v (hd.inst a a.lt) (hd.inst b b.lt)
  · intro i j v a b; exact hi.frame i j v (hd.frame a a.lt) (hd.frame b b.lt)
  · intro i j v a b; exact hi.subject i j v (hd.subject a a.lt) (hd.subject b b.lt)
  · intro i j v a b; exact hi.source i j v (hd.source a a.lt) (hd.source b b.lt)
  · intro i j v a b
    exact hi.sources i j v (hd.sources a a.lt) (hd.sources b b.lt)
  · intro i c hc; exact cellInRange_mono hext.length_le (hi.inRange i c hc)

end Lemma.Link.HeapSpec
