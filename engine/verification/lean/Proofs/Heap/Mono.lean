module
public import Specification.Link.Steps

/-! Representations are kept when the heap or the table of the program is extended.

An extension of the heap (`HeapExtends`) keeps every cell, every chunk of an array as a prefix and
every type, so a range that lies in a chunk (`SpanIn`) reads the same elements (`spanOf`) after
it. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir

/-- The lookup of a node is kept. -/
def NodesMono (nodes nodes' : List ir.program.Node) : Prop :=
  ∀ (i : Nat) (n : ir.program.Node), nodes[i]? = some n → nodes'[i]? = some n

theorem NodesMono.of_prefix {nodes nodes' : List ir.program.Node} (h : nodes <+: nodes') :
    NodesMono nodes nodes' := by
  intro i n hi
  obtain ⟨t, rfl⟩ := h
  have := (List.getElem?_eq_some_iff.mp hi).1
  rw [List.getElem?_append_left this]
  exact hi

theorem nodesMono_refl (nodes : List ir.program.Node) : NodesMono nodes nodes := fun _ _ h => h

theorem exprRep_mono {nodes nodes' : List ir.program.Node} (hn : NodesMono nodes nodes') :
    (∀ i e, ExprRep nodes i e → ExprRep nodes' i e) ∧
    (∀ a b, ArgsRep nodes a b → ArgsRep nodes' a b) ∧
    (∀ a b, FactorsRep nodes a b → FactorsRep nodes' a b) ∧
    (∀ a b, BranchesRep nodes a b → BranchesRep nodes' a b) := by
  refine ⟨fun i e h => ?_, fun a b h => ?_, fun a b h => ?_, fun a b h => ?_⟩
  · refine ExprRep.rec (motive_1 := fun i e _ => ExprRep nodes' i e)
        (motive_2 := fun a b _ => ArgsRep nodes' a b)
        (motive_3 := fun a b _ => FactorsRep nodes' a b)
        (motive_4 := fun a b _ => BranchesRep nodes' a b)
        (motive_5 := fun a b _ => List.Forall₂ (ExprRep nodes') a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> intros <;>
      (constructor <;> first | assumption | (apply hn; assumption))
  · refine ArgsRep.rec (motive_1 := fun i e _ => ExprRep nodes' i e)
        (motive_2 := fun a b _ => ArgsRep nodes' a b)
        (motive_3 := fun a b _ => FactorsRep nodes' a b)
        (motive_4 := fun a b _ => BranchesRep nodes' a b)
        (motive_5 := fun a b _ => List.Forall₂ (ExprRep nodes') a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> intros <;>
      (constructor <;> first | assumption | (apply hn; assumption))
  · refine FactorsRep.rec (motive_1 := fun i e _ => ExprRep nodes' i e)
        (motive_2 := fun a b _ => ArgsRep nodes' a b)
        (motive_3 := fun a b _ => FactorsRep nodes' a b)
        (motive_4 := fun a b _ => BranchesRep nodes' a b)
        (motive_5 := fun a b _ => List.Forall₂ (ExprRep nodes') a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> intros <;>
      (constructor <;> first | assumption | (apply hn; assumption))
  · refine BranchesRep.rec (motive_1 := fun i e _ => ExprRep nodes' i e)
        (motive_2 := fun a b _ => ArgsRep nodes' a b)
        (motive_3 := fun a b _ => FactorsRep nodes' a b)
        (motive_4 := fun a b _ => BranchesRep nodes' a b)
        (motive_5 := fun a b _ => List.Forall₂ (ExprRep nodes') a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> intros <;>
      (constructor <;> first | assumption | (apply hn; assumption))

/-! ## Ranges of arrays of chunks -/

theorem take_drop_prefix {α : Type} {l l' : List α} (h : l <+: l') {a b : Nat}
    (hab : a + b ≤ l.length) : (l'.drop a).take b = (l.drop a).take b := by
  obtain ⟨t, rfl⟩ := h
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem chunksExtend_refl {α : Type} (xs : List (alloc.vec.Vec α)) : ChunksExtend xs xs :=
  fun _ c h => ⟨c, h, List.prefix_refl _⟩

theorem chunksExtend_trans {α : Type} {xs ys zs : List (alloc.vec.Vec α)} (a : ChunksExtend xs ys)
    (b : ChunksExtend ys zs) : ChunksExtend xs zs := by
  intro k c hc
  obtain ⟨c', hc', hp⟩ := a k c hc
  obtain ⟨c'', hc'', hp'⟩ := b k c' hc'
  exact ⟨c'', hc'', hp.trans hp'⟩

/-- A range in a chunk stays in it when the array is extended. -/
theorem spanIn_extend {α : Type} {xs ys : List (alloc.vec.Vec α)} (h : ChunksExtend xs ys)
    {s : eval.heap.Span} (hs : SpanIn xs s) : SpanIn ys s := by
  obtain ⟨c, hc, hl⟩ := hs
  obtain ⟨c', hc', hp⟩ := h _ c hc
  exact ⟨c', hc', le_trans hl hp.length_le⟩

/-- A range in a chunk reads the same elements when the array is extended. -/
theorem spanOf_extend {α : Type} {xs ys : List (alloc.vec.Vec α)} (h : ChunksExtend xs ys)
    {s : eval.heap.Span} (hs : SpanIn xs s) : spanOf ys s = spanOf xs s := by
  obtain ⟨c, hc, hl⟩ := hs
  obtain ⟨c', hc', hp⟩ := h _ c hc
  unfold spanOf
  rw [hc, hc']
  exact take_drop_prefix hp hl

/-- The length of the elements of a range in a chunk is its length. -/
theorem spanOf_length {α : Type} {xs : List (alloc.vec.Vec α)} {s : eval.heap.Span}
    (hs : SpanIn xs s) : (spanOf xs s).length = s.len.val := by
  obtain ⟨c, hc, hl⟩ := hs
  unfold spanOf
  rw [hc]
  simp only [List.length_take, List.length_drop]
  omega

theorem spanIds_length {heap : eval.heap.Heap} {s : eval.heap.Span} (hs : SpanIn heap.ids.val s) :
    (spanIds heap s).length = s.len.val := by
  simp [spanIds, spanOf_length hs]

/-! ## Extending the heap -/

theorem heapExtends_refl (h : eval.heap.Heap) : HeapExtends h h :=
  ⟨List.prefix_refl _, chunksExtend_refl _, chunksExtend_refl _, chunksExtend_refl _,
    chunksExtend_refl _, chunksExtend_refl _, chunksExtend_refl _, List.prefix_refl _⟩

theorem heapExtends_trans {h h' h'' : eval.heap.Heap} (a : HeapExtends h h')
    (b : HeapExtends h' h'') : HeapExtends h h'' :=
  ⟨a.1.trans b.1, chunksExtend_trans a.2.1 b.2.1, chunksExtend_trans a.2.2.1 b.2.2.1,
    chunksExtend_trans a.2.2.2.1 b.2.2.2.1, chunksExtend_trans a.2.2.2.2.1 b.2.2.2.2.1,
    chunksExtend_trans a.2.2.2.2.2.1 b.2.2.2.2.2.1,
    chunksExtend_trans a.2.2.2.2.2.2.1 b.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.trans b.2.2.2.2.2.2.2⟩

section Extends

variable {h h' : eval.heap.Heap}

theorem _root_.Lemma.Link.HeapExtends.cells (he : HeapExtends h h') : h.cells.val <+: h'.cells.val := he.1
theorem _root_.Lemma.Link.HeapExtends.ids (he : HeapExtends h h') : ChunksExtend h.ids.val h'.ids.val := he.2.1
theorem _root_.Lemma.Link.HeapExtends.words (he : HeapExtends h h') : ChunksExtend h.words.val h'.words.val :=
  he.2.2.1
theorem _root_.Lemma.Link.HeapExtends.dims (he : HeapExtends h h') : ChunksExtend h.dims.val h'.dims.val :=
  he.2.2.2.1
theorem _root_.Lemma.Link.HeapExtends.rows (he : HeapExtends h h') : ChunksExtend h.rows.val h'.rows.val :=
  he.2.2.2.2.1
theorem _root_.Lemma.Link.HeapExtends.args (he : HeapExtends h h') : ChunksExtend h.args.val h'.args.val :=
  he.2.2.2.2.2.1
theorem _root_.Lemma.Link.HeapExtends.enclosings (he : HeapExtends h h') :
    ChunksExtend h.enclosings.val h'.enclosings.val := he.2.2.2.2.2.2.1
theorem _root_.Lemma.Link.HeapExtends.types (he : HeapExtends h h') : h.types.val <+: h'.types.val :=
  he.2.2.2.2.2.2.2

theorem prefix_getElem? {α : Type} {l l' : List α} (hp : l <+: l') {i : Nat} {x : α}
    (hi : l[i]? = some x) : l'[i]? = some x := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
  exact hi

/-- A cell of the heap is a cell of an extension at the same id. -/
theorem _root_.Lemma.Link.HeapExtends.cell (he : HeapExtends h h') {i : Nat} {c : eval.heap.Cell}
    (hc : h.cells.val[i]? = some c) : h'.cells.val[i]? = some c := prefix_getElem? he.1 hc

theorem _root_.Lemma.Link.HeapExtends.type (he : HeapExtends h h') {u : Nat} {t : ir.syntax.Ty}
    (hc : h.types.val[u]? = some t) : h'.types.val[u]? = some t := prefix_getElem? he.types hc

theorem _root_.Lemma.Link.HeapExtends.length_le (he : HeapExtends h h') : h.cells.val.length ≤ h'.cells.val.length :=
  he.1.length_le

theorem _root_.Lemma.Link.HeapExtends.spanIds (he : HeapExtends h h') {s : eval.heap.Span}
    (hs : SpanIn h.ids.val s) : spanIds h' s = spanIds h s := by
  simp only [Link.spanIds, spanOf_extend he.ids hs]

theorem numberRep_extend (he : HeapExtends h h') {x : eval.heap.Number}
    {r : math.rationals.Rational} (hr : NumberRep h x r) : NumberRep h' x r := by
  cases x with
  | Small s => exact hr
  | Large neg s n =>
    obtain ⟨p, hp, hneg, hs, hn, hnum, hden⟩ := hr
    exact ⟨p, hp, hneg, spanIn_extend he.words hs, hn, by rw [spanOf_extend he.words hs]; exact hnum,
      by rw [spanOf_extend he.words hs]; exact hden⟩

theorem cellMeasRep_extend (he : HeapExtends h h') {m : eval.heap.Measure} {n : Meas}
    (hm : CellMeasRep h m n) : CellMeasRep h' m n := by
  cases m <;> cases n <;> simp only [CellMeasRep] at hm ⊢
  exact ⟨spanIn_extend he.dims hm.1, by rw [spanOf_extend he.dims hm.1]; exact hm.2⟩

theorem pathRep_mono (he : HeapExtends h h') {i : Nat} {k : Key} (hp : PathRep h i k) :
    PathRep h' i k := by
  induction hp with
  | nil h0 => exact .nil (he.cell h0)
  | push h0 _ hs ih => exact .push (he.cell h0) ih hs

end Extends

/-- The cases of the recursors of the values, thunks, instances and frames for `heapRep_mono`,
given `hn : NodesMono nodes nodes'` and `hh : HeapExtends h h'`. -/
macro "mono_cases" hn:ident hh:ident : tactic => `(tactic| (
  case k_bool => intro i b h0; exact .bool ((Lemma.Link.HeapExtends.cell $hh) h0)
  case k_num => intro i x r q h0 hr hv hq; exact .num ((Lemma.Link.HeapExtends.cell $hh) h0) (numberRep_extend $hh hr) hv hq
  case k_amt =>
    intro i x r m q n h0 hr hv hq hm
    exact .amt ((Lemma.Link.HeapExtends.cell $hh) h0) (numberRep_extend $hh hr) hv hq (cellMeasRep_extend $hh hm)
  case k_radical =>
    intro i id s d a D h0 hm hd _ _ _ ih0 ih1 ih2
    exact .radical ((Lemma.Link.HeapExtends.cell $hh) h0) (cellMeasRep_extend $hh hm) hd ih0 ih1 ih2
  case k_pair =>
    intro i id s d e a D h0 hm hd he _ _ _ _ _ _ ih0 ih1 ih2 ih3 ih4 ih5
    exact .pair ((Lemma.Link.HeapExtends.cell $hh) h0) (cellMeasRep_extend $hh hm) hd he ih0 ih1 ih2 ih3 ih4 ih5
  case k_text =>
    intro i s ps h0 hs hp
    exact .text ((Lemma.Link.HeapExtends.cell $hh) h0) (spanIn_extend (Lemma.Link.HeapExtends.words $hh) hs)
      (by rw [spanOf_extend (Lemma.Link.HeapExtends.words $hh) hs]; exact hp)
  case k_range => intro i a b x y h0 hx hy ihx ihy; exact .range ((Lemma.Link.HeapExtends.cell $hh) h0) ihx ihy
  case k_list =>
    intro i s ts h0 hs ht ih
    exact .list ((Lemma.Link.HeapExtends.cell $hh) h0) (spanIn_extend (Lemma.Link.HeapExtends.ids $hh) hs) (by rw [(Lemma.Link.HeapExtends.spanIds $hh) hs]; exact ih)
  case k_inst => intro i j I h0 hj ih; exact .inst ((Lemma.Link.HeapExtends.cell $hh) h0) ih
  case k_keyed =>
    intro i s v rl h0 hs hv hr ih
    exact .keyed ((Lemma.Link.HeapExtends.cell $hh) h0) (spanIn_extend (Lemma.Link.HeapExtends.rows $hh) hs) (spanIn_extend (Lemma.Link.HeapExtends.ids $hh) hv)
      (by rw [(Lemma.Link.HeapExtends.spanIds $hh) hv, spanOf_extend (Lemma.Link.HeapExtends.rows $hh) hs]; exact ih)
  case k_ready => intro i v x h0 hv ih; exact .ready ((Lemma.Link.HeapExtends.cell $hh) h0) ih
  case k_pending =>
    intro i e f x Φ h0 hx hf ih
    exact .pending ((Lemma.Link.HeapExtends.cell $hh) h0) ((exprRep_mono $hn).1 _ _ hx) ih
  case k_mk =>
    intro i d p s dl k al h0 hd hp hs ha ih
    exact .mk ((Lemma.Link.HeapExtends.cell $hh) h0) hd (pathRep_mono $hh hp) (spanIn_extend (Lemma.Link.HeapExtends.args $hh) hs)
      (by rw [spanOf_extend (Lemma.Link.HeapExtends.args $hh) hs]; exact ih)
  case k_root => intro i j o I ol h0 hj ho ih; exact .root ((Lemma.Link.HeapExtends.cell $hh) h0) ih ho
  case k_cons =>
    intro i j p o b I bl ol t n e h0 hj ho ht hk hx hp ihj iht ihp
    exact .cons ((Lemma.Link.HeapExtends.cell $hh) h0) ihj ho iht hk ((exprRep_mono $hn).1 _ _ hx) ihp
  case k_argsNil => exact .nil
  case k_argsCons => intro a xs l t rest hl ht hr iht ihr; exact .cons hl iht ihr
  case k_rowsNil => intro vs; exact .nil
  case k_rowsCons =>
    intro vs r xs I ks rest hi hs hk hr ihi ihk ihr; exact .cons ihi hs ihk ihr
  case k_thNil => exact .nil
  case k_thCons => intro a b l1 l2 h1 h2 ih1 ih2; exact .cons ih1 ih2
  case k_vNil => exact .nil
  case k_vCons => intro a b l1 l2 h1 h2 ih1 ih2; exact .cons ih1 ih2))

/-- The representations of the values, thunks, instances and frames are kept when the table of the
program and the heap are extended. -/
theorem heapRep_mono {nodes nodes' : List ir.program.Node} {h h' : eval.heap.Heap}
    (hn : NodesMono nodes nodes') (hh : HeapExtends h h') :
    (∀ i v, ValueRep nodes h i v → ValueRep nodes' h' i v) ∧
    (∀ i v, ThunkRep nodes h i v → ThunkRep nodes' h' i v) ∧
    (∀ i v, InstanceRep nodes h i v → InstanceRep nodes' h' i v) ∧
    (∀ i v, FrameRep nodes h i v → FrameRep nodes' h' i v) := by
  refine ⟨fun i v hv => ?_, fun i v hv => ?_, fun i v hv => ?_, fun i v hv => ?_⟩
  · refine ValueRep.rec (motive_1 := fun i v _ => ValueRep nodes' h' i v)
      (motive_2 := fun i v _ => ThunkRep nodes' h' i v)
      (motive_3 := fun i v _ => InstanceRep nodes' h' i v)
      (motive_4 := fun i v _ => FrameRep nodes' h' i v)
      (motive_5 := fun a b _ => InstArgsRep nodes' h' a b)
      (motive_6 := fun vs a b _ => RowsRep nodes' h' vs a b)
      (motive_7 := fun a b _ => List.Forall₂ (ThunkRep nodes' h') a b)
      (motive_8 := fun a b _ => List.Forall₂ (ValueRep nodes' h') a b)
      ?k_bool ?k_num ?k_amt ?k_radical ?k_pair ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
      ?k_root ?k_cons ?k_argsNil ?k_argsCons ?k_rowsNil ?k_rowsCons ?k_thNil ?k_thCons ?k_vNil
      ?k_vCons hv
    mono_cases hn hh
  · refine ThunkRep.rec (motive_1 := fun i v _ => ValueRep nodes' h' i v)
      (motive_2 := fun i v _ => ThunkRep nodes' h' i v)
      (motive_3 := fun i v _ => InstanceRep nodes' h' i v)
      (motive_4 := fun i v _ => FrameRep nodes' h' i v)
      (motive_5 := fun a b _ => InstArgsRep nodes' h' a b)
      (motive_6 := fun vs a b _ => RowsRep nodes' h' vs a b)
      (motive_7 := fun a b _ => List.Forall₂ (ThunkRep nodes' h') a b)
      (motive_8 := fun a b _ => List.Forall₂ (ValueRep nodes' h') a b)
      ?k_bool ?k_num ?k_amt ?k_radical ?k_pair ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
      ?k_root ?k_cons ?k_argsNil ?k_argsCons ?k_rowsNil ?k_rowsCons ?k_thNil ?k_thCons ?k_vNil
      ?k_vCons hv
    mono_cases hn hh
  · refine InstanceRep.rec (motive_1 := fun i v _ => ValueRep nodes' h' i v)
      (motive_2 := fun i v _ => ThunkRep nodes' h' i v)
      (motive_3 := fun i v _ => InstanceRep nodes' h' i v)
      (motive_4 := fun i v _ => FrameRep nodes' h' i v)
      (motive_5 := fun a b _ => InstArgsRep nodes' h' a b)
      (motive_6 := fun vs a b _ => RowsRep nodes' h' vs a b)
      (motive_7 := fun a b _ => List.Forall₂ (ThunkRep nodes' h') a b)
      (motive_8 := fun a b _ => List.Forall₂ (ValueRep nodes' h') a b)
      ?k_bool ?k_num ?k_amt ?k_radical ?k_pair ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
      ?k_root ?k_cons ?k_argsNil ?k_argsCons ?k_rowsNil ?k_rowsCons ?k_thNil ?k_thCons ?k_vNil
      ?k_vCons hv
    mono_cases hn hh
  · refine FrameRep.rec (motive_1 := fun i v _ => ValueRep nodes' h' i v)
      (motive_2 := fun i v _ => ThunkRep nodes' h' i v)
      (motive_3 := fun i v _ => InstanceRep nodes' h' i v)
      (motive_4 := fun i v _ => FrameRep nodes' h' i v)
      (motive_5 := fun a b _ => InstArgsRep nodes' h' a b)
      (motive_6 := fun vs a b _ => RowsRep nodes' h' vs a b)
      (motive_7 := fun a b _ => List.Forall₂ (ThunkRep nodes' h') a b)
      (motive_8 := fun a b _ => List.Forall₂ (ValueRep nodes' h') a b)
      ?k_bool ?k_num ?k_amt ?k_radical ?k_pair ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
      ?k_root ?k_cons ?k_argsNil ?k_argsCons ?k_rowsNil ?k_rowsCons ?k_thNil ?k_thCons ?k_vNil
      ?k_vCons hv
    mono_cases hn hh

section Mono

variable {nodes nodes' : List ir.program.Node} {h h' : eval.heap.Heap}
  (hn : NodesMono nodes nodes') (hh : HeapExtends h h')

include hn hh

theorem valueRep_mono {i : Nat} {v : Value} (hv : ValueRep nodes h i v) : ValueRep nodes' h' i v :=
  (heapRep_mono hn hh).1 i v hv

theorem thunkRep_mono {i : Nat} {v : Thunk} (hv : ThunkRep nodes h i v) : ThunkRep nodes' h' i v :=
  (heapRep_mono hn hh).2.1 i v hv

theorem instanceRep_mono {i : Nat} {v : Instance} (hv : InstanceRep nodes h i v) :
    InstanceRep nodes' h' i v :=
  (heapRep_mono hn hh).2.2.1 i v hv

theorem frameRep_mono {i : Nat} {v : Frame} (hv : FrameRep nodes h i v) : FrameRep nodes' h' i v :=
  (heapRep_mono hn hh).2.2.2 i v hv

theorem valuesRep_mono {a : List Nat} {b : List Value} (hv : List.Forall₂ (ValueRep nodes h) a b) :
    List.Forall₂ (ValueRep nodes' h') a b :=
  hv.imp fun _ _ hv => valueRep_mono hn hh hv

theorem thunksRep_mono {a : List Nat} {b : List Thunk} (hv : List.Forall₂ (ThunkRep nodes h) a b) :
    List.Forall₂ (ThunkRep nodes' h') a b :=
  hv.imp fun _ _ hv => thunkRep_mono hn hh hv

theorem instArgsRep_mono {a : List eval.heap.Arg} {b : List (Nat × Thunk)}
    (hv : InstArgsRep nodes h a b) : InstArgsRep nodes' h' a b := by
  induction a generalizing b with
  | nil => cases hv; exact .nil
  | cons x xs ih =>
    cases hv with
    | cons hl ht hr => exact .cons hl (thunkRep_mono hn hh ht) (ih hr)

theorem rowsRep_mono {vs : List Nat} {a : List eval.heap.Row} {b : List (Instance × List Value)}
    (hv : RowsRep nodes h vs a b) : RowsRep nodes' h' vs a b := by
  induction a generalizing b with
  | nil => cases hv; exact .nil
  | cons x xs ih =>
    cases hv with
    | cons hi hs hk hr =>
      exact .cons (instanceRep_mono hn hh hi) hs (valuesRep_mono hn hh hk) (ih hr)

omit hh in
theorem enclosingsRep_mono {a : List eval.heap.Enclosing} {b : List (Expr × Nat)}
    (hv : List.Forall₂ (EnclosingRep nodes) a b) : List.Forall₂ (EnclosingRep nodes') a b :=
  hv.imp fun _ _ hv => ⟨(exprRep_mono hn).1 _ _ hv.1, hv.2⟩

theorem subjectRep_mono {i : Nat} {s : Subject} (hs : SubjectRep nodes h i s) :
    SubjectRep nodes' h' i s := by
  cases hs with
  | mk h0 hp hm hs hb =>
    exact .mk (hh.cell h0) (pathRep_mono hh hp) hm (spanIn_extend hh.enclosings hs)
      (by rw [spanOf_extend hh.enclosings hs]; exact enclosingsRep_mono hn hb)

theorem reqRep_mono {r : eval.heap.Req} {q : Requirement} (hr : ReqRep nodes h r q) :
    ReqRep nodes' h' r q := by
  have hvs := fun {a : List Nat} {b : List Value} (hv : List.Forall₂ (ValueRep nodes h) a b) =>
    valuesRep_mono hn hh hv
  cases r <;> cases q <;> simp only [ReqRep] at hr ⊢
  case ExactScalePositive.exactScalePositive => exact ⟨hr.1, hr.2.1, valueRep_mono hn hh hr.2.2⟩
  all_goals first
    | exact hr
    | (obtain ⟨t, ht, hT⟩ := hr; exact ⟨t, hh.type ht, hT⟩)
    | exact valueRep_mono hn hh hr
    | exact ⟨hr.1, spanIn_extend hh.ids hr.2.1, by rw [hh.spanIds hr.2.1]; exact hvs hr.2.2⟩
    | exact ⟨spanIn_extend hh.ids hr.1, by rw [hh.spanIds hr.1]; exact hvs hr.2⟩
    | (obtain ⟨a, b, q, hq, hv, hq'⟩ := hr
       exact ⟨a, b, q, numberRep_extend hh hq, hv, hq'⟩)

theorem sourceRep_mono {i : Nat} {s : Source} (hs : SourceRep nodes h i s) :
    SourceRep nodes' h' i s := by
  cases hs with
  | mk h0 hs hr => exact .mk (hh.cell h0) (subjectRep_mono hn hh hs) (reqRep_mono hn hh hr)

theorem sourcesRep_mono {i : Nat} {ss : List Source} (hs : SourcesRep nodes h i ss) :
    SourcesRep nodes' h' i ss := by
  obtain ⟨s, h0, hin, hv⟩ := hs
  exact ⟨s, hh.cell h0, spanIn_extend hh.ids hin,
    by rw [hh.spanIds hin]; exact hv.imp fun _ _ hv => sourceRep_mono hn hh hv⟩

theorem outcomeRep_mono {o : eval.outcome.Outcome} {p : Outcome} (ho : OutcomeRep nodes h o p) :
    OutcomeRep nodes' h' o p := by
  cases ho with
  | val hv => exact .val (valueRep_mono hn hh hv)
  | violation hne hv => exact .violation hne (sourcesRep_mono hn hh hv)

theorem placeRep_mono {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes h p π) :
    PlaceRep nodes' h' p π :=
  ⟨frameRep_mono hn hh hp.1, (exprRep_mono hn).1 _ _ hp.2⟩

theorem entryRep_mono {e : eval.outcome.Entry} {x : Entry} (he : EntryRep nodes h e x) :
    EntryRep nodes' h' e x :=
  ⟨placeRep_mono hn hh he.1, outcomeRep_mono hn hh he.2⟩

theorem explainedRep_mono {e : eval.outcome.Explained} {x : Entry}
    (he : ExplainedRep nodes h e x) : ExplainedRep nodes' h' e x :=
  ⟨placeRep_mono hn hh he.1, outcomeRep_mono hn hh he.2.1,
    he.2.2.imp fun _ _ hp => placeRep_mono hn hh hp⟩

theorem memoRep_mono {c : Ctx} {m : eval.outcome.Memo} {es : List Entry}
    (hm : MemoRep c nodes h m es) : MemoRep c nodes' h' m es :=
  ⟨hm.1.imp fun _ _ he => entryRep_mono hn hh he, hm.2⟩

theorem memoEntriesRep_mono {m : eval.outcome.Memo} {es : List Entry}
    (hm : MemoEntriesRep nodes h m es) : MemoEntriesRep nodes' h' m es :=
  ⟨hm.1.imp fun _ _ he => entryRep_mono hn hh he, hm.2⟩

end Mono

section Same

/-! The representations are kept when the heap is extended (`HeapExtends`), for one table of the
program. -/

variable {nodes : List ir.program.Node} {h h' : eval.heap.Heap} (hext : HeapExtends h h')

include hext

theorem heapExtends_path {i : Nat} {k : Key} (hp : PathRep h i k) : PathRep h' i k :=
  pathRep_mono hext hp

theorem heapExtends_value {i : Nat} {v : Value} (hv : ValueRep nodes h i v) :
    ValueRep nodes h' i v := valueRep_mono (nodesMono_refl nodes) hext hv

theorem heapExtends_thunk {i : Nat} {v : Thunk} (hv : ThunkRep nodes h i v) :
    ThunkRep nodes h' i v := thunkRep_mono (nodesMono_refl nodes) hext hv

theorem heapExtends_instance {i : Nat} {v : Instance} (hv : InstanceRep nodes h i v) :
    InstanceRep nodes h' i v := instanceRep_mono (nodesMono_refl nodes) hext hv

theorem heapExtends_frame {i : Nat} {v : Frame} (hv : FrameRep nodes h i v) :
    FrameRep nodes h' i v := frameRep_mono (nodesMono_refl nodes) hext hv

theorem heapExtends_values {a : List Nat} {b : List Value}
    (hv : List.Forall₂ (ValueRep nodes h) a b) : List.Forall₂ (ValueRep nodes h') a b :=
  valuesRep_mono (nodesMono_refl nodes) hext hv

theorem heapExtends_thunks {a : List Nat} {b : List Thunk}
    (hv : List.Forall₂ (ThunkRep nodes h) a b) : List.Forall₂ (ThunkRep nodes h') a b :=
  thunksRep_mono (nodesMono_refl nodes) hext hv

theorem heapExtends_subject {i : Nat} {v : Subject} (hv : SubjectRep nodes h i v) :
    SubjectRep nodes h' i v := subjectRep_mono (nodesMono_refl nodes) hext hv

theorem heapExtends_req {r : eval.heap.Req} {q : Requirement} (hv : ReqRep nodes h r q) :
    ReqRep nodes h' r q := reqRep_mono (nodesMono_refl nodes) hext hv

theorem heapExtends_source {i : Nat} {v : Source} (hv : SourceRep nodes h i v) :
    SourceRep nodes h' i v := sourceRep_mono (nodesMono_refl nodes) hext hv

theorem heapExtends_sources {i : Nat} {ss : List Source} (hv : SourcesRep nodes h i ss) :
    SourcesRep nodes h' i ss := sourcesRep_mono (nodesMono_refl nodes) hext hv

theorem heapExtends_outcome {o : eval.outcome.Outcome} {p : Outcome}
    (hv : OutcomeRep nodes h o p) : OutcomeRep nodes h' o p :=
  outcomeRep_mono (nodesMono_refl nodes) hext hv

theorem heapExtends_place {o : eval.outcome.Place} {p : Place} (hv : PlaceRep nodes h o p) :
    PlaceRep nodes h' o p := placeRep_mono (nodesMono_refl nodes) hext hv

theorem heapExtends_entry {o : eval.outcome.Entry} {p : Entry} (hv : EntryRep nodes h o p) :
    EntryRep nodes h' o p := entryRep_mono (nodesMono_refl nodes) hext hv

theorem heapExtends_explained {o : eval.outcome.Explained} {p : Entry}
    (hv : ExplainedRep nodes h o p) : ExplainedRep nodes h' o p :=
  explainedRep_mono (nodesMono_refl nodes) hext hv

theorem heapExtends_memo {c : Ctx} {m : eval.outcome.Memo} {es : List Entry}
    (hv : MemoRep c nodes h m es) : MemoRep c nodes h' m es :=
  memoRep_mono (nodesMono_refl nodes) hext hv

theorem heapExtends_memoEntries {m : eval.outcome.Memo} {es : List Entry}
    (hv : MemoEntriesRep nodes h m es) : MemoEntriesRep nodes h' m es :=
  memoEntriesRep_mono (nodesMono_refl nodes) hext hv

theorem heapExtends_reqFactor {f : eval.request.ReqFactor} {p : Key × Nat × Nat × Int}
    (hf : ReqFactorRep h f p) : ReqFactorRep h' f p :=
  ⟨pathRep_mono hext hf.1, hf.2⟩

theorem heapExtends_reqVal {vals : List eval.request.ReqVal} {i : Nat} {x : Ir.ReqVal}
    (hv : ReqValRep vals h i x) : ReqValRep vals h' i x := by
  refine ReqValRep.rec (motive_1 := fun i x _ => ReqValRep vals h' i x)
    (motive_2 := fun l xs _ => List.Forall₂ (ReqValRep vals h') l xs) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hv
  · intro i b h0; exact .bool h0
  · intro i r q h0 hv hq; exact .num h0 hv hq
  · intro i v ps h0 hp; exact .text h0 hp
  · intro i r v n fs h0 hv hq hf
    exact .amount h0 hv hq (hf.imp fun _ _ hf => heapExtends_reqFactor hext hf)
  · intro i r u n h0 hv hq; exact .ratio h0 hv hq
  · intro i a b x y h0 _ _ ihx ihy; exact .range h0 ihx ihy
  · intro i v items h0 _ ih; exact .list h0 ih
  · intro i n nl h0 hn; exact .rows h0 hn
  · exact .nil
  · intro a b l1 l2 _ _ ih1 ih2; exact .cons ih1 ih2

end Same

end Lemma.Link.HeapSpec
