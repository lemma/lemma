module
public import Proofs.Steps.ListsMono
public import Proofs.Heap.Same

/-! a representation of an old id in an extension of a heap is a representation in the
old heap, when the parts of every old cell are earlier cells and its ranges lie in chunks of the
old heap (`CellSpans`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir Lemma.Link.HeapSpec

/-- The parts of every cell are earlier cells. -/
def PartsBelow (h : eval.heap.Heap) : Prop :=
  ∀ (i : Nat) (c : eval.heap.Cell), h.cells.val[i]? = some c → ∀ j ∈ cellParts h c, j < i

/-- The ranges of every cell lie in chunks of their arrays. -/
def SpansIn (h : eval.heap.Heap) : Prop :=
  ∀ (i : Nat) (c : eval.heap.Cell), h.cells.val[i]? = some c → CellSpans h c

/-- The ranges of the cells of a well formed heap lie in chunks: the index has the hash of every
cell, and a cell has a hash exactly when `view` reads it. -/
theorem spansIn_of_wf {nodes : List ir.program.Node} {h : eval.heap.Heap} (hw : WfHeap nodes h) :
    SpansIn h := by
  intro i c hc
  obtain ⟨x, hx, -⟩ := hw.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 i c hc
  exact (cellSpans_iff h c).mpr (hash_cell_ok_iff.mp ⟨x, hx⟩)

theorem getElem?_old {α : Type} {l l' : List α} (hp : l <+: l') {i : Nat} {x : α}
    (hi : i < l.length) (h : l'[i]? = some x) : l[i]? = some x := by
  obtain ⟨t, rfl⟩ := hp
  rwa [List.getElem?_append_left hi] at h

section Down

variable {h h' : eval.heap.Heap} (he : HeapExtends h h')

include he

theorem numberRep_down {x : eval.heap.Number} {r : math.rationals.Rational}
    (hx : NumberSpans h x) (hr : NumberRep h' x r) : NumberRep h x r := by
  cases x with
  | Small s => exact hr
  | Large neg s n =>
    obtain ⟨p, hp, hneg, -, hn, hnum, hden⟩ := hr
    have e := spanOf_extend he.words hx.1
    exact ⟨p, hp, hneg, hx.1, hn, by rw [← e]; exact hnum, by rw [← e]; exact hden⟩

theorem cellMeasRep_down {m : eval.heap.Measure} {n : Meas} (hm : MeasSpans h m)
    (hr : CellMeasRep h' m n) : CellMeasRep h m n := by
  cases m <;> cases n <;> simp only [CellMeasRep, MeasSpans] at hr hm ⊢
  exact ⟨hm, by rw [← spanOf_extend he.dims hm]; exact hr.2⟩

variable (hb : PartsBelow h)

include hb

theorem pathDown {i : Nat} {k : Key} (hk : PathRep h' i k) : i < h.cells.val.length →
    PathRep h i k := by
  induction hk with
  | nil h0 => intro hi; exact .nil (getElem?_old he.cells hi h0)
  | @push i p s k g h0 hp hs ih =>
    intro hi
    have c0 := getElem?_old he.cells hi h0
    have hlt := hb _ _ c0 p.val (by simp [cellParts])
    exact .push c0 (ih (by omega)) hs

end Down

/-- The cases of the recursors of the values, thunks, instances and frames for `heapRep_down`, for
the heap `h`, `he : HeapExtends h h'`, `hb : PartsBelow h` and `hs : SpansIn h`. -/
macro "down_cases" h:ident he:ident hb:ident hs:ident : tactic => `(tactic| (
  case k_bool => intro i b h0 hi; exact .bool (getElem?_old ($he).cells hi h0)
  case k_num =>
    intro i x r q h0 hr hv hq hi
    have c0 := getElem?_old ($he).cells hi h0
    exact .num c0 (numberRep_down $he ($hs _ _ c0) hr) hv hq
  case k_amt =>
    intro i x r m q n h0 hr hv hq hm hi
    have c0 := getElem?_old ($he).cells hi h0
    have hc := $hs _ _ c0
    exact .amt c0 (numberRep_down $he hc.1 hr) hv hq (cellMeasRep_down $he hc.2 hm)
  case k_radical =>
    intro i id s d a D h0 hm hd _ _ _ ih0 ih1 ih2 hi
    have c0 := getElem?_old ($he).cells hi h0
    have hp := $hb _ _ c0
    exact .radical c0 (cellMeasRep_down $he ($hs _ _ c0) hm) hd
      (ih0 (by have := hp id.constant.val (by simp [cellParts]); omega))
      (ih1 (by have := hp id.coefficient.val (by simp [cellParts]); omega))
      (ih2 (by have := hp id.radicand.val (by simp [cellParts]); omega))
  case k_pair =>
    intro i id s d e a D h0 hm hd he _ _ _ _ _ _ ih0 ih1 ih2 ih3 ih4 ih5 hi
    have c0 := getElem?_old ($he).cells hi h0
    have hp := $hb _ _ c0
    exact .pair c0 (cellMeasRep_down $he ($hs _ _ c0) hm) hd he
      (ih0 (by have := hp id.base.constant.val (by simp [cellParts]); omega))
      (ih1 (by have := hp id.base.coefficient.val (by simp [cellParts]); omega))
      (ih2 (by have := hp id.base.radicand.val (by simp [cellParts]); omega))
      (ih3 (by have := hp id.coefficient.val (by simp [cellParts]); omega))
      (ih4 (by have := hp id.mixed.val (by simp [cellParts]); omega))
      (ih5 (by have := hp id.radicand.val (by simp [cellParts]); omega))
  case k_text =>
    intro i s ps h0 _ hp hi
    have c0 := getElem?_old ($he).cells hi h0
    have hc : SpanIn ($h).words.val s := $hs _ _ c0
    exact .text c0 hc (by rw [← spanOf_extend ($he).words hc]; exact hp)
  case k_range =>
    intro i a b x y h0 _ _ ihx ihy hi
    have c0 := getElem?_old ($he).cells hi h0
    have hp := $hb _ _ c0
    exact .range c0 (ihx (by have := hp a.val (by simp [cellParts]); omega))
      (ihy (by have := hp b.val (by simp [cellParts]); omega))
  case k_list =>
    intro i s ts h0 _ _ ih hi
    have c0 := getElem?_old ($he).cells hi h0
    have hc : SpanIn ($h).ids.val s := $hs _ _ c0
    have hp := $hb _ _ c0
    have e := ($he).spanIds hc
    refine .list c0 hc ?_
    rw [← e]
    exact ih fun x hx => by
      rw [e] at hx
      have := hp x (by simpa [cellParts] using hx)
      omega
  case k_inst =>
    intro i j I h0 _ ih hi
    have c0 := getElem?_old ($he).cells hi h0
    have hp := $hb _ _ c0
    exact .inst c0 (ih (by have := hp j.val (by simp [cellParts]); omega))
  case k_keyed =>
    intro i s v rl h0 _ _ _ ih hi
    have c0 := getElem?_old ($he).cells hi h0
    have hc : SpanIn ($h).rows.val s ∧ SpanIn ($h).ids.val v := $hs _ _ c0
    have hp := $hb _ _ c0
    have e1 := spanOf_extend ($he).rows hc.1
    have e2 := ($he).spanIds hc.2
    refine .keyed c0 hc.1 hc.2 ?_
    rw [← e1, ← e2]
    refine ih (fun x hx => ?_) (fun r hr => ?_)
    · rw [e2] at hx
      have := hp x (by simp only [cellParts]; exact List.mem_append_right _ hx)
      omega
    · rw [e1] at hr
      have := hp r.instance.val (by
        simp only [cellParts]
        exact List.mem_append_left _ (List.mem_map_of_mem hr))
      omega
  case k_ready =>
    intro i v x h0 _ ih hi
    have c0 := getElem?_old ($he).cells hi h0
    have hp := $hb _ _ c0
    exact .ready c0 (ih (by have := hp v.val (by simp [cellParts]); omega))
  case k_pending =>
    intro i e f x Φ h0 hx _ ih hi
    have c0 := getElem?_old ($he).cells hi h0
    have hp := $hb _ _ c0
    exact .pending c0 hx (ih (by have := hp f.val (by simp [cellParts]); omega))
  case k_mk =>
    intro i d p s dl k al h0 hd hp' _ _ ih hi
    have c0 := getElem?_old ($he).cells hi h0
    have hc : SpanIn ($h).args.val s := $hs _ _ c0
    have hp := $hb _ _ c0
    have e := spanOf_extend ($he).args hc
    refine .mk c0 hd (pathDown $he $hb hp' (by have := hp p.val (by simp [cellParts]); omega)) hc ?_
    rw [← e]
    exact ih fun x hx => by
      rw [e] at hx
      have := hp x.thunk.val (by
        simp only [cellParts]
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem hx))
      omega
  case k_root =>
    intro i j o I ol h0 _ ho ihj hi
    have c0 := getElem?_old ($he).cells hi h0
    have hp := $hb _ _ c0
    exact .root c0 (ihj (by have := hp j.val (by simp [cellParts]); omega)) ho
  case k_cons =>
    intro i j p o b I bl ol t n e h0 _ ho _ hk hx _ ihj iht ihp hi
    have c0 := getElem?_old ($he).cells hi h0
    have hp := $hb _ _ c0
    exact .cons c0 (ihj (by have := hp j.val (by simp [cellParts]); omega)) ho
      (iht (by have := hp b.thunk.val (by simp [cellParts]); omega)) hk hx
      (ihp (by have := hp p.val (by simp [cellParts]); omega))
  case k_argsNil => intro _; exact .nil
  case k_argsCons =>
    intro a xs l t rest hl _ _ iht ihr hall
    exact .cons hl (iht (hall a (by simp))) (ihr fun x hx => hall x (by simp [hx]))
  case k_rowsNil => intro vs _ _; exact .nil
  case k_rowsCons =>
    intro vs r xs I ks rest _ hs1 _ _ ihi ihk ihr hv hrs
    exact .cons (ihi (hrs r (by simp))) hs1
      (ihk fun x hx => hv x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
      (ihr hv fun r' hr' => hrs r' (by simp [hr']))
  case k_thNil => intro _; exact .nil
  case k_thCons =>
    intro a b l1 l2 _ _ ih1 ih2 hall
    exact .cons (ih1 (hall _ (by simp))) (ih2 fun x hx => hall x (by simp [hx]))
  case k_vNil => intro _; exact .nil
  case k_vCons =>
    intro a b l1 l2 _ _ ih1 ih2 hall
    exact .cons (ih1 (hall _ (by simp))) (ih2 fun x hx => hall x (by simp [hx]))))

/-- The representations of the values, thunks, instances and frames at old ids of an extension of
a heap are representations in the heap. -/
theorem heapRep_down {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (he : HeapExtends h h') (hb : PartsBelow h) (hs : SpansIn h) :
    (∀ i v, ValueRep nodes h' i v → i < h.cells.val.length → ValueRep nodes h i v) ∧
    (∀ i v, ThunkRep nodes h' i v → i < h.cells.val.length → ThunkRep nodes h i v) ∧
    (∀ i v, InstanceRep nodes h' i v → i < h.cells.val.length → InstanceRep nodes h i v) ∧
    (∀ i v, FrameRep nodes h' i v → i < h.cells.val.length → FrameRep nodes h i v) := by
  refine ⟨fun i v hv => ?_, fun i v hv => ?_, fun i v hv => ?_, fun i v hv => ?_⟩
  · refine ValueRep.rec
      (motive_1 := fun i v _ => i < h.cells.val.length → ValueRep nodes h i v)
      (motive_2 := fun i t _ => i < h.cells.val.length → ThunkRep nodes h i t)
      (motive_3 := fun i I _ => i < h.cells.val.length → InstanceRep nodes h i I)
      (motive_4 := fun i Φ _ => i < h.cells.val.length → FrameRep nodes h i Φ)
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
    down_cases h he hb hs
  · refine ThunkRep.rec
      (motive_1 := fun i v _ => i < h.cells.val.length → ValueRep nodes h i v)
      (motive_2 := fun i t _ => i < h.cells.val.length → ThunkRep nodes h i t)
      (motive_3 := fun i I _ => i < h.cells.val.length → InstanceRep nodes h i I)
      (motive_4 := fun i Φ _ => i < h.cells.val.length → FrameRep nodes h i Φ)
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
    down_cases h he hb hs
  · refine InstanceRep.rec
      (motive_1 := fun i v _ => i < h.cells.val.length → ValueRep nodes h i v)
      (motive_2 := fun i t _ => i < h.cells.val.length → ThunkRep nodes h i t)
      (motive_3 := fun i I _ => i < h.cells.val.length → InstanceRep nodes h i I)
      (motive_4 := fun i Φ _ => i < h.cells.val.length → FrameRep nodes h i Φ)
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
    down_cases h he hb hs
  · refine FrameRep.rec
      (motive_1 := fun i v _ => i < h.cells.val.length → ValueRep nodes h i v)
      (motive_2 := fun i t _ => i < h.cells.val.length → ThunkRep nodes h i t)
      (motive_3 := fun i I _ => i < h.cells.val.length → InstanceRep nodes h i I)
      (motive_4 := fun i Φ _ => i < h.cells.val.length → FrameRep nodes h i Φ)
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
    down_cases h he hb hs

section Down

variable {nodes : List ir.program.Node} {h h' : eval.heap.Heap} (he : HeapExtends h h')
  (hb : PartsBelow h) (hs : SpansIn h)

include he hb hs

theorem repDown {i : Nat} {v : Value} (hv : ValueRep nodes h' i v) :
    i < h.cells.val.length → ValueRep nodes h i v :=
  (heapRep_down he hb hs).1 i v hv

theorem thunkDown {i : Nat} {v : Ir.Thunk} (hv : ThunkRep nodes h' i v) :
    i < h.cells.val.length → ThunkRep nodes h i v :=
  (heapRep_down he hb hs).2.1 i v hv

theorem instanceDown {i : Nat} {v : Instance} (hv : InstanceRep nodes h' i v) :
    i < h.cells.val.length → InstanceRep nodes h i v :=
  (heapRep_down he hb hs).2.2.1 i v hv

theorem frameDown {i : Nat} {v : Frame} (hv : FrameRep nodes h' i v) :
    i < h.cells.val.length → FrameRep nodes h i v :=
  (heapRep_down he hb hs).2.2.2 i v hv

theorem valuesDown {l : List Nat} {a : List Value} (hl : List.Forall₂ (ValueRep nodes h') l a) :
    (∀ x ∈ l, x < h.cells.val.length) → List.Forall₂ (ValueRep nodes h) l a := by
  induction hl with
  | nil => intro _; exact .nil
  | cons h1 _ ih =>
    intro hall
    exact .cons (repDown he hb hs h1 (hall _ (by simp))) (ih fun x hx => hall x (by simp [hx]))

theorem subjectDown {i : Nat} {s : Subject} (hv : SubjectRep nodes h' i s) :
    i < h.cells.val.length → SubjectRep nodes h i s := by
  intro hi
  cases hv with
  | @mk p m en k ml bl h0 hp hm _ hbn =>
    have c0 := getElem?_old he.cells hi h0
    have hc : SpanIn h.enclosings.val en := hs _ _ c0
    have := hb _ _ c0 p.val (by simp [cellParts])
    exact .mk c0 (pathDown he hb hp (by omega)) hm hc
      (by rw [← spanOf_extend he.enclosings hc]; exact hbn)

theorem reqDown {r : eval.heap.Req} {q : Requirement} (hsp : ReqSpans h r)
    (hr : ReqRep nodes h' r q) : (∀ x ∈ reqParts h r, x < h.cells.val.length) →
    ReqRep nodes h r q := by
  intro hall
  cases r <;> cases q <;> simp only [ReqRep, ReqSpans, reqParts] at hr hsp hall ⊢
  all_goals first
    | exact hr
    | exact repDown he hb hs hr (hall _ (by simp))
    | exact ⟨hr.1, hr.2.1, repDown he hb hs hr.2.2 (hall _ (by simp))⟩
    | (obtain ⟨t, ht, hT⟩ := hr
       obtain ⟨t0, ht0⟩ : ∃ t0, h.types.val[_]? = some t0 :=
         ⟨_, List.getElem?_eq_getElem hsp⟩
       rw [he.type ht0] at ht
       cases ht
       exact ⟨t, ht0, hT⟩)
    | (obtain ⟨ho, -, hv⟩ := hr
       have e := he.spanIds hsp
       exact ⟨ho, hsp, valuesDown he hb hs (by rw [← e]; exact hv) hall⟩)
    | (obtain ⟨-, hv⟩ := hr
       have e := he.spanIds hsp
       exact ⟨hsp, valuesDown he hb hs (by rw [← e]; exact hv) hall⟩)
    | (obtain ⟨hm, hu, x, hx, hv, hq⟩ := hr
       exact ⟨hm, hu, x, numberRep_down he hsp hx, hv, hq⟩)

theorem sourceDown {i : Nat} {s : Source} (hv : SourceRep nodes h' i s) :
    i < h.cells.val.length → SourceRep nodes h i s := by
  intro hi
  cases hv with
  | @mk j r s q h0 hsj hr =>
    have c0 := getElem?_old he.cells hi h0
    have hc : ReqSpans h r := hs _ _ c0
    have hp := hb _ _ c0
    exact .mk c0 (subjectDown he hb hs hsj (by have := hp j.val (by simp [cellParts]); omega))
      (reqDown he hb hs hc hr fun x hx => by
        have := hp x (by simp only [cellParts]; exact List.mem_cons_of_mem _ hx)
        omega)

/-- The sources of a violation cell that is old. -/
theorem sourcesDown {i : Nat} {ss : List Source} (hv : SourcesRep nodes h' i ss) :
    i < h.cells.val.length → SourcesRep nodes h i ss := by
  intro hi
  obtain ⟨s, h0, -, hf⟩ := hv
  have c0 := getElem?_old he.cells hi h0
  have hc : SpanIn h.ids.val s := hs _ _ c0
  have hp := hb _ _ c0
  rw [he.spanIds hc] at hf
  refine ⟨s, c0, hc, ?_⟩
  have hall : ∀ x ∈ spanIds h s, x < h.cells.val.length := fun x hx => by
    have := hp x (by simpa [cellParts] using hx)
    omega
  clear hp
  generalize spanIds h s = l at hf hall
  induction hf with
  | nil => exact .nil
  | cons h1 _ ih =>
    exact .cons (sourceDown he hb hs h1 (hall _ (by simp)))
      (ih fun x hx => hall x (by simp [hx]))

end Down

end Lemma.Link.Lists
