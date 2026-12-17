module
public import Proofs.Heap.Bind
public import Proofs.Heap.Mono
public import Proofs.Steps.SimpleSameHeap
public import Proofs.Heap.Slots

/-! Reading the heap: a range of an array (`range_of`, `Heap::ids_of`, ...), a cell as a draft
(`view`), the hash of a draft and of a cell, and the comparison of drafts (`same_draft`), which is
equality. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir Lemma.Link

/-! ## Results -/

theorem usize_sub_eq_ok {x y z : Usize} :
    x - y = ok z ↔ y.val ≤ x.val ∧ z.val = x.val - y.val := by
  constructor
  · intro h
    have := UScalar.sub_equiv x y
    rw [h] at this
    simp at this
    exact ⟨this.1, by omega⟩
  · rintro ⟨hb, hz⟩
    obtain ⟨w, hw, hwv⟩ := spec_imp_exists (Usize.sub_spec (x := x) (y := y) hb)
    rw [hw]
    congr 1
    exact UScalar.eq_of_val_eq (by rw [hwv.1, hz])

theorem usize_add_eq_ok {x y z : Usize} :
    x + y = ok z ↔ x.val + y.val ≤ Usize.max ∧ z.val = x.val + y.val := by
  constructor
  · intro h
    have := UScalar.add_equiv x y
    rw [h] at this
    simp at this
    exact ⟨by have := this.1; scalar_tac, this.2.1⟩
  · rintro ⟨hb, hz⟩
    obtain ⟨w, hw, hwv⟩ := spec_imp_exists (Usize.add_spec (x := x) (y := y) hb)
    rw [hw]
    congr 1
    exact UScalar.eq_of_val_eq (by rw [hwv, hz])

/-! ## Ranges -/

theorem range_of_eq_ok_iff {α : Type} (xs : alloc.vec.Vec (alloc.vec.Vec α)) (s : eval.heap.Span)
    (sl : Slice α) :
    eval.heap.range_of (alloc.vec.Vec.deref xs) s = ok sl ↔
      SpanIn xs.val s ∧ sl.val = spanOf xs.val s := by
  unfold eval.heap.range_of SpanIn spanOf
  have hd : (alloc.vec.Vec.deref xs)[s.chunk]? = xs.val[s.chunk.val]? := by
    simp [alloc.vec.Vec.deref]
  simp only [Slice.index_usize, hd]
  cases hc : xs.val[s.chunk.val]? with
  | none => simp
  | some c =>
    simp only [bind_ok]
    rw [bind_eq_ok]
    simp only [usize_add_eq_ok, alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
    have hcv : c.slice.val = c.val := rfl
    have hmax : c.val.length ≤ Usize.max := c.slice.property
    constructor
    · rintro ⟨a, ⟨hb, ha⟩, hx⟩
      split_ifs at hx with hif
      · simp only [ok.injEq] at hx
        subst hx
        have h2 : a.val ≤ c.val.length := hif.2
        refine ⟨⟨c, rfl, by omega⟩, ?_⟩
        rw [Slice.from_val, hcv, ha]
        simp [List.slice]
      · simp at hx
    · rintro ⟨⟨c', hc', hl⟩, hsl⟩
      cases hc'
      obtain ⟨a, ha, hav⟩ := spec_imp_exists (Usize.add_spec (x := s.start) (y := s.len)
        (by omega))
      refine ⟨a, usize_add_eq_ok.mp ha, ?_⟩
      have hav' : a.val = s.start.val + s.len.val := (usize_add_eq_ok.mp ha).2
      rw [ite_eq_left ⟨by scalar_tac, by show a.val ≤ c.val.length; omega⟩]
      congr 1
      apply Slice.ext
      rw [Slice.from_val, hcv, hav', hsl]
      simp [List.slice]


section Accessors

variable (heap : eval.heap.Heap) (s : eval.heap.Span)

theorem ids_of_eq_ok_iff (sl : Slice Usize) :
    heap.ids_of s = ok sl ↔ SpanIn heap.ids.val s ∧ sl.val = spanOf heap.ids.val s :=
  range_of_eq_ok_iff _ _ _

theorem words_of_eq_ok_iff (sl : Slice U32) :
    heap.words_of s = ok sl ↔ SpanIn heap.words.val s ∧ sl.val = spanOf heap.words.val s :=
  range_of_eq_ok_iff _ _ _

theorem dims_of_eq_ok_iff (sl : Slice (Usize × I64)) :
    heap.dims_of s = ok sl ↔ SpanIn heap.dims.val s ∧ sl.val = spanOf heap.dims.val s :=
  range_of_eq_ok_iff _ _ _

theorem rows_of_eq_ok_iff (sl : Slice eval.heap.Row) :
    heap.rows_of s = ok sl ↔ SpanIn heap.rows.val s ∧ sl.val = spanOf heap.rows.val s :=
  range_of_eq_ok_iff _ _ _

theorem args_of_eq_ok_iff (sl : Slice eval.heap.Arg) :
    heap.args_of s = ok sl ↔ SpanIn heap.args.val s ∧ sl.val = spanOf heap.args.val s :=
  range_of_eq_ok_iff _ _ _

theorem enclosings_of_eq_ok_iff (sl : Slice eval.heap.Enclosing) :
    heap.enclosings_of s = ok sl ↔
      SpanIn heap.enclosings.val s ∧ sl.val = spanOf heap.enclosings.val s :=
  range_of_eq_ok_iff _ _ _

end Accessors

/-- A range split in two after `n` elements: both parts lie in the chunk exactly when the range
does, and they are its first `n` elements and the rest. -/
theorem split_range_iff {α : Type} (xs : alloc.vec.Vec (alloc.vec.Vec α)) (s : eval.heap.Span)
    (n : Usize) (a b : Slice α) :
    (∃ i i1, eval.heap.range_of (alloc.vec.Vec.deref xs) { s with len := n } = ok a ∧
      s.start + n = ok i ∧ s.len - n = ok i1 ∧
      eval.heap.range_of (alloc.vec.Vec.deref xs) { s with start := i, len := i1 } = ok b) ↔
    SpanIn xs.val s ∧ n.val ≤ s.len.val ∧ a.val = (spanOf xs.val s).take n.val ∧
      b.val = (spanOf xs.val s).drop n.val := by
  simp only [range_of_eq_ok_iff, usize_add_eq_ok, usize_sub_eq_ok]
  unfold SpanIn spanOf
  cases hc : xs.val[s.chunk.val]? with
  | none => simp
  | some c =>
    simp only [hc, Option.some.injEq, exists_eq_left']
    have hmax : c.val.length ≤ Usize.max := c.slice.property
    constructor
    · rintro ⟨i, i1, ⟨h1, ha⟩, ⟨_, hi⟩, ⟨hn, hi1⟩, ⟨h2, hb⟩⟩
      refine ⟨by omega, hn, ?_, ?_⟩
      · rw [ha, List.take_take, Nat.min_eq_left hn]
      · rw [hb, hi, hi1, List.drop_take, List.drop_drop]
    · rintro ⟨hl, hn, ha, hb⟩
      obtain ⟨i, hi, hiv⟩ := spec_imp_exists (Usize.add_spec (x := s.start) (y := n) (by omega))
      obtain ⟨i1, hi1, hi1v⟩ := spec_imp_exists (Usize.sub_spec (x := s.len) (y := n) hn)
      have hiv' := (usize_add_eq_ok.mp hi).2
      have hi1v' := (usize_sub_eq_ok.mp hi1).2
      refine ⟨i, i1, ⟨by omega, ?_⟩, ⟨by omega, hiv'⟩, ⟨hn, hi1v'⟩,
        ⟨by omega, ?_⟩⟩
      · rw [ha, List.take_take, Nat.min_eq_left hn]
      · rw [hb, hiv', hi1v', List.drop_take, List.drop_drop]

/-! ## Cells as drafts -/

/-- The number of a cell as a draft: the small form, or the sign and the limbs of the numerator and
of the denominator, read from the range of the words. -/
def NumberDraftOf (heap : eval.heap.Heap) : eval.heap.Number → eval.heap.NumberDraft → Prop
  | .Small s, .Small t => s = t
  | .Large neg s n, .Large neg' a b => neg = neg' ∧ SpanIn heap.words.val s ∧ n.val ≤ s.len.val ∧
      a.val = (spanOf heap.words.val s).take n.val ∧ b.val = (spanOf heap.words.val s).drop n.val
  | _, _ => False

/-- The measure of a cell as a draft. -/
def MeasDraftOf (heap : eval.heap.Heap) : eval.heap.Measure → eval.heap.MeasDraft → Prop
  | .Ratio, .Ratio => True
  | .Dimension s, .Dimension d => SpanIn heap.dims.val s ∧ d.val = spanOf heap.dims.val s
  | _, _ => False

/-- The requirement of a cell as a draft. -/
def ReqDraftOf (heap : eval.heap.Heap) : eval.heap.Req → eval.heap.ReqDraft → Prop
  | .Present, .Present => True
  | .Shape u, .Shape t => heap.types.val[u.val]? = some t
  | .DivisorNotZero, .DivisorNotZero => True
  | .StepPositive u, .StepPositive v => u = v
  | .InsideDomain o s, .InsideDomain p a =>
    o = p ∧ SpanIn heap.ids.val s ∧ a.val = spanOf heap.ids.val s
  | .WithinExactLimit o, .WithinExactLimit p => o = p
  | .PrecisionEnough o s, .PrecisionEnough p a =>
    o = p ∧ SpanIn heap.ids.val s ∧ a.val = spanOf heap.ids.val s
  | .ScalePositive m u x, .ScalePositive m' u' y => m = m' ∧ u = u' ∧ NumberDraftOf heap x y
  | .ExactScalePositive m u x, .ExactScalePositive n v y => m = n ∧ u = v ∧ x = y
  | .ListNotEmpty, .ListNotEmpty => True
  | .CountWhole u, .CountWhole v => u = v
  | .Match s, .Match a => SpanIn heap.ids.val s ∧ a.val = spanOf heap.ids.val s
  | .KeyContainsValue u, .KeyContainsValue v => u = v
  | .KeysDistinct s, .KeysDistinct a => SpanIn heap.ids.val s ∧ a.val = spanOf heap.ids.val s
  | .Stated g s, .Stated g' a => g = g' ∧ SpanIn heap.ids.val s ∧ a.val = spanOf heap.ids.val s
  | _, _ => False

/-- A cell of the heap is the draft `d`: of one form, with the same fields, and its ranges read
from the arrays of the heap. `view heap c = ok d` exactly when this holds (`view_eq_ok_iff`). -/
def CellDraft (heap : eval.heap.Heap) : eval.heap.Cell → eval.heap.Draft → Prop
  | .PathEnd, .PathEnd => True
  | .PathPush p s, .PathPush q t => p = q ∧ s = t
  | .Bool b, .Bool b' => b = b'
  | .Num x, .Num y => NumberDraftOf heap x y
  | .Radical x s, .Radical y d => x = y ∧ SpanIn heap.dims.val s ∧ d.val = spanOf heap.dims.val s
  | .Pair x s, .Pair y d => x = y ∧ SpanIn heap.dims.val s ∧ d.val = spanOf heap.dims.val s
  | .Amount x m, .Amount y n => NumberDraftOf heap x y ∧ MeasDraftOf heap m n
  | .Text s, .Text w => SpanIn heap.words.val s ∧ w.val = spanOf heap.words.val s
  | .Range a b, .Range a' b' => a = a' ∧ b = b'
  | .List s, .List l => SpanIn heap.ids.val s ∧ l.val = spanOf heap.ids.val s
  | .Inst i, .Inst j => i = j
  | .Keyed r v, .Keyed rs vs => SpanIn heap.rows.val r ∧ rs.val = spanOf heap.rows.val r ∧
      SpanIn heap.ids.val v ∧ vs.val = spanOf heap.ids.val v
  | .Ready v, .Ready w => v = w
  | .Pending e f, .Pending e' f' => e = e' ∧ f = f'
  | .Instance d p s, .Instance d' p' a => d = d' ∧ p = p' ∧ SpanIn heap.args.val s ∧
      a.val = spanOf heap.args.val s
  | .FrameRoot i o, .FrameRoot j p => i = j ∧ o = p
  | .Frame i o b f, .Frame j p c g => i = j ∧ o = p ∧ b = c ∧ f = g
  | .Subject p m s, .Subject q n e => p = q ∧ m = n ∧ SpanIn heap.enclosings.val s ∧
      e.val = spanOf heap.enclosings.val s
  | .Source s r, .Source t q => s = t ∧ ReqDraftOf heap r q
  | .Violation s, .Violation l => SpanIn heap.ids.val s ∧ l.val = spanOf heap.ids.val s
  | _, _ => False

theorem number_view_eq_ok_iff (heap : eval.heap.Heap) (x : eval.heap.Number)
    (nd : eval.heap.NumberDraft) :
    eval.heap.number_view heap x = ok nd ↔ NumberDraftOf heap x nd := by
  cases x with
  | Small s => cases nd <;> simp [eval.heap.number_view, NumberDraftOf]
  | Large neg s n =>
    unfold eval.heap.number_view
    simp only [bind_eq_ok]
    cases nd with
    | Small t => simp [NumberDraftOf]
    | Large neg' a b =>
      simp only [NumberDraftOf, ok.injEq, eval.heap.NumberDraft.Large.injEq]
      constructor
      · rintro ⟨s2, h1, i, h2, i1, h3, s4, h4, rfl, rfl, rfl⟩
        exact ⟨rfl, (split_range_iff heap.words s n s2 s4).mp ⟨i, i1, h1, h2, h3, h4⟩⟩
      · rintro ⟨rfl, hs⟩
        obtain ⟨i, i1, h1, h2, h3, h4⟩ := (split_range_iff heap.words s n a b).mpr hs
        exact ⟨a, h1, i, h2, i1, h3, b, h4, rfl, rfl, rfl⟩

theorem measure_view_eq_ok_iff (heap : eval.heap.Heap) (m : eval.heap.Measure)
    (md : eval.heap.MeasDraft) :
    eval.heap.measure_view heap m = ok md ↔ MeasDraftOf heap m md := by
  cases m <;> cases md <;>
    simp [eval.heap.measure_view, MeasDraftOf, bind_eq_ok, range_of_eq_ok_iff]

theorem req_view_eq_ok_iff (heap : eval.heap.Heap) (r : eval.heap.Req) (rd : eval.heap.ReqDraft) :
    eval.heap.req_view heap r = ok rd ↔ ReqDraftOf heap r rd := by
  cases r <;> cases rd
  all_goals
    simp [eval.heap.req_view, ReqDraftOf, bind_eq_ok, range_of_eq_ok_iff,
      vec_index_usize_eq_ok_iff, number_view_eq_ok_iff]
  all_goals tauto

/-- `view` reads a cell as the draft that it is (`CellDraft`), and fails when a range of it does
not lie in a chunk of its array. -/
theorem view_eq_ok_iff (heap : eval.heap.Heap) (c : eval.heap.Cell) (d : eval.heap.Draft) :
    eval.heap.view heap c = ok d ↔ CellDraft heap c d := by
  cases c <;> cases d <;>
    simp [eval.heap.view, CellDraft, bind_eq_ok, range_of_eq_ok_iff, number_view_eq_ok_iff,
      measure_view_eq_ok_iff, req_view_eq_ok_iff, dims_of_eq_ok_iff]
  all_goals tauto

/-! ## Comparing drafts -/

theorem ok_decide_spec (p : Prop) [Decidable p] :
    (ok (decide p) : Result Bool) ⦃ r => r = true ↔ p ⦄ := by
  simp

/-- A comparison that is a conjunction of two. -/
theorem and_step {P Q : Prop} {m n : Result Bool} (hm : m ⦃ r => r = true ↔ P ⦄)
    (hn : P → n ⦃ r => r = true ↔ Q ⦄) :
    Std.bind m (fun b => if b = true then n else ok false) ⦃ r => r = true ↔ P ∧ Q ⦄ := by
  apply spec_bind hm
  intro b hb
  by_cases h : b = true
  · simp only [h, ite_true]
    exact spec_mono (hn (hb.mp h)) (fun r hr => by rw [hr]; exact ⟨fun hq => ⟨hb.mp h, hq⟩, fun h => h.2⟩)
  · have hb' : b = false := by simpa using h
    subst hb'
    simp only [Bool.false_eq_true, ite_false, spec_ok]
    constructor
    · intro h0; exact absurd h0 (by simp)
    · intro hp; exact absurd (hb.mpr hp.1) h

/-- A comparison that tests a proposition first. -/
theorem ite_step {P Q : Prop} [Decidable P] {n : Result Bool} (hn : P → n ⦃ r => r = true ↔ Q ⦄) :
    (if P then n else ok false) ⦃ r => r = true ↔ P ∧ Q ⦄ := by
  by_cases h : P
  · have e : (if P then n else ok false) = n := by simp [h]
    rw [e]
    exact spec_mono (hn h) (fun r hr => by rw [hr]; exact ⟨fun hq => ⟨h, hq⟩, fun h => h.2⟩)
  · simp [h]

theorem spec_iff_trans {m : Result Bool} {P Q : Prop} (h : m ⦃ r => r = true ↔ P ⦄) (e : P ↔ Q) :
    m ⦃ r => r = true ↔ Q ⦄ :=
  spec_mono h (fun _ hr => hr.trans e)

theorem slice_step {α : Type} {m : Result Bool} {a b : Slice α}
    (h : m ⦃ r => r = true ↔ a.val = b.val ⦄) : m ⦃ r => r = true ↔ a = b ⦄ :=
  spec_mono h (fun _ hr => hr.trans (Slice.eq_iff a b).symm)

syntax "same_step" : tactic
macro_rules
  | `(tactic| same_step) => `(tactic| first
    | (with_reducible apply and_step
       · same_step
       · intro _; same_step)
    | (with_reducible apply ite_step; intro _; same_step)
    | with_reducible exact ok_decide_spec _
    | with_reducible exact s1_same_seg _ _
    | with_reducible exact s1_same_option _ _
    | with_reducible exact s1_same_bind _ _
    | with_reducible exact s1_same_number _ _
    | with_reducible exact s1_same_ty _ _
    | with_reducible exact s1_same_op _ _
    | with_reducible exact slice_step (s1_same_ids _ _)
    | with_reducible exact slice_step (s1_same_words _ _)
    | with_reducible exact slice_step (s1_same_rows _ _)
    | with_reducible exact slice_step (s1_same_args _ _)
    | with_reducible exact slice_step (s1_same_enclosing _ _)
    | with_reducible exact slice_step (s1_same_dimension _ _))

theorem same_measure_spec (a b : eval.heap.MeasDraft) :
    eval.heap.same_measure a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a <;> cases b <;> simp only [eval.heap.same_measure]
  all_goals first
    | (simp; done)
    | (apply spec_iff_trans
       · same_step
       · simp)

/-- `same_step` also compares measures (`same_measure_spec`). -/
macro_rules
  | `(tactic| same_step) => `(tactic| with_reducible exact same_measure_spec _ _)

theorem same_req_spec (a b : eval.heap.ReqDraft) :
    eval.heap.same_req a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a <;> cases b <;> simp only [eval.heap.same_req]
  all_goals first
    | (simp; done)
    | (apply spec_iff_trans
       · same_step
       · simp)

/-- `same_step` also compares requirements (`same_req_spec`). -/
macro_rules
  | `(tactic| same_step) => `(tactic| with_reducible exact same_req_spec _ _)

theorem same_quadratic_spec (x y : eval.exact.StoredQuadratic) :
    eval.exact.StoredQuadratic.Insts.CoreCmpPartialEqStoredQuadratic.eq x y
      ⦃ r => r = true ↔ x = y ⦄ := by
  cases x; cases y
  unfold eval.exact.StoredQuadratic.Insts.CoreCmpPartialEqStoredQuadratic.eq
  apply spec_iff_trans
  · same_step
  · simp

macro_rules
  | `(tactic| same_step) => `(tactic| with_reducible exact same_quadratic_spec _ _)

theorem same_pair_spec (x y : eval.exact.StoredPair) :
    eval.exact.StoredPair.Insts.CoreCmpPartialEqStoredPair.eq x y
      ⦃ r => r = true ↔ x = y ⦄ := by
  cases x; cases y
  unfold eval.exact.StoredPair.Insts.CoreCmpPartialEqStoredPair.eq
  apply spec_iff_trans
  · same_step
  · simp

macro_rules
  | `(tactic| same_step) => `(tactic| with_reducible exact same_pair_spec _ _)

/-- `same_draft` is the equality of drafts. -/
theorem same_draft_spec (a b : eval.heap.Draft) :
    eval.heap.same_draft a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a <;> cases b <;> simp only [eval.heap.same_draft]
  all_goals first
    | (simp; done)
    | (apply spec_iff_trans
       · same_step
       · simp)

theorem same_draft_eq (a b : eval.heap.Draft) : ∃ r, eval.heap.same_draft a b = ok r ∧ (r = true ↔ a = b) :=
  spec_imp_exists (same_draft_spec a b)

/-! ## Hashes -/

@[step]
theorem mix_spec (h x : Usize) : eval.heap.mix h x ⦃ _ => True ⦄ := by
  simp [eval.heap.mix, lift]

@[step]
theorem mix_words_loop_spec (a : Slice U32) (r i : Usize) :
    eval.heap.mix_words_loop a r i ⦃ _ => True ⦄ := by
  unfold eval.heap.mix_words_loop
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => a.val.length - q.2.val)
    (inv := fun _ => True)
  · rintro ⟨r, j⟩ -
    unfold eval.heap.mix_words_loop.body
    by_cases hlt : j < Slice.len a
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < a.val.length := by have := Slice.len_val a; scalar_tac
      step*
    · simp [hlt]
  · trivial

@[step]
theorem mix_ids_loop_spec (a : Slice Usize) (r i : Usize) :
    eval.heap.mix_ids_loop a r i ⦃ _ => True ⦄ := by
  unfold eval.heap.mix_ids_loop
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => a.val.length - q.2.val)
    (inv := fun _ => True)
  · rintro ⟨r, j⟩ -
    unfold eval.heap.mix_ids_loop.body
    by_cases hlt : j < Slice.len a
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < a.val.length := by have := Slice.len_val a; scalar_tac
      step*
    · simp [hlt]
  · trivial

@[step]
theorem mix_measure_loop_spec (a : Slice (Usize × I64)) (r i : Usize) :
    eval.heap.mix_measure_loop a r i ⦃ _ => True ⦄ := by
  unfold eval.heap.mix_measure_loop
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => a.val.length - q.2.val)
    (inv := fun _ => True)
  · rintro ⟨r, j⟩ -
    unfold eval.heap.mix_measure_loop.body
    by_cases hlt : j < Slice.len a
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < a.val.length := by have := Slice.len_val a; scalar_tac
      step*
    · simp [hlt]
  · trivial

@[step]
theorem hash_draft_loop0_spec (a : Slice eval.heap.Row) (r i : Usize) :
    eval.heap.hash_draft_loop0 a r i ⦃ _ => True ⦄ := by
  unfold eval.heap.hash_draft_loop0
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => a.val.length - q.2.val)
    (inv := fun _ => True)
  · rintro ⟨r, j⟩ -
    unfold eval.heap.hash_draft_loop0.body
    by_cases hlt : j < Slice.len a
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < a.val.length := by have := Slice.len_val a; scalar_tac
      step*
    · simp [hlt]
  · trivial

@[step]
theorem hash_draft_loop1_spec (a : Slice eval.heap.Arg) (r i : Usize) :
    eval.heap.hash_draft_loop1 a r i ⦃ _ => True ⦄ := by
  unfold eval.heap.hash_draft_loop1
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => a.val.length - q.2.val)
    (inv := fun _ => True)
  · rintro ⟨r, j⟩ -
    unfold eval.heap.hash_draft_loop1.body
    by_cases hlt : j < Slice.len a
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < a.val.length := by have := Slice.len_val a; scalar_tac
      step*
    · simp [hlt]
  · trivial

@[step]
theorem hash_draft_loop2_spec (a : Slice eval.heap.Enclosing) (r i : Usize) :
    eval.heap.hash_draft_loop2 a r i ⦃ _ => True ⦄ := by
  unfold eval.heap.hash_draft_loop2
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => a.val.length - q.2.val)
    (inv := fun _ => True)
  · rintro ⟨r, j⟩ -
    unfold eval.heap.hash_draft_loop2.body
    by_cases hlt : j < Slice.len a
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < a.val.length := by have := Slice.len_val a; scalar_tac
      step*
    · simp [hlt]
  · trivial

@[step]
theorem mix_words_spec (h : Usize) (a : Slice U32) : eval.heap.mix_words h a ⦃ _ => True ⦄ := by
  unfold eval.heap.mix_words; step*

@[step]
theorem mix_ids_spec (h : Usize) (a : Slice Usize) : eval.heap.mix_ids h a ⦃ _ => True ⦄ := by
  unfold eval.heap.mix_ids; step*

@[step]
theorem hash_component_spec (x : I128) : eval.heap.hash_component x ⦃ _ => True ⦄ := by
  unfold eval.heap.hash_component
  step*

@[step]
theorem mix_number_spec (h : Usize) (x : eval.heap.NumberDraft) :
    eval.heap.mix_number h x ⦃ _ => True ⦄ := by
  unfold eval.heap.mix_number
  cases x <;> step*

@[step]
theorem mix_measure_spec (h : Usize) (x : eval.heap.MeasDraft) :
    eval.heap.mix_measure h x ⦃ _ => True ⦄ := by
  unfold eval.heap.mix_measure
  cases x <;> step*

@[step]
theorem mix_seg_spec (h : Usize) (x : eval.heap.Seg) : eval.heap.mix_seg h x ⦃ _ => True ⦄ := by
  unfold eval.heap.mix_seg
  cases x <;> step*

@[step]
theorem mix_option_spec (h : Usize) (x : Option Usize) :
    eval.heap.mix_option h x ⦃ _ => True ⦄ := by
  unfold eval.heap.mix_option
  cases x <;> step*

@[step]
theorem mix_req_spec (h : Usize) (x : eval.heap.ReqDraft) :
    eval.heap.mix_req h x ⦃ _ => True ⦄ := by
  unfold eval.heap.mix_req
  cases x <;> step*

@[step]
theorem mix_quadratic_spec (h : Usize) (x : eval.exact.StoredQuadratic) :
    eval.heap.mix_quadratic h x ⦃ _ => True ⦄ := by
  unfold eval.heap.mix_quadratic
  step*

/-- Every draft has a hash. -/
@[step]
theorem hash_draft_spec (d : eval.heap.Draft) : eval.heap.hash_draft d ⦃ _ => True ⦄ := by
  unfold eval.heap.hash_draft
  cases d <;> step*

theorem hash_draft_ok (d : eval.heap.Draft) : ∃ h, eval.heap.hash_draft d = ok h := by
  obtain ⟨h, hh, -⟩ := spec_imp_exists (hash_draft_spec d)
  exact ⟨h, hh⟩

/-- The hash of a cell is that of the draft it is. -/
theorem hash_cell_eq {heap : eval.heap.Heap} {c : eval.heap.Cell} {d : eval.heap.Draft}
    (h : eval.heap.view heap c = ok d) : eval.heap.hash_cell heap c = eval.heap.hash_draft d := by
  simp [eval.heap.hash_cell, h]

/-- A cell has a hash exactly when it is a draft of the heap. -/
theorem hash_cell_ok_iff {heap : eval.heap.Heap} {c : eval.heap.Cell} :
    (∃ h, eval.heap.hash_cell heap c = ok h) ↔ ∃ d, eval.heap.view heap c = ok d := by
  constructor
  · rintro ⟨h, hh⟩
    unfold eval.heap.hash_cell at hh
    obtain ⟨d, hd, -⟩ := (bind_eq_ok _ _ _).mp hh
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    rw [hash_cell_eq hd]
    exact hash_draft_ok d

/-! ## The ranges of a cell -/

/-- The range of the limbs of a large number lies in a chunk, with the numerator in it. -/
def NumberSpans (heap : eval.heap.Heap) : eval.heap.Number → Prop
  | .Small _ => True
  | .Large _ s n => SpanIn heap.words.val s ∧ n.val ≤ s.len.val

def MeasSpans (heap : eval.heap.Heap) : eval.heap.Measure → Prop
  | .Ratio => True
  | .Dimension s => SpanIn heap.dims.val s

def ReqSpans (heap : eval.heap.Heap) : eval.heap.Req → Prop
  | .Shape u => u.val < heap.types.val.length
  | .InsideDomain _ s => SpanIn heap.ids.val s
  | .PrecisionEnough _ s => SpanIn heap.ids.val s
  | .ScalePositive _ _ x => NumberSpans heap x
  | .Match s => SpanIn heap.ids.val s
  | .KeysDistinct s => SpanIn heap.ids.val s
  | .Stated _ s => SpanIn heap.ids.val s
  | _ => True

/-- The ranges of a cell lie in chunks of their arrays (and the type of a `Shape` is in the
types): exactly the cells that `view` reads (`cellSpans_iff`). -/
def CellSpans (heap : eval.heap.Heap) : eval.heap.Cell → Prop
  | .Num x => NumberSpans heap x
  | .Radical _ s | .Pair _ s => SpanIn heap.dims.val s
  | .Amount x m => NumberSpans heap x ∧ MeasSpans heap m
  | .Text s => SpanIn heap.words.val s
  | .List s => SpanIn heap.ids.val s
  | .Keyed r v => SpanIn heap.rows.val r ∧ SpanIn heap.ids.val v
  | .Instance _ _ s => SpanIn heap.args.val s
  | .Subject _ _ s => SpanIn heap.enclosings.val s
  | .Source _ r => ReqSpans heap r
  | .Violation s => SpanIn heap.ids.val s
  | _ => True

theorem spanOf_length_le {α : Type} {xs : List (alloc.vec.Vec α)} {s : eval.heap.Span} :
    (spanOf xs s).length ≤ Usize.max := by
  unfold spanOf
  cases h : xs[s.chunk.val]? with
  | none => simp
  | some c =>
    have := c.slice.property
    simp only [List.length_take, List.length_drop]
    have : c.val.length ≤ Usize.max := this
    omega

/-- The elements of a range, as a slice. -/
def spanSlice {α : Type} (xs : List (alloc.vec.Vec α)) (s : eval.heap.Span) : Slice α :=
  Slice.from (spanOf xs s) spanOf_length_le

@[simp] theorem spanSlice_val {α : Type} (xs : List (alloc.vec.Vec α)) (s : eval.heap.Span) :
    (spanSlice xs s).val = spanOf xs s := Slice.from_val _ _

theorem list_slice {α : Type} (l : List α) (h : l.length ≤ Usize.max) : (Slice.from l h).val = l :=
  Slice.from_val _ _

theorem numberSpans_iff (heap : eval.heap.Heap) (x : eval.heap.Number) :
    NumberSpans heap x ↔ ∃ y, NumberDraftOf heap x y := by
  cases x with
  | Small s => simp [NumberSpans, NumberDraftOf]; exact ⟨.Small s, rfl⟩
  | Large neg s n =>
    constructor
    · rintro ⟨hs, hn⟩
      refine ⟨.Large neg (Slice.from ((spanOf heap.words.val s).take n.val)
        (by have := @spanOf_length_le _ heap.words.val s; simp only [List.length_take]; omega))
        (Slice.from ((spanOf heap.words.val s).drop n.val)
        (by have := @spanOf_length_le _ heap.words.val s; simp only [List.length_drop]; omega)), ?_⟩
      simp [NumberDraftOf, hs, hn]
    · rintro ⟨y, hy⟩
      cases y with
      | Small _ => simp [NumberDraftOf] at hy
      | Large _ _ _ => exact ⟨hy.2.1, hy.2.2.1⟩

theorem measSpans_iff (heap : eval.heap.Heap) (x : eval.heap.Measure) :
    MeasSpans heap x ↔ ∃ y, MeasDraftOf heap x y := by
  cases x with
  | Ratio => simp [MeasSpans]; exact ⟨.Ratio, by simp [MeasDraftOf]⟩
  | Dimension s =>
    constructor
    · intro hs; exact ⟨.Dimension (spanSlice heap.dims.val s), hs, by simp⟩
    · rintro ⟨y, hy⟩
      cases y with
      | Ratio => simp [MeasDraftOf] at hy
      | Dimension _ => exact hy.1

theorem reqSpans_iff (heap : eval.heap.Heap) (x : eval.heap.Req) :
    ReqSpans heap x ↔ ∃ y, ReqDraftOf heap x y := by
  cases x
  case Shape u =>
    simp only [ReqSpans]
    constructor
    · intro hu
      obtain ⟨t, ht⟩ : ∃ t, heap.types.val[u.val]? = some t :=
        ⟨_, List.getElem?_eq_getElem hu⟩
      exact ⟨.Shape t, ht⟩
    · rintro ⟨y, hy⟩
      cases y <;> simp [ReqDraftOf] at hy
      exact (List.getElem?_eq_some_iff.mp hy).1
  case ScalePositive m u x =>
    simp only [ReqSpans, numberSpans_iff]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨.ScalePositive m u y, ⟨rfl, rfl, hy⟩⟩
    · rintro ⟨y, hy⟩
      cases y <;> simp [ReqDraftOf] at hy
      exact ⟨_, hy.2.2⟩
  case KeysDistinct s =>
    simp only [ReqSpans]
    constructor
    · intro hs
      exact ⟨.KeysDistinct (spanSlice heap.ids.val s), hs, by simp⟩
    · rintro ⟨y, hy⟩
      cases y <;> simp [ReqDraftOf] at hy
      exact hy.1
  case InsideDomain o s =>
    simp only [ReqSpans]
    constructor
    · intro hs
      exact ⟨.InsideDomain o (spanSlice heap.ids.val s), rfl, hs, by simp⟩
    · rintro ⟨y, hy⟩
      cases y <;> simp [ReqDraftOf] at hy
      exact hy.2.1
  case PrecisionEnough o s =>
    simp only [ReqSpans]
    constructor
    · intro hs
      exact ⟨.PrecisionEnough o (spanSlice heap.ids.val s), rfl, hs, by simp⟩
    · rintro ⟨y, hy⟩
      cases y <;> simp [ReqDraftOf] at hy
      exact hy.2.1
  case Match s =>
    simp only [ReqSpans]
    constructor
    · intro hs
      exact ⟨.Match (spanSlice heap.ids.val s), hs, by simp⟩
    · rintro ⟨y, hy⟩
      cases y <;> simp [ReqDraftOf] at hy
      exact hy.1
  case Stated g s =>
    simp only [ReqSpans]
    constructor
    · intro hs
      exact ⟨.Stated g (spanSlice heap.ids.val s), rfl, hs, by simp⟩
    · rintro ⟨y, hy⟩
      cases y <;> simp [ReqDraftOf] at hy
      exact hy.2.1
  all_goals simp only [ReqSpans]
  all_goals
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    first
      | exact ⟨.Present, trivial⟩
      | exact ⟨.DivisorNotZero, trivial⟩
      | exact ⟨.StepPositive _, rfl⟩
      | exact ⟨.WithinExactLimit _, rfl⟩
      | exact ⟨.ExactScalePositive _ _ _, rfl, rfl, rfl⟩
      | exact ⟨.ListNotEmpty, trivial⟩
      | exact ⟨.CountWhole _, rfl⟩
      | exact ⟨.KeyContainsValue _, rfl⟩

/-- A cell is read by `view` exactly when its ranges lie in chunks. -/
theorem cellSpans_iff (heap : eval.heap.Heap) (c : eval.heap.Cell) :
    CellSpans heap c ↔ ∃ d, eval.heap.view heap c = ok d := by
  simp only [view_eq_ok_iff]
  cases c
  case Num x =>
    simp only [CellSpans, numberSpans_iff]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨.Num y, hy⟩
    · rintro ⟨d, hd⟩; cases d <;> simp [CellDraft] at hd; exact ⟨_, hd⟩
  case Amount x m =>
    simp only [CellSpans, numberSpans_iff, measSpans_iff]
    constructor
    · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩; exact ⟨.Amount y z, hy, hz⟩
    · rintro ⟨d, hd⟩; cases d <;> simp [CellDraft] at hd; exact ⟨⟨_, hd.1⟩, ⟨_, hd.2⟩⟩
  case Source j r =>
    simp only [CellSpans, reqSpans_iff]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨.Source j y, rfl, hy⟩
    · rintro ⟨d, hd⟩; cases d <;> simp [CellDraft] at hd; exact ⟨_, hd.2⟩
  case Keyed r v =>
    simp only [CellSpans]
    constructor
    · rintro ⟨hr, hv⟩
      exact ⟨.Keyed (spanSlice heap.rows.val r) (spanSlice heap.ids.val v), hr, by simp, hv,
        by simp⟩
    · rintro ⟨d, hd⟩; cases d <;> simp [CellDraft] at hd; exact ⟨hd.1, hd.2.2.1⟩
  case Radical x s =>
    simp only [CellSpans]
    constructor
    · intro hs
      exact ⟨.Radical x (spanSlice heap.dims.val s), rfl, hs, by simp⟩
    · rintro ⟨d, hd⟩
      cases d <;> simp [CellDraft] at hd
      exact hd.2.1
  case Pair x s =>
    simp only [CellSpans]
    constructor
    · intro hs
      exact ⟨.Pair x (spanSlice heap.dims.val s), rfl, hs, by simp⟩
    · rintro ⟨d, hd⟩
      cases d <;> simp [CellDraft] at hd
      exact hd.2.1
  case Text s =>
    simp only [CellSpans]
    constructor
    · intro hs
      exact ⟨.Text (spanSlice heap.words.val s), hs, by simp⟩
    · rintro ⟨d, hd⟩
      cases d <;> simp [CellDraft] at hd
      exact hd.1
  case List s =>
    simp only [CellSpans]
    constructor
    · intro hs
      exact ⟨.List (spanSlice heap.ids.val s), hs, by simp⟩
    · rintro ⟨d, hd⟩
      cases d <;> simp [CellDraft] at hd
      exact hd.1
  case Violation s =>
    simp only [CellSpans]
    constructor
    · intro hs
      exact ⟨.Violation (spanSlice heap.ids.val s), hs, by simp⟩
    · rintro ⟨d, hd⟩
      cases d <;> simp [CellDraft] at hd
      exact hd.1
  case Instance d p s =>
    simp only [CellSpans]
    constructor
    · intro hs
      exact ⟨.Instance d p (spanSlice heap.args.val s), rfl, rfl, hs, by simp⟩
    · rintro ⟨d, hd⟩
      cases d <;> simp [CellDraft] at hd
      exact hd.2.2.1
  case Subject p m s =>
    simp only [CellSpans]
    constructor
    · intro hs
      exact ⟨.Subject p m (spanSlice heap.enclosings.val s), rfl, rfl, hs, by simp⟩
    · rintro ⟨d, hd⟩
      cases d <;> simp [CellDraft] at hd
      exact hd.2.2.1
  all_goals simp only [CellSpans]
  all_goals
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    first
      | exact ⟨.PathEnd, trivial⟩
      | exact ⟨.PathPush _ _, rfl, rfl⟩
      | exact ⟨.Bool _, rfl⟩
      | exact ⟨.Range _ _, rfl, rfl⟩
      | exact ⟨.Inst _, rfl⟩
      | exact ⟨.Ready _, rfl⟩
      | exact ⟨.Pending _ _, rfl, rfl⟩
      | exact ⟨.FrameRoot _ _, rfl, rfl⟩
      | exact ⟨.Frame _ _ _ _, rfl, rfl, rfl, rfl⟩

/-! ## Drafts in an extension of the heap -/

section ExtendDraft

variable {h h' : eval.heap.Heap} (hh : HeapExtends h h')
include hh

theorem numberDraftOf_extend {x : eval.heap.Number} {y : eval.heap.NumberDraft}
    (hx : NumberDraftOf h x y) : NumberDraftOf h' x y := by
  cases x <;> cases y <;> simp only [NumberDraftOf] at hx ⊢
  · exact hx
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hx
    exact ⟨h1, spanIn_extend hh.words h2, h3, by rw [spanOf_extend hh.words h2]; exact h4,
      by rw [spanOf_extend hh.words h2]; exact h5⟩

theorem measDraftOf_extend {x : eval.heap.Measure} {y : eval.heap.MeasDraft}
    (hx : MeasDraftOf h x y) : MeasDraftOf h' x y := by
  cases x <;> cases y <;> simp only [MeasDraftOf] at hx ⊢
  exact ⟨spanIn_extend hh.dims hx.1, by rw [spanOf_extend hh.dims hx.1]; exact hx.2⟩

theorem reqDraftOf_extend {x : eval.heap.Req} {y : eval.heap.ReqDraft}
    (hx : ReqDraftOf h x y) : ReqDraftOf h' x y := by
  cases x <;> cases y <;> simp only [ReqDraftOf] at hx ⊢
  all_goals first
    | exact hx
    | exact hh.type hx
    | exact ⟨hx.1, spanIn_extend hh.ids hx.2.1, by rw [spanOf_extend hh.ids hx.2.1]; exact hx.2.2⟩
    | exact ⟨spanIn_extend hh.ids hx.1, by rw [spanOf_extend hh.ids hx.1]; exact hx.2⟩
    | exact ⟨hx.1, hx.2.1, numberDraftOf_extend hh hx.2.2⟩

/-- A cell reads as the same draft in an extension of the heap. -/
theorem cellDraft_extend {c : eval.heap.Cell} {d : eval.heap.Draft} (hc : CellDraft h c d) :
    CellDraft h' c d := by
  cases c <;> cases d <;> simp only [CellDraft] at hc ⊢
  all_goals first
    | exact hc
    | exact numberDraftOf_extend hh hc
    | exact ⟨numberDraftOf_extend hh hc.1, measDraftOf_extend hh hc.2⟩
    | exact ⟨hc.1, reqDraftOf_extend hh hc.2⟩
    | exact ⟨hc.1, spanIn_extend hh.dims hc.2.1,
        by rw [spanOf_extend hh.dims hc.2.1]; exact hc.2.2⟩
    | exact ⟨spanIn_extend hh.words hc.1, by rw [spanOf_extend hh.words hc.1]; exact hc.2⟩
    | exact ⟨spanIn_extend hh.ids hc.1, by rw [spanOf_extend hh.ids hc.1]; exact hc.2⟩
    | exact ⟨spanIn_extend hh.rows hc.1, by rw [spanOf_extend hh.rows hc.1]; exact hc.2.1,
        spanIn_extend hh.ids hc.2.2.1, by rw [spanOf_extend hh.ids hc.2.2.1]; exact hc.2.2.2⟩
    | exact ⟨hc.1, hc.2.1, spanIn_extend hh.args hc.2.2.1,
        by rw [spanOf_extend hh.args hc.2.2.1]; exact hc.2.2.2⟩
    | exact ⟨hc.1, hc.2.1, spanIn_extend hh.enclosings hc.2.2.1,
        by rw [spanOf_extend hh.enclosings hc.2.2.1]; exact hc.2.2.2⟩

/-- `view` of a cell is kept in an extension of the heap. -/
theorem view_extend {c : eval.heap.Cell} {d : eval.heap.Draft}
    (hc : eval.heap.view h c = ok d) : eval.heap.view h' c = ok d :=
  (view_eq_ok_iff _ _ _).mpr (cellDraft_extend hh ((view_eq_ok_iff _ _ _).mp hc))

/-- The hash of a cell that is a draft of the heap is kept in an extension. -/
theorem hash_cell_extend {c : eval.heap.Cell} {x : Usize}
    (hc : eval.heap.hash_cell h c = ok x) : eval.heap.hash_cell h' c = ok x := by
  obtain ⟨d, hd⟩ := hash_cell_ok_iff.mp ⟨x, hc⟩
  rw [hash_cell_eq (view_extend hh hd), ← hash_cell_eq hd, hc]

end ExtendDraft

end Lemma.Link.HeapSpec
