module
public import Proofs.Heap.ExactRead
public import Proofs.Primitives.NumericOrder
public import Proofs.Primitives.SymbolicResult
public import Specification.Link.Steps
public import Proofs.Math.LinkExact
public import Proofs.Steps.KeyedBasics
public import Proofs.Steps.KeyedOverlap
public import Proofs.Steps.HeapReads

/-! The orders of the scalars of values (`engine/src/core/eval/orders.rs`): `sc_of`, `sc_cmp`,
`compare_texts`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link

namespace Lemma.Proofs

open Lemma.Ir

/-! ### The cells of the heap -/

theorem kd_index_cell (cells : alloc.vec.Vec eval.heap.Cell) (i : Usize) {c : eval.heap.Cell}
    (h : cells.val[i.val]? = some c) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell) cells i = ok c := by
  have hi : i.val < cells.val.length := by
    rcases Nat.lt_or_ge i.val cells.val.length with h1 | h1
    · exact h1
    · rw [List.getElem?_eq_none h1] at h; cases h
  rw [alloc.vec.Vec.index_slice_index]
  have := alloc.vec.Vec.index_usize_spec cells i hi
  obtain ⟨x, hx, hxe⟩ := spec_imp_exists this
  rw [hx]
  have : cells.val[i.val] = c := by
    rw [List.getElem?_eq_getElem hi] at h; exact Option.some.inj h
  rw [← this, hxe]

/-! ### Orders of texts -/

theorem kd_lex_take {A B : List Nat} {i : Nat} (h : A.take i = B.take i) :
    compare A B = compare (A.drop i) (B.drop i) := by
  induction i generalizing A B with
  | zero => simp
  | succ i ih =>
    cases A with
    | nil =>
      cases B with
      | nil => simp
      | cons b bs => simp at h
    | cons a xs =>
      cases B with
      | nil => simp at h
      | cons b bs =>
        simp only [List.take_succ_cons, List.cons.injEq] at h
        obtain ⟨rfl, h2⟩ := h
        rw [List.compare_cons_cons]
        simp [ih h2]


/-- The state of the loop of `compare_texts`: texts in order or not decided. -/
def TextInv (A B : List Nat) : math.orders.Order → Nat → Prop
  | .Less, _ => compare A B = .lt
  | .Greater, _ => compare A B = .gt
  | .Equal, i => i ≤ A.length ∧ i ≤ B.length ∧ A.take i = B.take i

/-- The order of the Lean that an order of the Rust is. -/
def kdToOrd : math.orders.Order → Ordering
  | .Less => .lt
  | .Equal => .eq
  | .Greater => .gt

theorem kd_orderingRep_iff {o : math.orders.Order} {p : Ordering} :
    OrderingRep o p ↔ kdToOrd o = p := by
  cases o <;> cases p <;> simp [OrderingRep, kdToOrd]

theorem kd_text_step {A B : List Nat} {j : Nat} (hA : j < A.length) (hB : j < B.length)
    (h : A.take j = B.take j) :
    compare A B = (compare A[j] B[j]).then (compare (A.drop (j + 1)) (B.drop (j + 1))) := by
  rw [kd_lex_take h, List.drop_eq_getElem_cons hA, List.drop_eq_getElem_cons hB,
    List.compare_cons_cons]

theorem kd_text_eq {A B : List Nat} {j : Nat} (hA : j < A.length) (hB : j < B.length)
    (h : A.take j = B.take j) (he : compare A[j] B[j] = .eq) :
    A.take (j + 1) = B.take (j + 1) := by
  have := Nat.compare_eq_eq.mp he
  rw [List.take_add_one, List.take_add_one, h, List.getElem?_eq_getElem hA,
    List.getElem?_eq_getElem hB, this]

theorem kd_compare_words_spec (a b : U32) :
    math.orders.compare_words a b ⦃ r => OrderingRep r (compare a.val b.val) ⦄ := by
  unfold math.orders.compare_words
  split_ifs with h1 h2
  · simp only [spec_ok]
    have : a.val < b.val := by scalar_tac
    simp [Nat.compare_eq_lt.mpr this, OrderingRep]
  · simp only [spec_ok]
    have : a.val = b.val := by scalar_tac
    simp [this, OrderingRep]
  · simp only [spec_ok]
    have : b.val < a.val := by scalar_tac
    simp [Nat.compare_eq_gt.mpr this, OrderingRep]

theorem kd_compare_texts_loop_spec (a b : Slice U32) (order : math.orders.Order) (i : Usize)
    (h : order = .Equal ∧ i.val = 0) :
    eval.orders.compare_texts_loop order a b i ⦃ r =>
      (r = .Less ∧ compare (a.val.map (·.val)) (b.val.map (·.val)) = .lt) ∨
      (r = .Greater ∧ compare (a.val.map (·.val)) (b.val.map (·.val)) = .gt) ∨
      (r = .Equal ∧ ∃ k, k ≤ a.val.length ∧ k ≤ b.val.length ∧
        (a.val.map (·.val)).take k = (b.val.map (·.val)).take k ∧ (k = a.val.length ∨ k = b.val.length)) ⦄ := by
  unfold eval.orders.compare_texts_loop
  apply loop.spec_decr_nat
    (measure := fun (q : math.orders.Order × Usize) => a.val.length - q.2.val)
    (inv := fun q => TextInv (a.val.map (·.val)) (b.val.map (·.val)) q.1 q.2.val)
  · rintro ⟨o, j⟩ hinv
    simp only at hinv ⊢
    unfold eval.orders.compare_texts_loop.body
    cases o with
    | Less =>
      simp only [spec_ok]
      simp [TextInv] at hinv
      simp [hinv]
    | Greater =>
      simp only [spec_ok]
      simp [TextInv] at hinv
      simp [hinv]
    | Equal =>
      obtain ⟨h1, h2, h3⟩ := hinv
      simp only [List.length_map] at h1 h2
      dsimp only
      split_ifs with hl1 hl2
      · have hla : j.val < (a.val.map (·.val)).length := by simpa [List.length_map] using hl1
        have hlb : j.val < (b.val.map (·.val)).length := by simpa [List.length_map] using hl2
        have hla2 : j.val < a.val.length := by simpa using hl1
        have hlb2 : j.val < b.val.length := by simpa using hl2
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        step with kd_compare_words_spec x y as ⟨o1, ho1⟩
        step as ⟨j', hj'⟩
        refine ⟨?_, by scalar_tac⟩
        have hxv : x.val = (a.val.map (·.val))[j.val] := by
          subst hx; simp
        have hyv : y.val = (b.val.map (·.val))[j.val] := by
          subst hy; simp
        have hstep := kd_text_step hla hlb h3
        rw [← hxv, ← hyv] at hstep
        rw [kd_orderingRep_iff] at ho1
        cases o1
        · simp only [kdToOrd] at ho1
          simp only [TextInv]
          rw [hstep, ← ho1]
          simp
        · simp only [kdToOrd] at ho1
          simp only [TextInv, List.length_map]
          refine ⟨by omega, by omega, ?_⟩
          rw [hj']
          exact kd_text_eq hla hlb h3 (by rw [← hxv, ← hyv]; exact ho1.symm)
        · simp only [kdToOrd] at ho1
          simp only [TextInv]
          rw [hstep, ← ho1]
          simp
      · have hl2' : ¬ j.val < b.val.length := by simpa using hl2
        simp only [spec_ok]
        refine Or.inr (Or.inr ⟨trivial, j.val, h1, h2, h3, Or.inr ?_⟩)
        omega
      · have hl1' : ¬ j.val < a.val.length := by simpa using hl1
        simp only [spec_ok]
        refine Or.inr (Or.inr ⟨trivial, j.val, h1, h2, h3, Or.inl ?_⟩)
        omega
  · obtain ⟨h1, h2⟩ := h
    subst h1
    simp [TextInv, h2]

theorem kd_compare_texts_spec (a b : Slice U32) :
    eval.orders.compare_texts a b ⦃ r =>
      OrderingRep r (compare (a.val.map (·.val)) (b.val.map (·.val))) ⦄ := by
  unfold eval.orders.compare_texts
  step with kd_compare_texts_loop_spec a b .Equal 0#usize ⟨rfl, rfl⟩ as ⟨o, ho⟩
  rcases ho with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, k, hk1, hk2, hk3, hk4⟩
  · simp only [spec_ok]
    rw [kd_orderingRep_iff]; exact h.symm
  · simp only [spec_ok]
    rw [kd_orderingRep_iff]; exact h.symm
  · dsimp only
    rw [kd_lex_take hk3]
    split_ifs with h1 h2
    · have hl : a.val.length < b.val.length := by simpa using h1
      simp only [spec_ok]
      rw [kd_orderingRep_iff]
      have hk : k = a.val.length := by omega
      subst hk
      have hA : List.drop a.val.length (a.val.map (·.val)) = [] :=
        List.drop_eq_nil_of_le (by simp)
      have hB : List.drop a.val.length (b.val.map (·.val)) =
          (b.val.map (·.val))[a.val.length]'(by simpa using hl) ::
            List.drop (a.val.length + 1) (b.val.map (·.val)) :=
        List.drop_eq_getElem_cons (by simpa using hl)
      rw [hA, hB, List.compare_nil_cons]
      rfl
    · have hl : b.val.length < a.val.length := by
        have h1' : ¬ a.val.length < b.val.length := by simpa using h1
        have h2' : b.val.length < a.val.length := by simpa using h2
        exact h2'
      simp only [spec_ok]
      rw [kd_orderingRep_iff]
      have hk : k = b.val.length := by omega
      subst hk
      have hB : List.drop b.val.length (b.val.map (·.val)) = [] :=
        List.drop_eq_nil_of_le (by simp)
      have hA : List.drop b.val.length (a.val.map (·.val)) =
          (a.val.map (·.val))[b.val.length]'(by simpa using hl) ::
            List.drop (b.val.length + 1) (a.val.map (·.val)) :=
        List.drop_eq_getElem_cons (by simpa using hl)
      rw [hA, hB, List.compare_cons_nil]
      rfl
    · have h1' : ¬ a.val.length < b.val.length := by simpa using h1
      have h2' : ¬ b.val.length < a.val.length := by simpa using h2
      simp only [spec_ok]
      rw [kd_orderingRep_iff]
      have hl : a.val.length = b.val.length := by omega
      have hk : k = a.val.length := by omega
      subst hk
      have hA : List.drop a.val.length (a.val.map (·.val)) = [] :=
        List.drop_eq_nil_of_le (by simp)
      have hB : List.drop a.val.length (b.val.map (·.val)) = [] :=
        List.drop_eq_nil_of_le (by simp [hl])
      rw [hA, hB, List.compare_nil_nil]
      rfl

/-- An optional order of the Rust and of the Lean. -/
def KdOptOrd (r : Option math.orders.Order) (l : Option Ordering) : Prop :=
  match r, l with
  | none, none => True
  | some o, some p => OrderingRep o p
  | _, _ => False

/-- An optional scalar of the Rust and of the Lean. -/
def KdOptSc (r : Option primitives.Sc) (l : Option Sc) : Prop :=
  match r, l with
  | none, none => True
  | some s, some t => ScRep s t
  | _, _ => False

theorem kd_rational_compare {x y : math.rationals.Rational} (hx : Rational.Valid x)
    (hy : Rational.Valid y) :
    math.rationals.compare x y ⦃ r =>
      OrderingRep r (compare (Rational.toQ x) (Rational.toQ y)) ⦄ := by
  obtain ⟨o, ho, h⟩ := rationals_compare_ok hx hy
  rw [ho]
  simp only [spec_ok]
  rw [kd_orderingRep_iff]
  cases o <;> simp only [OrderOf] at h
  · exact (Std.compare_eq_lt.mpr h).symm
  · exact (Std.compare_eq_iff_eq.mpr h).symm
  · exact (Std.compare_eq_gt.mpr h).symm

theorem kd_sc_cmp_bool (x y : Bool) :
    eval.orders.sc_cmp (.Bool x) (.Bool y) ⦃ r => KdOptOrd r (some (compare x y)) ⦄ := by
  unfold eval.orders.sc_cmp
  cases x <;> cases y <;> simp [KdOptOrd, OrderingRep,
    show compare false true = .lt by decide, show compare true false = .gt by decide]

theorem kd_sc_cmp_num {x y : math.rationals.Rational} (hx : Rational.Valid x)
    (hy : Rational.Valid y) :
    eval.orders.sc_cmp (.Num x) (.Num y) ⦃ r =>
      KdOptOrd r (some (compare (Rational.toQ x) (Rational.toQ y))) ⦄ := by
  unfold eval.orders.sc_cmp
  step with kd_rational_compare hx hy as ⟨o, ho⟩
  simpa [KdOptOrd] using ho

theorem kd_sc_cmp_ratio {x y : math.rationals.Rational} (hx : Rational.Valid x)
    (hy : Rational.Valid y) :
    eval.orders.sc_cmp (.Ratio x) (.Ratio y) ⦃ r =>
      KdOptOrd r (some (compare (Rational.toQ x) (Rational.toQ y))) ⦄ := by
  unfold eval.orders.sc_cmp
  step with kd_rational_compare hx hy as ⟨o, ho⟩
  simpa [KdOptOrd] using ho

theorem kd_sc_cmp_text (x y : alloc.vec.Vec U32) :
    eval.orders.sc_cmp (.Text x) (.Text y) ⦃ r =>
      KdOptOrd r (some (compare (x.val.map (·.val)) (y.val.map (·.val)))) ⦄ := by
  unfold eval.orders.sc_cmp
  step with kd_compare_texts_spec (alloc.vec.Vec.deref x) (alloc.vec.Vec.deref y) as ⟨o, ho⟩
  simpa [KdOptOrd] using ho

private theorem kd_numeric_order {x y : primitives.Sc} {a b : Sc}
    (vx : x.Valid) (nx : x.IsNum) (ex : x.toIr = a)
    (vy : y.Valid) (ny : y.IsNum) (ey : y.toIr = b) :
    primitives.numeric_order x y ⦃ r => KdOptOrd r (Sc.cmp a b) ⦄ := by
  obtain ⟨i,j,o,ei,ej,call,h⟩ := RadicalOrder.numeric_order vx nx vy ny
  rw [call, ← ex, ← ey, ← scalarKey_cmp, ei, ej]
  simp only [spec_ok,ScalarKey.cmp,KdOptOrd,kd_orderingRep_iff]
  cases o <;> simp only [OrderOf] at h
  · exact (Std.compare_eq_lt.mpr h).symm
  · exact (Std.compare_eq_iff_eq.mpr h).symm
  · exact (Std.compare_eq_gt.mpr h).symm

private theorem kd_not_numeric {x y : primitives.Sc}
    (vx : x.Valid) (nx : x.IsNum) (hy : primitives.as_pair y = ok none) :
    primitives.numeric_order x y = ok none := by
  obtain ⟨_,_,_,_,call,_⟩ := RadicalOrder.as_pair_value vx nx
  simp only [primitives.numeric_order,call,hy,bind_ok]

private theorem kd_not_numeric_left {x y : primitives.Sc}
    (hx : primitives.as_pair x = ok none) (vy : y.Valid) (ny : y.IsNum) :
    primitives.numeric_order x y = ok none := by
  obtain ⟨_,_,_,_,call,_⟩ := RadicalOrder.as_pair_value vy ny
  simp only [primitives.numeric_order,call,hx,bind_ok]

theorem kd_sc_cmp_spec {a b : primitives.Sc} {a' b' : Sc} (ha : ScRep a a') (hb : ScRep b b') :
    eval.orders.sc_cmp a b ⦃ r => KdOptOrd r (Sc.cmp a' b') ⦄ := by
  cases a <;> cases a' <;> simp only [ScRep] at ha <;> cases b <;> cases b' <;> simp only [ScRep] at hb <;>
    unfold eval.orders.sc_cmp <;> dsimp only
  case Bool.bool.Bool.bool =>
    rename_i x x' y y'
    subst ha hb
    exact kd_sc_cmp_bool _ _
  case Num.num.Num.num =>
    rename_i x x' y y'
    obtain ⟨hx, rfl⟩ := ha
    obtain ⟨hy, rfl⟩ := hb
    exact kd_sc_cmp_num hx hy
  case Ratio.ratio.Ratio.ratio =>
    rename_i x x' y y'
    obtain ⟨hx, rfl⟩ := ha
    obtain ⟨hy, rfl⟩ := hb
    exact kd_sc_cmp_ratio hx hy
  case Text.text.Text.text =>
    rename_i x x' y y'
    subst ha hb
    exact kd_sc_cmp_text _ _

  all_goals first
    | (apply kd_numeric_order <;> first | trivial | exact ha.1 | exact hb.1 | exact ha.2 | exact hb.2 | exact congrArg Sc.num ha.2 | exact congrArg Sc.num hb.2)
    | (rw [kd_not_numeric]; simp [Sc.cmp,KdOptOrd]; exact ha.1; trivial; rfl)
    | (rw [kd_not_numeric_left]; simp [Sc.cmp,KdOptOrd]; rfl; exact hb.1; trivial)
    | simp [Sc.cmp,KdOptOrd]

theorem kd_sc_of_spec (heap : eval.heap.Heap) (i : Usize) (v : Value)
    (nodes : List ir.program.Node) (hv : ValueRep nodes heap i.val v) :
    eval.orders.sc_of heap i ⦃ r => KdOptSc r (scOf v) ⦄ := by
  unfold eval.orders.sc_of
  cases hv with
  | bool h =>
    rw [kd_index_cell _ _ h]
    simp [scOf, view, KdOptSc, ScRep]
  | num h hr hv hq =>
    rw [kd_index_cell _ _ h]
    subst hq
    step with rational_spec heap hr as ⟨q, hq⟩
    subst hq
    simp [scOf, view, KdOptSc, ScRep, hv]
  | @amt _ x r m q n h hr hv hq hm =>
    rw [kd_index_cell _ _ h]
    subst hq
    cases m <;> cases n <;> simp only [CellMeasRep] at hm
    · step with rational_spec heap hr as ⟨q, hq⟩
      subst hq
      simp [scOf, view, KdOptSc, ScRep, hv]
    · step with rational_spec heap hr as ⟨q, hq⟩
      subst hq
      simp [scOf, view, KdOptSc, ScRep, hv]
  | @radical _ id span d a D h hm hd c k r =>
    obtain ⟨x,read,vx⟩ := ExactHeap.read_stored (nodes := nodes) (h := heap)
      (id := id) (a := a) ⟨c,k,r,hd⟩
    rw [kd_index_cell _ _ h]
    simp only [bind_ok,read,spec_ok,scOf,view,Option.map_some,KdOptSc,ScRep]
    exact ⟨vx.valid,vx.decode⟩
  | @pair _ id span d e a D h hm hd he c k r b t u =>
    obtain ⟨x,read,vx⟩ := ExactHeap.read_pair_stored (nodes := nodes) (h := heap)
      (id := id) (a := a) ⟨c,k,r,hd⟩ b t u he
    rw [kd_index_cell _ _ h]
    simp only [bind_ok,read,spec_ok,scOf,view,Option.map_some,KdOptSc,ScRep]
    exact ⟨vx.valid,vx.decode⟩
  | text h hs hp =>
    rw [kd_index_cell _ _ h]
    step with words_of_spec heap _ hs as ⟨w, hw⟩
    step with kd_copy_words_spec w as ⟨c, hc⟩
    simp [scOf, view, KdOptSc, ScRep, hc, hw, hp]
  | range h _ _ =>
    rw [kd_index_cell _ _ h]
    simp [scOf, view, KdOptSc]
  | list h _ _ =>
    rw [kd_index_cell _ _ h]
    simp [scOf, view, KdOptSc]
  | inst h _ =>
    rw [kd_index_cell _ _ h]
    simp [scOf, view, KdOptSc]
  | keyed h _ _ _ =>
    rw [kd_index_cell _ _ h]
    simp [scOf, view, KdOptSc]

/-! ### Comparisons -/

theorem kd_is_lt {o : Option math.orders.Order} {o' : Option Ordering} (h : KdOptOrd o o') :
    eval.orders.is_lt o ⦃ b => (b = true ↔ o' = some .lt) ⦄ := by
  cases o <;> cases o' <;> simp only [KdOptOrd] at h
  · simp [eval.orders.is_lt]
  · rename_i o p
    cases o <;> cases p <;> simp only [OrderingRep] at h <;>
      simp [eval.orders.is_lt]
  
theorem kd_is_le {o : Option math.orders.Order} {o' : Option Ordering} (h : KdOptOrd o o') :
    eval.orders.is_le o ⦃ b => (b = true ↔ (o' = some .lt ∨ o' = some .eq)) ⦄ := by
  cases o <;> cases o' <;> simp only [KdOptOrd] at h
  · simp [eval.orders.is_le]
  · rename_i o p
    cases o <;> cases p <;> simp only [OrderingRep] at h <;>
      simp [eval.orders.is_le]

theorem kd_is_eq {o : Option math.orders.Order} {o' : Option Ordering} (h : KdOptOrd o o') :
    eval.orders.is_eq o ⦃ b => (b = true ↔ o' = some .eq) ⦄ := by
  cases o <;> cases o' <;> simp only [KdOptOrd] at h
  · simp [eval.orders.is_eq]
  · rename_i o p
    cases o <;> cases p <;> simp only [OrderingRep] at h <;>
      simp [eval.orders.is_eq]

/-! ### Ranges -/

theorem kd_range_ends_range (heap : eval.heap.Heap) (i : Usize) (v : Value)
    (nodes : List ir.program.Node) (hv : ValueRep nodes heap i.val v) :
    eval.orders.range_ends heap i ⦃ r =>
      match v with
      | .range x y => ∃ lo hi, r = some (lo, hi) ∧ ValueRep nodes heap lo.val x ∧
          ValueRep nodes heap hi.val y
      | _ => r = none ⦄ := by
  unfold eval.orders.range_ends
  cases hv with
  | range h hx hy =>
    rename_i a b _ _
    rw [kd_index_cell _ _ h]
    simp
    exact ⟨hx, hy⟩
  | bool h => rw [kd_index_cell _ _ h]; simp
  | num h _ _ _ => rw [kd_index_cell _ _ h]; simp
  | amt h _ _ _ _ => rw [kd_index_cell _ _ h]; simp
  | radical h _ _ _ _ _ | pair h _ _ _ _ _ _ _ _ _ => rw [kd_index_cell _ _ h]; simp
  | text h _ _ => rw [kd_index_cell _ _ h]; simp
  | list h _ _ => rw [kd_index_cell _ _ h]; simp
  | inst h _ => rw [kd_index_cell _ _ h]; simp
  | keyed h _ _ _ => rw [kd_index_cell _ _ h]; simp

theorem kd_part_matches_spec (heap : eval.heap.Heap) (p : Usize) (v : Value) (s : primitives.Sc)
    (t : Sc) (nodes : List ir.program.Node) (hv : ValueRep nodes heap p.val v)
    (hs : ScRep s t) :
    eval.orders.part_matches heap p s ⦃ b => (b = true ↔ Ir.partMatches v t) ⦄ := by
  unfold eval.orders.part_matches
  step with kd_range_ends_range heap p v nodes hv as ⟨re, hre⟩
  by_cases hr : ∃ x y, v = .range x y
  · obtain ⟨x, y, rfl⟩ := hr
    obtain ⟨lo, hi, rfl, hx, hy⟩ := hre
    step with kd_sc_of_spec heap lo x nodes hx as ⟨o1, h1⟩
    step with kd_sc_of_spec heap hi y nodes hy as ⟨o2, h2⟩
    cases o1 with
    | none =>
      cases hx' : scOf x <;> simp only [hx', KdOptSc] at h1
      simp [Ir.partMatches, hx']
    | some l =>
      cases hx' : scOf x with
      | none => simp [hx', KdOptSc] at h1
      | some l' =>
        simp only [hx', KdOptSc] at h1
        cases o2 with
        | none =>
          cases hy' : scOf y <;> simp only [hy', KdOptSc] at h2
          simp [Ir.partMatches, hx', hy']
        | some h =>
          cases hy' : scOf y with
          | none => simp [hy', KdOptSc] at h2
          | some h' =>
            simp only [hy', KdOptSc] at h2
            step with kd_sc_cmp_spec h1 hs as ⟨c1, hc1⟩
            step with kd_is_le hc1 as ⟨b1, hb1⟩
            split_ifs with hb
            · step with kd_sc_cmp_spec hs h2 as ⟨c2, hc2⟩
              step with kd_is_lt hc2 as ⟨b2, hb2⟩
              simp only [Ir.partMatches, hx', hy', Option.some.injEq]
              constructor
              · intro hb2'
                exact ⟨l', h', rfl, rfl, hb1.mp hb, hb2.mp hb2'⟩
              · rintro ⟨l'', h'', rfl, rfl, h3, h4⟩
                exact hb2.mpr h4
            · simp only [spec_ok]
              simp only [Ir.partMatches, hx', hy', Option.some.injEq]
              constructor
              · intro h0; cases h0
              · rintro ⟨l'', h'', rfl, rfl, h3, h4⟩
                exact absurd (hb1.mpr h3) hb
  · have hnr : ∀ x y, v ≠ .range x y := fun x y h => hr ⟨x, y, h⟩
    have hre0 : re = none := by
      cases v with
      | range x y => exact absurd rfl (hnr x y)
      | _ => exact hre
    subst hre0
    step with kd_sc_of_spec heap p v nodes hv as ⟨o, ho⟩
    rw [kd_partMatches_plain hnr t]
    cases o with
    | none =>
      cases hx : scOf v <;> simp only [hx, KdOptSc] at ho
      simp
    | some x =>
      cases hx : scOf v with
      | none => simp [hx, KdOptSc] at ho
      | some x' =>
        simp only [hx, KdOptSc] at ho
        step with kd_sc_cmp_spec ho hs as ⟨c, hc⟩
        step with kd_is_eq hc as ⟨b, hb⟩
        simp [hb]

/-! ### Conflicts of ranges -/

theorem kd_is_none {o : Option math.orders.Order} {e : Option Ordering} (h : KdOptOrd o e) :
    (o.isNone = true ↔ e = none) := by
  cases o <;> cases e <;> simp_all [KdOptOrd]

theorem kd_is_none' {o : Option math.orders.Order} {e : Option Ordering} (h : KdOptOrd o e) :
    (core.option.Option.is_none o = true ↔ e = none) := by
  cases o <;> cases e <;> simp_all [KdOptOrd, core.option.Option.is_none]

theorem kd_ranges_overlap_spec {l1 h1 l2 h2 : primitives.Sc} {l1' h1' l2' h2' : Sc}
    (a1 : ScRep l1 l1') (b1 : ScRep h1 h1') (a2 : ScRep l2 l2') (b2 : ScRep h2 h2') :
    eval.orders.ranges_overlap l1 h1 l2 h2 ⦃ r => r = true ↔ OverlapSc l1' h1' l2' h2' ⦄ := by
  rw [kd_overlap_sc]
  unfold eval.orders.ranges_overlap
  refine spec_bind (kd_sc_cmp_spec a1 b1) ?_
  intro o1 e1
  by_cases n1 : core.option.Option.is_none o1 = true
  · simp only [n1]
    have := (kd_is_none' e1).mp n1
    simp [OverlapRhs, this]
  · simp only [n1]
    refine spec_bind (kd_sc_cmp_spec a1 a2) ?_
    intro o2 e2
    by_cases n2 : core.option.Option.is_none o2 = true
    · simp only [n2]
      have := (kd_is_none' e2).mp n2
      simp [OverlapRhs, this]
    · simp only [n2]
      refine spec_bind (kd_sc_cmp_spec a1 b2) ?_
      intro o3 e3
      by_cases n3 : core.option.Option.is_none o3 = true
      · simp only [n3]
        have := (kd_is_none' e3).mp n3
        simp [OverlapRhs, this]
      · simp only [n3]
        have s1 : (Sc.cmp l1' h1').isSome := by
          cases hh : Sc.cmp l1' h1' with
          | none => exact absurd ((kd_is_none' e1).mpr hh) n1
          | some _ => rfl
        have s2 : (Sc.cmp l1' l2').isSome := by
          cases hh : Sc.cmp l1' l2' with
          | none => exact absurd ((kd_is_none' e2).mpr hh) n2
          | some _ => rfl
        have s3 : (Sc.cmp l1' h2').isSome := by
          cases hh : Sc.cmp l1' h2' with
          | none => exact absurd ((kd_is_none' e3).mpr hh) n3
          | some _ => rfl
        refine spec_bind (kd_is_le e2) ?_
        intro b3 hb3
        classical
        have hs : ScRep (if b3 = true then l2 else l1) (if ScLE l1' l2' then l2' else l1') := by
          by_cases h : b3 = true
          · have : ScLE l1' l2' := hb3.mp h
            simp [h, this, a2]
          · have : ¬ ScLE l1' l2' := fun hh => h (hb3.mpr hh)
            simp [h, this, a1]
        have hif1 : (if b3 = true then ok l2 else ok l1 : Result primitives.Sc) =
            ok (if b3 = true then l2 else l1) := by split_ifs <;> rfl
        simp only [hif1]
        refine spec_bind (Pₘ := fun x => x = (if b3 = true then l2 else l1)) ((spec_ok _).mpr rfl) ?_
        intro start hstart
        subst hstart
        refine spec_bind (kd_sc_cmp_spec b1 b2) ?_
        intro o4 e4
        refine spec_bind (kd_is_le e4) ?_
        intro b4 hb4
        have he : ScRep (if b4 = true then h1 else h2) (if ScLE h1' h2' then h1' else h2') := by
          by_cases h : b4 = true
          · have : ScLE h1' h2' := hb4.mp h
            simp [h, this, b1]
          · have : ¬ ScLE h1' h2' := fun hh => h (hb4.mpr hh)
            simp [h, this, b2]
        have hif2 : (if b4 = true then ok h1 else ok h2 : Result primitives.Sc) =
            ok (if b4 = true then h1 else h2) := by split_ifs <;> rfl
        simp only [hif2]
        refine spec_bind (Pₘ := fun x => x = (if b4 = true then h1 else h2)) ((spec_ok _).mpr rfl) ?_
        intro fin hfin
        subst hfin
        refine spec_bind (kd_sc_cmp_spec hs he) ?_
        intro o5 e5
        have := kd_is_lt e5
        refine spec_mono this ?_
        intro r hr
        rw [hr]
        simp only [OverlapRhs, s1, s2, s3, true_and]

end Lemma.Proofs
