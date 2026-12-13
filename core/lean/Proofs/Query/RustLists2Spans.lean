module
public import Proofs.Machine.History

public import Proofs.Query.RustLists2One

/-! Part C8 of goal 5, run 6: **the spans of `keys_of_list`** (`astep/lists.rs`, lines 655 to 672).

Per element `k`, the span is the pool indices from `starts[k]` to `starts[k+1]` whose choice may
give values; the loop stops at the first empty span (`full` false).

- `spanOf`: the model of one span.
- `span_loop_spec`: the inner loop (`keys_of_list_loop2_loop0`).
- `spans_loop_spec`: the outer loop (`keys_of_list_loop2`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide

/-- The pool indices from `a` to `b` whose choice may give values. -/
def spanFrom (P : List eval.query.astep.lists.Choice) (a b : Nat) : List Nat :=
  (List.range' a (b - a)).filter (fun j => (P[j]?.map (·.values)).getD false)

/-- The span of element `k` under the starts `S`. -/
def spanOf (S : List Nat) (P : List eval.query.astep.lists.Choice) (k : Nat) : List Nat :=
  spanFrom P (S.getD k 0) (S.getD (k + 1) 0)

theorem spanFrom_succ (P : List eval.query.astep.lists.Choice) {a j : Nat} (h : a ≤ j) :
    spanFrom P a (j + 1) = spanFrom P a j ++
      (if (P[j]?.map (·.values)).getD false then [j] else []) := by
  unfold spanFrom
  rw [show j + 1 - a = (j - a) + 1 by omega, List.range'_concat, List.filter_append]
  congr 1
  rw [show a + 1 * (j - a) = j by omega]
  by_cases hv : (P[j]?.map (·.values)).getD false = true
  · simp [List.filter, hv]
  · simp [List.filter, hv]

theorem spanFrom_length_le (P : List eval.query.astep.lists.Choice) (a j : Nat) :
    (spanFrom P a j).length ≤ j - a := by
  unfold spanFrom
  exact (List.length_filter_le _ _).trans (by rw [List.length_range'])

theorem spanFrom_lt (P : List eval.query.astep.lists.Choice) {a b x : Nat} (hx : x ∈ spanFrom P a b) :
    x < b ∧ ∃ (h : x < P.length), P[x].values = true := by
  unfold spanFrom at hx
  simp only [List.mem_filter, List.mem_range'_1] at hx
  obtain ⟨⟨hax, hxb⟩, hv⟩ := hx
  refine ⟨by omega, ?_⟩
  by_cases h : x < P.length
  · rw [List.getElem?_eq_getElem h] at hv
    exact ⟨h, by simpa using hv⟩
  · rw [List.getElem?_eq_none (by omega)] at hv
    simp at hv

/-- **One span** (lines 660 to 665). -/
theorem span_loop_spec (v : alloc.vec.Vec Usize) (v1 : alloc.vec.Vec eval.query.astep.lists.Choice)
    (k : Usize) (hk : k.val + 1 < v.val.length)
    (hle : v.val[k.val].val ≤ v.val[k.val + 1].val)
    (hP : v.val[k.val + 1].val ≤ v1.val.length) :
    eval.query.astep.lists.keys_of_list_loop2_loop0 v v1 k (alloc.vec.Vec.new Usize) v.val[k.val]
      ⦃ s => s.val.map (·.val) = spanFrom v1.val v.val[k.val].val v.val[k.val + 1].val ⦄ := by
  unfold eval.query.astep.lists.keys_of_list_loop2_loop0
  set a := v.val[k.val].val with ha
  set b := v.val[k.val + 1].val with hb
  apply loop.spec_decr_nat
    (measure := fun x : alloc.vec.Vec Usize × Usize => b - x.2.val)
    (inv := fun x => a ≤ x.2.val ∧ x.2.val ≤ b ∧ x.1.val.map (·.val) = spanFrom v1.val a x.2.val)
  · rintro ⟨sp, j⟩ ⟨haj, hjb, hsp⟩
    simp only at haj hjb hsp ⊢
    unfold eval.query.astep.lists.keys_of_list_loop2_loop0.body
    step as ⟨k1, hk1⟩
    have hvi := vec_index_usize_ok v k1 v.val[k.val + 1] (by rw [hk1]; exact List.getElem?_eq_getElem hk)
    rw [hvi, bind_ok]
    by_cases hlt : j < v.val[k.val + 1]
    · have hjb' : j.val < b := by rw [hb]; scalar_tac
      simp only [hlt, ↓reduceIte]
      have hj1 : j.val < v1.val.length := by omega
      have hci := vec_index_usize_ok v1 j v1.val[j.val] (List.getElem?_eq_getElem hj1)
      simp only [hci, bind_ok]
      have hsucc := spanFrom_succ v1.val haj
      rw [List.getElem?_eq_getElem hj1] at hsucc
      cases hv : v1.val[j.val].values
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨j1, hj1'⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [hj1', hsucc, hsp]
        simp [hv]
      · simp only [↓reduceIte]
        have hspl : sp.val.length < Usize.max := by
          have h1 := congrArg List.length hsp
          have h2 := spanFrom_length_le v1.val a j.val
          simp only [List.length_map] at h1
          scalar_tac
        step as ⟨sp1, hsp1⟩
        step as ⟨j1, hj1'⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [hj1', hsucc, hsp1, List.map_append, hsp]
        simp [hv]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hjb' : j.val = b := by rw [hb]; scalar_tac
      rw [← hjb']
      exact hsp
  · refine ⟨le_refl _, hle, ?_⟩
    simp only [spanFrom]
    rw [← ha, Nat.sub_self]
    simp [alloc.vec.Vec.new]

theorem spanOf_eq (v : alloc.vec.Vec Usize) (P : List eval.query.astep.lists.Choice) {k : Nat}
    (hk : k + 1 < v.val.length) :
    spanOf (v.val.map (·.val)) P k = spanFrom P v.val[k].val v.val[k + 1].val := by
  unfold spanOf
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
  simp

open Lemma.eval.query.astep.lists

abbrev SpanState := alloc.vec.Vec (alloc.vec.Vec Usize) × Bool × Usize
abbrev SpanEnd := alloc.vec.Vec (alloc.vec.Vec Usize) × Bool

def spanBody (n : Usize) (v : alloc.vec.Vec Usize) (pool : alloc.vec.Vec Choice) (z : SpanState) :=
  keys_of_list_loop2.body n v pool z.1 z.2.1 z.2.2

def SpanVisit (n : Usize) (v : alloc.vec.Vec Usize) (pool : alloc.vec.Vec Choice)
    (z : SpanState) (out : ControlFlow SpanState SpanEnd) :=
  match out with
  | .done _ => True
  | .cont _ => z.1.val.length < n.val ∧ ∃ start span,
      v.val[z.2.2.val]? = some start ∧
      keys_of_list_loop2_loop0 v pool z.2.2 (alloc.vec.Vec.new _) start = ok span ∧
      span.val.length ≤ pool.val.length

def SpanVisits (n : Usize) (v : alloc.vec.Vec Usize) (pool : alloc.vec.Vec Choice) :=
  Machine.History (spanBody n v pool) (SpanVisit n v pool) (alloc.vec.Vec.new _,true,0#usize)

/-- **The spans** (lines 655 to 672): `full` iff no span of the `n` elements is empty, and then the
spans are those of `spanOf`. -/
theorem spans_loop_spec (n : Usize) (v : alloc.vec.Vec Usize)
    (v1 : alloc.vec.Vec eval.query.astep.lists.Choice) (hn : n.val + 1 = v.val.length)
    (hmono : ∀ i (h : i + 1 < v.val.length), v.val[i].val ≤ v.val[i + 1].val)
    (hP : ∀ i (h : i < v.val.length), v.val[i].val ≤ v1.val.length) :
    eval.query.astep.lists.keys_of_list_loop2 n v v1 (alloc.vec.Vec.new (alloc.vec.Vec Usize)) true
      0#usize ⦃ x => SpanVisits n v v1 x ∧
      (x.2 = true ↔ ∀ k < n.val, spanOf (v.val.map (·.val)) v1.val k ≠ []) ∧
      (x.2 = true → x.1.val.map (fun s => s.val.map (·.val)) =
        (List.range n.val).map (spanOf (v.val.map (·.val)) v1.val)) ⦄ := by
  unfold eval.query.astep.lists.keys_of_list_loop2
  set S := v.val.map (·.val) with hS
  apply Machine.history
    (measure := fun x : alloc.vec.Vec (alloc.vec.Vec Usize) × Bool × Usize =>
      if x.2.1 then n.val + 1 - x.2.2.val else 0)
    (inv := fun x => x.2.2.val ≤ n.val ∧
      (x.2.1 = true → (∀ i < x.2.2.val, spanOf S v1.val i ≠ []) ∧
        x.1.val.map (fun s => s.val.map (·.val)) = (List.range x.2.2.val).map (spanOf S v1.val)) ∧
      (x.2.1 = false → ∃ i < n.val, spanOf S v1.val i = []))
  · rintro ⟨sp, full, k⟩ ⟨hk, ht, hf⟩
    simp only at hk ht hf ⊢
    unfold eval.query.astep.lists.keys_of_list_loop2.body
    cases full with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      obtain ⟨i, hi, he⟩ := hf rfl
      refine ⟨trivial,⟨fun h => absurd h (by simp), fun h => absurd (h i hi) (by simp [he])⟩,
        fun h => absurd h (by simp)⟩
    | true =>
      obtain ⟨hne, hsp⟩ := ht rfl
      simp only [↓reduceIte]
      by_cases hlt : k < n
      · simp only [hlt, ↓reduceIte]
        have hk1 : k.val + 1 < v.val.length := by scalar_tac
        have hvi := vec_index_usize_ok v k v.val[k.val] (List.getElem?_eq_getElem (by omega))
        simp only [alloc.vec.Vec.index_slice_index, hvi, bind_ok]
        refine spec_bind (QueryWorld.with_call (span_loop_spec v v1 k hk1 (hmono k.val hk1) (hP _ hk1))) ?_
        rintro span ⟨call,hspan⟩
        have visit (u : SpanState) : SpanVisit n v v1 (sp,true,k) (.cont u) := by
          have := congrArg List.length hsp
          simp only [List.length_map,List.length_range] at this
          refine ⟨by dsimp only; scalar_tac,_,span,List.getElem?_eq_getElem (by dsimp only; omega),call,?_⟩
          rw [← List.length_map (f := fun x : Usize => x.val),hspan]
          exact (spanFrom_length_le ..).trans ((Nat.sub_le ..).trans (hP _ hk1))
        rw [← spanOf_eq v v1.val hk1] at hspan
        have hemp : alloc.vec.Vec.is_empty span = ok (decide (span.val.length = 0)) := rfl
        rw [hemp, bind_ok]
        by_cases he : span.val.length = 0
        · simp only [he, decide_true, ↓reduceIte, bind_ok]
          step as ⟨k1, hk1'⟩
          have hex : ∃ i < n.val, spanOf S v1.val i = [] :=
            ⟨k.val, by scalar_tac, by rw [← hspan]; simp [List.length_eq_zero_iff.mp he]⟩
          refine ⟨visit _,?_⟩
          and_intros <;> scalar_tac
        · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hspl : sp.val.length < Usize.max := by
            have := congrArg List.length hsp
            simp only [List.length_map, List.length_range] at this
            scalar_tac
          step as ⟨sp1, hsp1⟩
          step as ⟨k1, hk1'⟩
          have hne1 : ∀ i < k1.val, spanOf S v1.val i ≠ [] := by
            intro i hi
            rw [hk1'] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
            · exact hne i hi
            · rw [hi, ← hspan]
              intro h0
              exact he (by simpa using congrArg List.length h0)
          have hsp2 : sp1.val.map (fun s => s.val.map (·.val)) =
              (List.range k1.val).map (spanOf S v1.val) := by
            rw [hsp1, hk1', List.map_append, hsp, List.range_succ, List.map_append]
            simp [hspan, hS]
          refine ⟨visit _,?_⟩
          and_intros <;> scalar_tac
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hkn : k.val = n.val := by scalar_tac
        rw [hkn] at hne hsp
        exact ⟨trivial,⟨fun _ => hne, fun _ => trivial⟩, fun _ => hsp⟩
  · exact ⟨by simp, fun _ => ⟨fun i hi => absurd hi (by simp), by simp [alloc.vec.Vec.new]⟩,
      fun h => absurd h (by simp)⟩

end Lemma.Link.QueryLists
