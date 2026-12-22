module
public import Specification.Link.Steps
public import Proofs.Plan.TypesDim1

/-! The sum of dimensions of `i128` exponents (`dimension_plus_multiple` of
`engine/src/core/eval/context.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.F1

open Lemma.Ir

theorem exponent_sum_spec (a : I128) (k : I64) (b : I128)
    (h1 : -2 ^ 127 ≤ k.val * b.val ∧ k.val * b.val < 2 ^ 127)
    (h2 : -2 ^ 127 ≤ a.val + k.val * b.val ∧ a.val + k.val * b.val < 2 ^ 127) :
    eval.context.exponent_sum a k b ⦃ r => r.val = a.val + k.val * b.val ⦄ := by
  unfold eval.context.exponent_sum
  have hi : (IScalar.cast .I128 k).val = k.val :=
    IScalar.val_mod_pow_greater_numBits _ _ (by simp [IScalarTy.numBits])
  step*

/-! ### The sum of two dimensions as a list -/

/-- The exponent of a measure in a list of measures and exponents. -/
def valOf (l : List (Nat × Int)) (m : Nat) : Int :=
  ((l.find? fun p => p.1 == m).map (·.2)).getD 0

theorem valOf_nil (m : Nat) : valOf [] m = 0 := rfl

theorem valOf_cons (p : Nat × Int) (l : List (Nat × Int)) (m : Nat) :
    valOf (p :: l) m = if p.1 = m then p.2 else valOf l m := by
  by_cases h : p.1 = m <;> simp [valOf, h]

theorem valOf_of_notMem {l : List (Nat × Int)} {m : Nat} (h : ∀ q ∈ l, q.1 ≠ m) : valOf l m = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [valOf_cons]
    simp only [h p (by simp), ↓reduceIte]
    exact ih (fun q hq => h q (by simp [hq]))

/-- Sorted by measure, strictly. -/
def KSorted (l : List (Nat × Int)) : Prop := (l.map (·.1)).Pairwise (· < ·)

/-- The sum `a + k * b` of two dimensions as lists, in the order of the measures; an exponent that
is zero is left out. -/
def mergeD (k : Int) : List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | [], [] => []
  | x :: xs, [] => x :: mergeD k xs []
  | [], y :: ys => (if k * y.2 = 0 then [] else [(y.1, k * y.2)]) ++ mergeD k [] ys
  | x :: xs, y :: ys =>
    if x.1 < y.1 then x :: mergeD k xs (y :: ys)
    else if y.1 < x.1 then (if k * y.2 = 0 then [] else [(y.1, k * y.2)]) ++ mergeD k (x :: xs) ys
    else (if x.2 + k * y.2 = 0 then [] else [(x.1, x.2 + k * y.2)]) ++ mergeD k xs ys
termination_by xs ys => xs.length + ys.length

theorem mergeD_keys (k : Int) (xs ys : List (Nat × Int)) :
    ∀ p ∈ mergeD k xs ys, (∃ q ∈ xs, q.1 = p.1) ∨ ∃ q ∈ ys, q.1 = p.1 := by
  induction xs, ys using mergeD.induct with
  | case1 => simp [mergeD]
  | case2 x xs ih =>
    intro p hp
    rw [mergeD] at hp
    rcases List.mem_cons.mp hp with h | hp
    · exact Or.inl ⟨x, by simp, by rw [h]⟩
    · rcases ih p hp with ⟨q, hq, e⟩ | ⟨q, hq, e⟩
      · exact Or.inl ⟨q, by simp [hq], e⟩
      · simp at hq
  | case3 y ys ih =>
    intro p hp
    rw [mergeD] at hp
    rcases List.mem_append.mp hp with hp | hp
    · split_ifs at hp
      · simp at hp
      · simp only [List.mem_singleton] at hp
        exact Or.inr ⟨y, by simp, by rw [hp]⟩
    · rcases ih p hp with ⟨q, hq, e⟩ | ⟨q, hq, e⟩
      · simp at hq
      · exact Or.inr ⟨q, by simp [hq], e⟩
  | case4 x xs y ys hlt ih =>
    intro p hp
    rw [mergeD] at hp
    simp only [hlt, ↓reduceIte] at hp
    rcases List.mem_cons.mp hp with h | hp
    · exact Or.inl ⟨x, by simp, by rw [h]⟩
    · rcases ih p hp with ⟨q, hq, e⟩ | ⟨q, hq, e⟩
      · exact Or.inl ⟨q, by simp [hq], e⟩
      · exact Or.inr ⟨q, hq, e⟩
  | case5 x xs y ys h1 h2 ih =>
    intro p hp
    rw [mergeD] at hp
    simp only [h1, h2, ↓reduceIte] at hp
    rcases List.mem_append.mp hp with hp | hp
    · split_ifs at hp
      · simp at hp
      · simp only [List.mem_singleton] at hp
        exact Or.inr ⟨y, by simp, by rw [hp]⟩
    · rcases ih p hp with ⟨q, hq, e⟩ | ⟨q, hq, e⟩
      · exact Or.inl ⟨q, hq, e⟩
      · exact Or.inr ⟨q, by simp [hq], e⟩
  | case6 x xs y ys h1 h2 ih =>
    intro p hp
    rw [mergeD] at hp
    simp only [h1, h2, ↓reduceIte] at hp
    rcases List.mem_append.mp hp with hp | hp
    · split_ifs at hp
      · simp at hp
      · simp only [List.mem_singleton] at hp
        exact Or.inl ⟨x, by simp, by rw [hp]⟩
    · rcases ih p hp with ⟨q, hq, e⟩ | ⟨q, hq, e⟩
      · exact Or.inl ⟨q, by simp [hq], e⟩
      · exact Or.inr ⟨q, by simp [hq], e⟩

theorem kSorted_cons {p : Nat × Int} {l : List (Nat × Int)} :
    KSorted (p :: l) ↔ (∀ q ∈ l, p.1 < q.1) ∧ KSorted l := by
  unfold KSorted
  simp only [List.map_cons, List.pairwise_cons, List.mem_map]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun q hq => h1 q.1 ⟨q, hq, rfl⟩, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun a ⟨q, hq, e⟩ => e ▸ h1 q hq, h2⟩

theorem kSorted_opt {key : Nat} {s : Int} {R : List (Nat × Int)} (hR : ∀ q ∈ R, key < q.1)
    (hs : KSorted R) : KSorted ((if s = 0 then [] else [(key, s)]) ++ R) := by
  by_cases h0 : s = 0
  · simpa [h0] using hs
  · simpa [h0] using kSorted_cons.mpr ⟨hR, hs⟩

theorem mergeD_sorted (k : Int) (xs ys : List (Nat × Int)) (hx : KSorted xs) (hy : KSorted ys) :
    KSorted (mergeD k xs ys) := by
  induction xs, ys using mergeD.induct with
  | case1 => simp [mergeD, KSorted]
  | case2 x xs ih =>
    rw [mergeD]
    obtain ⟨hx1, hx2⟩ := kSorted_cons.mp hx
    refine kSorted_cons.mpr ⟨fun q hq => ?_, ih hx2 hy⟩
    rcases mergeD_keys k xs [] q hq with ⟨r, hr, e⟩ | ⟨r, hr, e⟩
    · rw [← e]; exact hx1 r hr
    · simp at hr
  | case3 y ys ih =>
    rw [mergeD]
    obtain ⟨hy1, hy2⟩ := kSorted_cons.mp hy
    refine kSorted_opt (fun q hq => ?_) (ih hx hy2)
    rcases mergeD_keys k [] ys q hq with ⟨r, hr, e⟩ | ⟨r, hr, e⟩
    · simp at hr
    · rw [← e]; exact hy1 r hr
  | case4 x xs y ys hlt ih =>
    rw [mergeD]
    simp only [hlt, ↓reduceIte]
    obtain ⟨hx1, hx2⟩ := kSorted_cons.mp hx
    obtain ⟨hy1, hy2⟩ := kSorted_cons.mp hy
    refine kSorted_cons.mpr ⟨fun q hq => ?_, ih hx2 hy⟩
    rcases mergeD_keys k xs (y :: ys) q hq with ⟨r, hr, e⟩ | ⟨r, hr, e⟩
    · rw [← e]; exact hx1 r hr
    · rw [← e]
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hlt
      · exact hlt.trans (hy1 r hr)
  | case5 x xs y ys h1 h2 ih =>
    rw [mergeD]
    simp only [h1, h2, ↓reduceIte]
    obtain ⟨hx1, hx2⟩ := kSorted_cons.mp hx
    obtain ⟨hy1, hy2⟩ := kSorted_cons.mp hy
    refine kSorted_opt (fun q hq => ?_) (ih hx hy2)
    rcases mergeD_keys k (x :: xs) ys q hq with ⟨r, hr, e⟩ | ⟨r, hr, e⟩
    · rw [← e]
      rcases List.mem_cons.mp hr with rfl | hr
      · exact h2
      · exact h2.trans (hx1 r hr)
    · rw [← e]; exact hy1 r hr
  | case6 x xs y ys h1 h2 ih =>
    rw [mergeD]
    simp only [h1, h2, ↓reduceIte]
    obtain ⟨hx1, hx2⟩ := kSorted_cons.mp hx
    obtain ⟨hy1, hy2⟩ := kSorted_cons.mp hy
    have he : x.1 = y.1 := by omega
    refine kSorted_opt (fun q hq => ?_) (ih hx2 hy2)
    rcases mergeD_keys k xs ys q hq with ⟨r, hr, e⟩ | ⟨r, hr, e⟩
    · rw [← e]; exact hx1 r hr
    · rw [← e, he]; exact hy1 r hr

theorem valOf_opt {key m : Nat} {s : Int} {R : List (Nat × Int)} (hR : ∀ q ∈ R, key < q.1) :
    valOf ((if s = 0 then [] else [(key, s)]) ++ R) m = if key = m then s else valOf R m := by
  by_cases h0 : s = 0
  · simp only [h0, ↓reduceIte, List.nil_append]
    by_cases hk : key = m
    · simp only [hk, ↓reduceIte]
      exact valOf_of_notMem (fun q hq hqm => absurd (hqm ▸ hR q hq) (by omega))
    · simp [hk]
  · simpa [h0] using valOf_cons (key, s) R m

theorem valOf_gt {l : List (Nat × Int)} {m : Nat} (h : ∀ q ∈ l, m < q.1) : valOf l m = 0 :=
  valOf_of_notMem (fun q hq hqm => absurd (hqm ▸ h q hq) (by omega))

theorem mergeD_val (k : Int) (xs ys : List (Nat × Int)) (hx : KSorted xs) (hy : KSorted ys)
    (m : Nat) : valOf (mergeD k xs ys) m = valOf xs m + k * valOf ys m := by
  induction xs, ys using mergeD.induct with
  | case1 => simp [mergeD, valOf_nil]
  | case2 x xs ih =>
    rw [mergeD]
    obtain ⟨hx1, hx2⟩ := kSorted_cons.mp hx
    rw [valOf_cons, valOf_cons, ih hx2 hy]
    by_cases hm : x.1 = m <;> simp [hm, valOf_nil]
  | case3 y ys ih =>
    rw [mergeD]
    obtain ⟨hy1, hy2⟩ := kSorted_cons.mp hy
    have hR : ∀ q ∈ mergeD k [] ys, y.1 < q.1 := by
      intro q hq
      rcases mergeD_keys k [] ys q hq with ⟨r, hr, e⟩ | ⟨r, hr, e⟩
      · simp at hr
      · rw [← e]; exact hy1 r hr
    rw [valOf_opt hR, ih hx hy2, valOf_cons y ys m]
    by_cases hm : y.1 = m
    · simp [hm, valOf_nil]
    · simp [hm, valOf_nil]
  | case4 x xs y ys hlt ih =>
    rw [mergeD]
    simp only [hlt, ↓reduceIte]
    obtain ⟨hx1, hx2⟩ := kSorted_cons.mp hx
    obtain ⟨hy1, hy2⟩ := kSorted_cons.mp hy
    rw [valOf_cons x _ m, ih hx2 hy, valOf_cons x xs m]
    by_cases hm : x.1 = m
    · have : valOf (y :: ys) m = 0 := by
        refine valOf_gt (fun q hq => ?_)
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [← hm]; exact hlt
        · rw [← hm]; exact hlt.trans (hy1 q hq)
      simp [hm, this]
    · simp [hm]
  | case5 x xs y ys h1 h2 ih =>
    rw [mergeD]
    simp only [h1, h2, ↓reduceIte]
    obtain ⟨hx1, hx2⟩ := kSorted_cons.mp hx
    obtain ⟨hy1, hy2⟩ := kSorted_cons.mp hy
    have hR : ∀ q ∈ mergeD k (x :: xs) ys, y.1 < q.1 := by
      intro q hq
      rcases mergeD_keys k (x :: xs) ys q hq with ⟨r, hr, e⟩ | ⟨r, hr, e⟩
      · rw [← e]
        rcases List.mem_cons.mp hr with rfl | hr
        · exact h2
        · exact h2.trans (hx1 r hr)
      · rw [← e]; exact hy1 r hr
    rw [valOf_opt hR, ih hx hy2, valOf_cons y ys m]
    by_cases hm : y.1 = m
    · have : valOf (x :: xs) m = 0 := by
        refine valOf_gt (fun q hq => ?_)
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [← hm]; exact h2
        · rw [← hm]; exact h2.trans (hx1 q hq)
      simp [hm, this]
    · simp [hm]
  | case6 x xs y ys h1 h2 ih =>
    rw [mergeD]
    simp only [h1, h2, ↓reduceIte]
    obtain ⟨hx1, hx2⟩ := kSorted_cons.mp hx
    obtain ⟨hy1, hy2⟩ := kSorted_cons.mp hy
    have he : x.1 = y.1 := by omega
    have hR : ∀ q ∈ mergeD k xs ys, x.1 < q.1 := by
      intro q hq
      rcases mergeD_keys k xs ys q hq with ⟨r, hr, e⟩ | ⟨r, hr, e⟩
      · rw [← e]; exact hx1 r hr
      · rw [← e, he]; exact hy1 r hr
    rw [valOf_opt hR, ih hx2 hy2, valOf_cons x xs m, valOf_cons y ys m]
    by_cases hm : x.1 = m
    · have hmy : y.1 = m := he ▸ hm
      simp [hm, hmy]
    · have hmy : ¬ y.1 = m := fun h => hm (he ▸ h)
      simp [hm, hmy]

theorem mergeD_nozero (k : Int) (xs ys : List (Nat × Int)) (hx : ∀ p ∈ xs, p.2 ≠ 0) :
    ∀ p ∈ mergeD k xs ys, p.2 ≠ 0 := by
  induction xs, ys using mergeD.induct with
  | case1 => simp [mergeD]
  | case2 x xs ih =>
    intro p hp
    rw [mergeD] at hp
    rcases List.mem_cons.mp hp with h | hp
    · rw [h]; exact hx x (by simp)
    · exact ih (fun q hq => hx q (by simp [hq])) p hp
  | case3 y ys ih =>
    intro p hp
    rw [mergeD] at hp
    rcases List.mem_append.mp hp with hp | hp
    · split_ifs at hp with h0
      · simp at hp
      · simp only [List.mem_singleton] at hp; rw [hp]; exact h0
    · exact ih hx p hp
  | case4 x xs y ys hlt ih =>
    intro p hp
    rw [mergeD] at hp
    simp only [hlt, ↓reduceIte] at hp
    rcases List.mem_cons.mp hp with h | hp
    · rw [h]; exact hx x (by simp)
    · exact ih (fun q hq => hx q (by simp [hq])) p hp
  | case5 x xs y ys h1 h2 ih =>
    intro p hp
    rw [mergeD] at hp
    simp only [h1, h2, ↓reduceIte] at hp
    rcases List.mem_append.mp hp with hp | hp
    · split_ifs at hp with h0
      · simp at hp
      · simp only [List.mem_singleton] at hp; rw [hp]; exact h0
    · exact ih hx p hp
  | case6 x xs y ys h1 h2 ih =>
    intro p hp
    rw [mergeD] at hp
    simp only [h1, h2, ↓reduceIte] at hp
    rcases List.mem_append.mp hp with hp | hp
    · split_ifs at hp with h0
      · simp at hp
      · simp only [List.mem_singleton] at hp; rw [hp]; exact h0
    · exact ih (fun q hq => hx q (by simp [hq])) p hp

theorem mergeD_bound (k : Int) (A B : Nat) (xs ys : List (Nat × Int))
    (hx : ∀ p ∈ xs, p.2.natAbs ≤ A) (hy : ∀ p ∈ ys, p.2.natAbs ≤ B) :
    ∀ p ∈ mergeD k xs ys, p.2.natAbs ≤ A + k.natAbs * B := by
  have hk : ∀ y ∈ ys, (k * y.2).natAbs ≤ k.natAbs * B := fun y hy' => by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (hy y hy')
  induction xs, ys using mergeD.induct with
  | case1 => simp [mergeD]
  | case2 x xs ih =>
    intro p hp
    rw [mergeD] at hp
    rcases List.mem_cons.mp hp with h | hp
    · rw [h]; have := hx x (by simp); omega
    · exact ih (fun q hq => hx q (by simp [hq])) hy (fun y hy' => hk y hy') p hp
  | case3 y ys ih =>
    intro p hp
    rw [mergeD] at hp
    rcases List.mem_append.mp hp with hp | hp
    · split_ifs at hp with h0
      · simp at hp
      · simp only [List.mem_singleton] at hp; rw [hp]; have := hk y (by simp); simp only at this ⊢; omega
    · exact ih hx (fun q hq => hy q (by simp [hq])) (fun y hy' => hk y (by simp [hy'])) p hp
  | case4 x xs y ys hlt ih =>
    intro p hp
    rw [mergeD] at hp
    simp only [hlt, ↓reduceIte] at hp
    rcases List.mem_cons.mp hp with h | hp
    · rw [h]; have := hx x (by simp); omega
    · exact ih (fun q hq => hx q (by simp [hq])) hy hk p hp
  | case5 x xs y ys h1 h2 ih =>
    intro p hp
    rw [mergeD] at hp
    simp only [h1, h2, ↓reduceIte] at hp
    rcases List.mem_append.mp hp with hp | hp
    · split_ifs at hp with h0
      · simp at hp
      · simp only [List.mem_singleton] at hp; rw [hp]; have := hk y (by simp); simp only at this ⊢; omega
    · exact ih hx (fun q hq => hy q (by simp [hq])) (fun y hy' => hk y (by simp [hy'])) p hp
  | case6 x xs y ys h1 h2 ih =>
    intro p hp
    rw [mergeD] at hp
    simp only [h1, h2, ↓reduceIte] at hp
    rcases List.mem_append.mp hp with hp | hp
    · split_ifs at hp with h0
      · simp at hp
      · simp only [List.mem_singleton] at hp; rw [hp]
        have h3 := hx x (by simp); have h4 := hk y (by simp)
        simp only at h4 ⊢
        have := Int.natAbs_add_le x.2 (k * y.2)
        omega
    · exact ih (fun q hq => hx q (by simp [hq])) (fun q hq => hy q (by simp [hq]))
        (fun y hy' => hk y (by simp [hy'])) p hp

/-! ### The loop -/

/-- The measures and exponents of a vector as a list of numbers. -/
def conv (v : List (Usize × I128)) : List (Nat × Int) := v.map fun p => (p.1.val, p.2.val)

theorem conv_cons (p : Usize × I128) (l : List (Usize × I128)) :
    conv (p :: l) = (p.1.val, p.2.val) :: conv l := rfl

theorem conv_append (l l' : List (Usize × I128)) : conv (l ++ l') = conv l ++ conv l' :=
  List.map_append

theorem unmerged_spec (a : Slice (Usize × I128)) (i : Usize) (b : Slice (Usize × I128)) (j : Usize) :
    eval.context.unmerged a i b j ⦃ r => r = decide (i.val < a.val.length ∨ j.val < b.val.length) ⦄ := by
  unfold eval.context.unmerged
  have h1 := Slice.len_val a
  have h2 := Slice.len_val b
  by_cases hi : i < Slice.len a
  · simp only [hi, ↓reduceIte, spec_ok]
    have : i.val < a.val.length := by scalar_tac
    simp [this]
  · simp only [hi, ↓reduceIte, spec_ok]
    have : ¬ i.val < a.val.length := by scalar_tac
    by_cases hj : j < Slice.len b
    · have : j.val < b.val.length := by scalar_tac
      simp [*]
    · have : ¬ j.val < b.val.length := by scalar_tac
      simp [*]

theorem push_exponent_spec (out : alloc.vec.Vec (Usize × I128)) (measure : Usize) (a : I128)
    (k : I64) (b : I128) (hlen : out.val.length < Usize.max)
    (h1 : -2 ^ 127 ≤ k.val * b.val ∧ k.val * b.val < 2 ^ 127)
    (h2 : -2 ^ 127 ≤ a.val + k.val * b.val ∧ a.val + k.val * b.val < 2 ^ 127) :
    eval.context.push_exponent out measure a k b ⦃ r => conv r.val = conv out.val ++
      (if a.val + k.val * b.val = 0 then [] else [(measure.val, a.val + k.val * b.val)]) ∧
      r.val.length ≤ out.val.length + 1 ⦄ := by
  unfold eval.context.push_exponent
  step with exponent_sum_spec a k b h1 h2 as ⟨sum, hs⟩
  by_cases h0 : sum = 0#i128
  · have : sum.val = 0 := by rw [h0]; rfl
    have h0' : a.val + k.val * b.val = 0 := by omega
    simp [h0, h0']
  · have : sum.val ≠ 0 := fun h => h0 (IScalar.eq_of_val_eq h)
    have h0' : ¬ a.val + k.val * b.val = 0 := by omega
    simp only [bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte]
    step as ⟨out', ho⟩
    simp only [h0', ↓reduceIte, ho, conv_append, conv_cons, hs]
    simp [conv]

theorem drop_conv {l : List (Usize × I128)} {i : Nat} {x : Usize × I128} (hx : l[i]? = some x) :
    (conv l).drop i = (x.1.val, x.2.val) :: (conv l).drop (i + 1) := by
  have hi : i < l.length := (List.getElem?_eq_some_iff.mp hx).1
  have hx' : l[i] = x := by simpa [List.getElem?_eq_getElem hi] using hx
  have hc : i < (conv l).length := by simpa [conv] using hi
  rw [List.drop_eq_getElem_cons hc]
  simp [conv, hx']

theorem drop_conv_nil {l : List (Usize × I128)} {i : Nat} (h : l.length ≤ i) :
    (conv l).drop i = [] := List.drop_of_length_le (by simpa [conv] using h)

/-- The loop of `dimension_plus_multiple`. -/
theorem plus_multiple_loop_spec (a b : Slice (Usize × I128)) (k : I64) (A B : Nat)
    (hA : ∀ p ∈ a.val, p.2.val.natAbs ≤ A) (hB : ∀ p ∈ b.val, p.2.val.natAbs ≤ B)
    (hov : A + k.val.natAbs * B < 2 ^ 127)
    (hlen : a.val.length + b.val.length < Usize.max) (out : alloc.vec.Vec (Usize × I128))
    (i j : Usize) (hi : i.val ≤ a.val.length) (hj : j.val ≤ b.val.length)
    (hout : out.val.length ≤ i.val + j.val)
    (hinv : conv out.val ++ mergeD k.val ((conv a.val).drop i.val) ((conv b.val).drop j.val) =
      mergeD k.val (conv a.val) (conv b.val)) :
    eval.context.dimension_plus_multiple_loop a b k out i j ⦃ r =>
      conv r.val = mergeD k.val (conv a.val) (conv b.val) ∧
        r.val.length ≤ a.val.length + b.val.length ⦄ := by
  have hla := Slice.len_val a
  have hlb := Slice.len_val b
  unfold eval.context.dimension_plus_multiple_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × I128) × Usize × Usize) =>
      (a.val.length - q.2.1.val) + (b.val.length - q.2.2.val))
    (inv := fun q => q.2.1.val ≤ a.val.length ∧ q.2.2.val ≤ b.val.length ∧
      q.1.val.length ≤ q.2.1.val + q.2.2.val ∧
      conv q.1.val ++ mergeD k.val ((conv a.val).drop q.2.1.val) ((conv b.val).drop q.2.2.val) =
        mergeD k.val (conv a.val) (conv b.val))
  · rintro ⟨o, i', j'⟩ ⟨hi', hj', ho', hinv'⟩
    simp only at hi' hj' ho' hinv' ⊢
    unfold eval.context.dimension_plus_multiple_loop.body
    step with unmerged_spec a i' b j' as ⟨b1, hb1⟩
    by_cases hb : b1 = true
    · simp only [hb, ↓reduceIte]
      have hu : i'.val < a.val.length ∨ j'.val < b.val.length := by
        have := hb1; rw [hb] at this
        simpa using this.symm
      by_cases hia : i' ≥ Slice.len a
      · have hia' : a.val.length ≤ i'.val := by scalar_tac
        have hjb : j'.val < b.val.length := by omega
        obtain ⟨⟨y1, y2⟩, hy⟩ : ∃ y, b.val[j'.val]? = some y := ⟨_, List.getElem?_eq_getElem hjb⟩
        have iy : Slice.index_usize b j' = ok (y1, y2) := by simp [Slice.index_usize, hy]
        simp only [hia, ↓reduceIte, iy, bind_ok]
        have hyB : y2.val.natAbs ≤ B := hB _ (List.mem_of_getElem? hy)
        have hkb : (k.val * y2.val).natAbs ≤ k.val.natAbs * B := by
          rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hyB
        have hol : o.val.length < Usize.max := by omega
        step with push_exponent_spec o y1 0#i128 k y2 hol (by simp; omega) (by simp; omega)
          as ⟨out1, ho1, ho1l⟩
        step as ⟨j1, hj1⟩
        have hj1v : j1.val = j'.val + 1 := by scalar_tac
        refine ⟨hi', by omega, by omega, ?_, by omega⟩
        have e1 : (conv a.val).drop i'.val = [] := drop_conv_nil hia'
        rw [drop_conv hy] at hinv'
        rw [e1] at hinv' ⊢
        rw [hj1v, ho1, ← hinv']
        simp [mergeD, conv]
      · have hia' : i'.val < a.val.length := by scalar_tac
        obtain ⟨⟨x1, x2⟩, hx⟩ : ∃ x, a.val[i'.val]? = some x := ⟨_, List.getElem?_eq_getElem hia'⟩
        have ix : Slice.index_usize a i' = ok (x1, x2) := by simp [Slice.index_usize, hx]
        have hxA : x2.val.natAbs ≤ A := hA _ (List.mem_of_getElem? hx)
        by_cases hjb : j' ≥ Slice.len b
        · have hjb' : b.val.length ≤ j'.val := by scalar_tac
          simp only [hia, ↓reduceIte, hjb, ix, bind_ok]
          step as ⟨out1, ho1⟩
          step as ⟨i1, hi1⟩
          have hi1v : i1.val = i'.val + 1 := by scalar_tac
          have hol : o.val.length < Usize.max := by omega
          have hl1 : out1.val.length = o.val.length + 1 := by simp [ho1]
          refine ⟨by omega, hj', by omega, ?_, by omega⟩
          have e2 : (conv b.val).drop j'.val = [] := drop_conv_nil hjb'
          rw [drop_conv hx, e2] at hinv'
          rw [e2, hi1v, ← hinv']
          simp [ho1, mergeD, conv]
        · have hjb' : j'.val < b.val.length := by scalar_tac
          obtain ⟨⟨y1, y2⟩, hy⟩ : ∃ y, b.val[j'.val]? = some y := ⟨_, List.getElem?_eq_getElem hjb'⟩
          have iy : Slice.index_usize b j' = ok (y1, y2) := by simp [Slice.index_usize, hy]
          have hyB : y2.val.natAbs ≤ B := hB _ (List.mem_of_getElem? hy)
          have hkb : (k.val * y2.val).natAbs ≤ k.val.natAbs * B := by
            rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hyB
          have hol : o.val.length < Usize.max := by omega
          have hrx := drop_conv hx
          have hry := drop_conv hy
          simp only [hia, ↓reduceIte, hjb, ix, iy, bind_ok]
          dsimp only at hrx hry
          change spec (if y1 < x1 then _ else _) _
          by_cases hgt : y1 < x1
          · simp only [hgt, ↓reduceIte]
            step with push_exponent_spec o y1 0#i128 k y2 hol (by simp; omega) (by simp; omega)
              as ⟨out1, ho1, ho1l⟩
            step as ⟨j1, hj1⟩
            have hj1v : j1.val = j'.val + 1 := by scalar_tac
            refine ⟨hi', by omega, by omega, ?_, by omega⟩
            have hlt' : ¬ x1.val < y1.val := by scalar_tac
            have hgt' : y1.val < x1.val := by scalar_tac
            rw [hrx, hry] at hinv'
            rw [hj1v, ho1, ← hinv', hrx]
            simp [mergeD, hlt', hgt', conv]
          · simp only [hgt, ↓reduceIte]
            by_cases hlt : x1 < y1
            · simp only [hlt, ↓reduceIte]
              step as ⟨out1, ho1⟩
              step as ⟨i1, hi1⟩
              have hi1v : i1.val = i'.val + 1 := by scalar_tac
              have hl1 : out1.val.length = o.val.length + 1 := by simp [ho1]
              refine ⟨by omega, hj', by omega, ?_, by omega⟩
              have hlt' : x1.val < y1.val := by scalar_tac
              rw [hrx, hry] at hinv'
              rw [hi1v, ← hinv', hry]
              simp [ho1, mergeD, hlt', conv]
            · simp only [hlt, ↓reduceIte]
              have hxy : x1 = y1 := by
                apply UScalar.eq_of_val_eq
                scalar_tac
              subst hxy
              step with push_exponent_spec o x1 x2 k y2 hol (by simp; omega) (by simp; omega)
                as ⟨out1, ho1, ho1l⟩
              step as ⟨i1, hi1⟩
              step as ⟨j1, hj1⟩
              have hi1v : i1.val = i'.val + 1 := by scalar_tac
              have hj1v : j1.val = j'.val + 1 := by scalar_tac
              refine ⟨by omega, by omega, by omega, ?_, by omega⟩
              have hlt' : ¬ x1.val < x1.val := by omega
              rw [hrx, hry] at hinv'
              rw [hi1v, hj1v, ho1, ← hinv']
              simp [mergeD, conv]
    · have hb' : b1 = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, ↓reduceIte, spec_ok]
      have hu : ¬ (i'.val < a.val.length ∨ j'.val < b.val.length) := by
        have := hb1; rw [hb'] at this
        simpa using this.symm
      have e1 : (conv a.val).drop i'.val = [] := drop_conv_nil (by omega)
      have e2 : (conv b.val).drop j'.val = [] := drop_conv_nil (by omega)
      rw [e1, e2] at hinv'
      exact ⟨by simpa [mergeD] using hinv',by omega⟩
  · exact ⟨hi, hj, hout, hinv⟩

theorem dimension_plus_multiple_spec (a b : Slice (Usize × I128)) (k : I64) (A B : Nat)
    (hA : ∀ p ∈ a.val, p.2.val.natAbs ≤ A) (hB : ∀ p ∈ b.val, p.2.val.natAbs ≤ B)
    (hov : A + k.val.natAbs * B < 2 ^ 127) (hlen : a.val.length + b.val.length < Usize.max) :
    eval.context.dimension_plus_multiple a b k (alloc.vec.Vec.new _) ⦃ r =>
      conv r.val = mergeD k.val (conv a.val) (conv b.val) ∧
        r.val.length ≤ a.val.length + b.val.length ⦄ := by
  unfold eval.context.dimension_plus_multiple
  exact plus_multiple_loop_spec a b k A B hA hB hov hlen _ 0#usize 0#usize (by simp) (by simp)
    (by simp [alloc.vec.Vec.new]) (by simp [conv, alloc.vec.Vec.new])

end Lemma.Link.F1
