module
public import Proofs.Steps.PureOrders
public import Proofs.Steps.OrderCalls

/-! The stable sort of `engine/src/core/eval/orders.rs` (`sorted_positions`, a bottom-up
merge sort of positions) and `merge_sort_thunks`, against Lean `sortThunks`. Keys of one kind
(`OneKind`) are a total preorder on their positions (`oneKind_totalOn`); a list of positions sorted
by `SB` (not after, and in the order of the positions when equal) is unique (`sb_unique`), and both
the fold of `insertStable` (`sortThunks_eq`, `insSort_spec`) and the merge sort
(`sorted_positions_spec`) give one. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Merge

open Lemma.Ir Lemma.Link

/-! ## A total preorder on positions and the order that it sorts by -/

/-- A test of positions is a total preorder on the positions below `n`. -/
def TotalOn (le : Nat → Nat → Bool) (n : Nat) : Prop :=
  (∀ i j, i < n → j < n → le i j = true ∨ le j i = true) ∧
    ∀ i j k, i < n → j < n → k < n → le i j = true → le j k = true → le i k = true

/-- The position `i` is sorted before `j`: not after it, and before it when the two are equal. -/
def SB (le : Nat → Nat → Bool) (i j : Nat) : Prop := le i j = true ∧ (le j i = true → i ≤ j)

theorem sb_antisymm {le : Nat → Nat → Bool} {i j : Nat} (h1 : SB le i j) (h2 : SB le j i) :
    i = j := by
  have := h1.2 h2.1
  have := h2.2 h1.1
  omega

/-- Two lists of positions that are sorted by `SB` and have the same positions are equal. -/
theorem sb_unique {le : Nat → Nat → Bool} :
    ∀ {l₁ l₂ : List Nat}, l₁.Perm l₂ → l₁.Pairwise (SB le) → l₂.Pairwise (SB le) → l₁ = l₂
  | [], l₂, hp, _, _ => (List.Perm.nil_eq hp)
  | a :: t₁, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: t₁, b :: t₂, hp, h₁, h₂ => by
    have hab : a = b := by
      by_contra hne
      have ha : a ∈ t₂ := by
        rcases List.mem_cons.mp (hp.mem_iff.mp (List.mem_cons_self ..)) with h | h
        · exact absurd h hne
        · exact h
      have hb : b ∈ t₁ := by
        rcases List.mem_cons.mp (hp.mem_iff.mpr (List.mem_cons_self ..)) with h | h
        · exact absurd h.symm hne
        · exact h
      exact hne (sb_antisymm ((List.pairwise_cons.mp h₁).1 b hb) ((List.pairwise_cons.mp h₂).1 a ha))
    subst hab
    rw [sb_unique (List.Perm.cons_inv hp) (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2]

/-! ## The merge of two sorted runs -/

theorem merge_pw {le : Nat → Nat → Bool} {n : Nat} (ht : TotalOn le n) :
    ∀ (k : Nat) (l r : List Nat), l.length + r.length = k → (∀ x ∈ l, x < n) →
      (∀ x ∈ r, x < n) → (∀ a ∈ l, ∀ b ∈ r, a < b) → l.Pairwise (SB le) →
      r.Pairwise (SB le) → (List.merge l r le).Pairwise (SB le) := by
  intro k
  induction k with
  | zero =>
    intro l r hk _ _ _ _ _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst l r
    simp
  | succ k ih =>
    intro l r hk hl hr hlr pl pr
    match l, r with
    | [], r => simpa using pr
    | a :: l, [] => simpa using pl
    | a :: l, b :: r =>
      rw [List.cons_merge_cons]
      have ha : a < n := hl a (by simp)
      have hb : b < n := hr b (by simp)
      have hab : a < b := hlr a (by simp) b (by simp)
      have pl' := List.pairwise_cons.mp pl
      have pr' := List.pairwise_cons.mp pr
      by_cases hle : le a b = true
      · simp only [hle, ↓reduceIte]
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih l (b :: r) (by simp at hk ⊢; omega)
          (fun x hx => hl x (by simp [hx])) hr
          (fun x hx y hy => hlr x (by simp [hx]) y hy) pl'.2 pr⟩
        rcases List.mem_merge.mp hy with hy | hy
        · exact pl'.1 y hy
        · refine ⟨?_, fun _ => le_of_lt (hlr a (by simp) y hy)⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hle
          · exact ht.2 a b y ha hb (hr y (by simp [hy])) hle (pr'.1 y hy).1
      · have hba : le b a = true := by
          rcases ht.1 a b ha hb with h | h
          · exact absurd h hle
          · exact h
        simp only [hle, Bool.false_eq_true, ↓reduceIte]
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih (a :: l) r (by simp at hk ⊢; omega)
          hl (fun x hx => hr x (by simp [hx]))
          (fun x hx y hy => hlr x hx y (by simp [hy])) pl pr'.2⟩
        rcases List.mem_merge.mp hy with hy | hy
        · have hy' : y < n := hl y hy
          have hyb : y < b := hlr y hy b (by simp)
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨hba, fun h => absurd h hle⟩
          · have hay := (pl'.1 y hy).1
            refine ⟨ht.2 b a y hb ha hy' hba hay, fun h => ?_⟩
            exact absurd (ht.2 a y b ha hy' hb hay h) hle
        · exact pr'.1 y hy

/-! ## The insertion of a position -/

/-- A position placed in a list of positions, after every position that is not after it (Lean
`insertStable` on positions). -/
def insIdx (le : Nat → Nat → Bool) (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if le y x then y :: insIdx le x ys else x :: y :: ys

theorem insIdx_perm (le : Nat → Nat → Bool) (x : Nat) :
    ∀ ys : List Nat, (insIdx le x ys).Perm (x :: ys)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insIdx
    split
    · exact ((insIdx_perm le x ys).cons y).trans (List.Perm.swap x y ys)
    · exact List.Perm.refl _

theorem insIdx_pw {le : Nat → Nat → Bool} {n : Nat} (ht : TotalOn le n) (x : Nat) (hx : x < n) :
    ∀ ys : List Nat, (∀ y ∈ ys, y < x) → ys.Pairwise (SB le) → (insIdx le x ys).Pairwise (SB le)
  | [] => fun _ _ => by simp [insIdx]
  | y :: ys => fun hlt pw => by
    have pw' := List.pairwise_cons.mp pw
    have hyx : y < x := hlt y (by simp)
    have hy : y < n := by omega
    unfold insIdx
    by_cases hle : le y x = true
    · simp only [hle, ↓reduceIte]
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, insIdx_pw ht x hx ys
        (fun z hz => hlt z (by simp [hz])) pw'.2⟩
      rcases List.mem_cons.mp ((insIdx_perm le x ys).mem_iff.mp hz) with rfl | hz
      · exact ⟨hle, fun _ => le_of_lt hyx⟩
      · exact pw'.1 z hz
    · have hxy : le x y = true := by
        rcases ht.1 y x hy hx with h | h
        · exact absurd h hle
        · exact h
      simp only [hle, Bool.false_eq_true, ↓reduceIte]
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, pw⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hxy, fun h => absurd h hle⟩
      · have hzx : z < x := hlt z (by simp [hz])
        have hz' : z < n := by omega
        have hyz := (pw'.1 z hz).1
        refine ⟨ht.2 x y z hx hy hz' hxy hyz, fun h => ?_⟩
        exact absurd (ht.2 y z x hy hz' hx hyz h) hle

/-- The fold of `insIdx` over the positions below `n`. -/
def insSort (le : Nat → Nat → Bool) (n : Nat) : List Nat :=
  (List.range n).foldl (fun acc i => insIdx le i acc) []

theorem insSort_spec {le : Nat → Nat → Bool} {N : Nat} (ht : TotalOn le N) :
    ∀ n, n ≤ N → (insSort le n).Perm (List.range n) ∧ (insSort le n).Pairwise (SB le)
  | 0, _ => by simp [insSort]
  | n + 1, hn => by
    obtain ⟨hp, hw⟩ := insSort_spec ht n (by omega)
    have hs : insSort le (n + 1) = insIdx le n (insSort le n) := by
      simp [insSort, List.range_succ, List.foldl_append]
    rw [hs]
    refine ⟨(insIdx_perm le n _).trans ?_, insIdx_pw ht n (by omega) _ ?_ hw⟩
    · rw [List.range_succ]
      exact ((hp.cons n).trans (List.perm_append_singleton n _).symm)
    · intro y hy
      exact List.mem_range.mp (hp.mem_iff.mp hy)

/-- The fold of `insIdx` below `n` has `n` positions, whatever the order. -/
theorem insSort_length (le : Nat → Nat → Bool) : ∀ n, (insSort le n).length = n
  | 0 => by simp [insSort]
  | n + 1 => by
    have hs : insSort le (n + 1) = insIdx le n (insSort le n) := by
      simp [insSort, List.range_succ, List.foldl_append]
    rw [hs, (insIdx_perm le n _).length_eq, List.length_cons, insSort_length le n]

/-! ## `sortThunks` as the sort of positions -/

/-- The key of a position: the value there (a value of no position is never read). -/
def keyAt (xs : List Value) (i : Nat) : Value := xs.getD i (.bool false)

/-- The thunk of a position. -/
def thunkAt (ts : List Thunk) (i : Nat) : Thunk := ts.getD i (.ready (.bool false))

/-- The value `x` goes after `y` in an order ascending (`d` false) or descending by their
scalars. -/
def goesAfter (d : Bool) (x y : Value) : Bool :=
  if d then opCmp x y == some .lt else opCmp x y == some .gt

/-- The key of the position `i` is not after that of `j`. -/
def notAfter (d : Bool) (xs : List Value) (i j : Nat) : Bool :=
  !goesAfter d (keyAt xs i) (keyAt xs j)

theorem insertStable_map (d : Bool) (ks : List Value) (ts : List Thunk) (x : Nat) :
    ∀ acc : List Nat,
      insertStable d (keyAt ks x, thunkAt ts x) (acc.map fun i => (keyAt ks i, thunkAt ts i)) =
        (insIdx (notAfter d ks) x acc).map fun i => (keyAt ks i, thunkAt ts i)
  | [] => by simp [insertStable, insIdx]
  | y :: ys => by
    have hc : (if d then opCmp (keyAt ks y) (keyAt ks x) != some .lt
        else opCmp (keyAt ks y) (keyAt ks x) != some .gt) = notAfter d ks y x := by
      cases d <;> simp [notAfter, goesAfter, bne]
    simp only [List.map_cons, insertStable, insIdx]
    rw [hc]
    split
    · simp [insertStable_map d ks ts x ys]
    · simp

theorem zip_eq_map (ks : List Value) (ts : List Thunk) :
    ks.zip ts = (List.range (min ks.length ts.length)).map
      fun i => (keyAt ks i, thunkAt ts i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
    simp only [List.length_zip] at h1
    simp [keyAt, thunkAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < ks.length),
      List.getElem?_eq_getElem (by omega : i < ts.length)]

theorem foldl_map_ins (d : Bool) (ks : List Value) (ts : List Thunk) :
    ∀ (l acc : List Nat),
      (l.map fun i => (keyAt ks i, thunkAt ts i)).foldl (fun acc x => insertStable d x acc)
          (acc.map fun i => (keyAt ks i, thunkAt ts i)) =
        (l.foldl (fun acc i => insIdx (notAfter d ks) i acc) acc).map
          fun i => (keyAt ks i, thunkAt ts i)
  | [], acc => rfl
  | x :: l, acc => by
    simp only [List.map_cons, List.foldl_cons]
    rw [insertStable_map]
    exact foldl_map_ins d ks ts l _

/-- `sortThunks` is the thunks of the fold of `insIdx` over the positions. -/
theorem sortThunks_eq (d : Bool) (ts : List Thunk) (ks : List Value) :
    sortThunks d ts ks =
      (insSort (notAfter d ks) (min ks.length ts.length)).map (thunkAt ts) := by
  unfold sortThunks insSort
  rw [zip_eq_map]
  have := foldl_map_ins d ks ts (List.range (min ks.length ts.length)) []
  simp only [List.map_nil] at this
  rw [this, List.map_map]
  rfl

/-! ## Keys of one kind -/

/-- The kind of the scalar of a value: values of one kind are ordered by `opCmp`. -/
def kindOf : Value → Option Nat
  | .bool _ => some 0
  | .num _ => some 1
  | .amt _ (.dimension _) => some 1
  | .amt _ .ratio => some 2
  | .text _ => some 3
  | _ => none

/-- Values all of one kind. -/
def OneKind (xs : List Value) : Prop := ∃ k, ∀ x ∈ xs, kindOf x = some k

/-- Not after, by a comparison. -/
def nb {α : Type} [Ord α] (d : Bool) (a b : α) : Bool :=
  if d then compare a b != .lt else compare a b != .gt

theorem nb_total_trans {α : Type} [Ord α] [Std.TransCmp (compare : α → α → Ordering)]
    (d : Bool) (f : Nat → α) (n : Nat) : TotalOn (fun i j => nb d (f i) (f j)) n := by
  refine ⟨fun i j _ _ => ?_, fun i j k _ _ _ h1 h2 => ?_⟩
  · cases d <;> simp only [nb, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq]
    · by_cases h : compare (f i) (f j) = .gt
      · right; rw [Std.OrientedCmp.gt_iff_lt] at h; rw [h]; simp
      · left; exact h
    · by_cases h : compare (f i) (f j) = .lt
      · right; rw [← Std.OrientedCmp.gt_iff_lt] at h; rw [h]; simp
      · left; exact h
  · cases d <;> simp only [nb, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at h1 h2 ⊢
    · exact Std.TransCmp.le_trans h1 h2
    · rw [← Std.OrientedCmp.gt_iff_lt] at h1 h2 ⊢
      exact Std.TransCmp.le_trans h2 h1


theorem totalOn_congr {le le' : Nat → Nat → Bool} {n : Nat}
    (h : ∀ i j, i < n → j < n → le i j = le' i j) (ht : TotalOn le' n) : TotalOn le n := by
  refine ⟨fun i j hi hj => ?_, fun i j k hi hj hk h1 h2 => ?_⟩
  · rw [h i j hi hj, h j i hj hi]; exact ht.1 i j hi hj
  · rw [h i j hi hj] at h1; rw [h j k hj hk] at h2; rw [h i k hi hk]
    exact ht.2 i j k hi hj hk h1 h2

/-- The keys of the positions below `n` of a list of values of one kind, ordered through a
function to a type with a lawful comparison, are a total preorder. -/
theorem totalOn_of_cmp {α : Type} [Ord α] [Std.TransCmp (compare : α → α → Ordering)]
    (d : Bool) (xs : List Value) (n : Nat) (f : Value → α)
    (hf : ∀ i j, i < n → j < n → opCmp (keyAt xs i) (keyAt xs j) =
      some (compare (f (keyAt xs i)) (f (keyAt xs j)))) :
    TotalOn (notAfter d xs) n := by
  refine totalOn_congr (fun i j hi hj => ?_) (nb_total_trans d (fun i => f (keyAt xs i)) n)
  simp only [notAfter, goesAfter, nb, hf i j hi hj]
  cases d <;> simp [bne]

/-- The scalar of a number or an amount of a dimension. -/
def numOfV (x : Value) : ℚ := match scOf x with
  | some (.num q) => q
  | some (.ratio q) => q
  | _ => 0

def boolOfV (x : Value) : Bool := match x with
  | .bool b => b
  | _ => false

def textOfV (x : Value) : List Nat := match x with
  | .text s => s
  | _ => []

theorem cmp_kind0 {x y : Value} (hx : kindOf x = some 0) (hy : kindOf y = some 0) :
    opCmp x y = some (compare (boolOfV x) (boolOfV y)) := by
  rcases x with _ | _ | ⟨_, _ | _⟩ | _ | _ | _ | _ | _ <;>
  rcases y with _ | _ | ⟨_, _ | _⟩ | _ | _ | _ | _ | _ <;>
  first
  | (simp [kindOf] at hx; done)
  | (simp [kindOf] at hy; done)
  | simp [opCmp, scOf, view, Sc.cmp, boolOfV]

theorem cmp_kind1 {x y : Value} (hx : kindOf x = some 1) (hy : kindOf y = some 1) :
    opCmp x y = some (compare (numOfV x) (numOfV y)) := by
  rcases x with _ | _ | ⟨_, _ | _⟩ | _ | _ | _ | _ | _ <;>
  rcases y with _ | _ | ⟨_, _ | _⟩ | _ | _ | _ | _ | _ <;>
  first
  | (simp [kindOf] at hx; done)
  | (simp [kindOf] at hy; done)
  | simp [opCmp, scOf, view, Sc.cmp, numOfV]

theorem cmp_kind2 {x y : Value} (hx : kindOf x = some 2) (hy : kindOf y = some 2) :
    opCmp x y = some (compare (numOfV x) (numOfV y)) := by
  rcases x with _ | _ | ⟨_, _ | _⟩ | _ | _ | _ | _ | _ <;>
  rcases y with _ | _ | ⟨_, _ | _⟩ | _ | _ | _ | _ | _ <;>
  first
  | (simp [kindOf] at hx; done)
  | (simp [kindOf] at hy; done)
  | simp [opCmp, scOf, view, Sc.cmp, numOfV]

theorem cmp_kind3 {x y : Value} (hx : kindOf x = some 3) (hy : kindOf y = some 3) :
    opCmp x y = some (compare (textOfV x) (textOfV y)) := by
  rcases x with _ | _ | ⟨_, _ | _⟩ | _ | _ | _ | _ | _ <;>
  rcases y with _ | _ | ⟨_, _ | _⟩ | _ | _ | _ | _ | _ <;>
  first
  | (simp [kindOf] at hx; done)
  | (simp [kindOf] at hy; done)
  | simp [opCmp, scOf, view, Sc.cmp, textOfV]

/-- The keys of values of one kind are a total preorder on their positions. -/
theorem oneKind_totalOn (d : Bool) (xs : List Value) (hk : OneKind xs) :
    TotalOn (notAfter d xs) xs.length := by
  obtain ⟨k, hk⟩ := hk
  have hmem : ∀ i, i < xs.length → kindOf (keyAt xs i) = some k := fun i hi => by
    apply hk
    simp only [keyAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  match k with
  | 0 => exact totalOn_of_cmp d xs _ boolOfV fun i j hi hj => cmp_kind0 (hmem i hi) (hmem j hj)
  | 1 => exact totalOn_of_cmp d xs _ numOfV fun i j hi hj => cmp_kind1 (hmem i hi) (hmem j hj)
  | 2 => exact totalOn_of_cmp d xs _ numOfV fun i j hi hj => cmp_kind2 (hmem i hi) (hmem j hj)
  | 3 => exact totalOn_of_cmp d xs _ textOfV fun i j hi hj => cmp_kind3 (hmem i hi) (hmem j hj)
  | k + 4 =>
    refine ⟨fun i j hi _ => ?_, fun i _ _ hi _ _ _ _ => ?_⟩ <;>
    · have := hmem i hi
      rcases h : keyAt xs i with _ | _ | ⟨_, _ | _⟩ | _ | _ | _ | _ | _ <;> simp [h, kindOf] at this

theorem totalOn_mono {le : Nat → Nat → Bool} {n m : Nat} (h : m ≤ n) (ht : TotalOn le n) :
    TotalOn le m :=
  ⟨fun i j hi hj => ht.1 i j (by omega) (by omega),
    fun i j k hi hj hk => ht.2 i j k (by omega) (by omega) (by omega)⟩


/-! ## Runs of positions -/

theorem slice_cons (o : List Nat) (a e : Nat) (h : a < e) (he : e ≤ o.length) :
    o.slice a e = o[a] :: o.slice (a + 1) e := by
  unfold List.slice
  rw [List.drop_eq_getElem_cons (by omega)]
  have : e - a = (e - (a + 1)) + 1 := by omega
  rw [this, List.take_succ_cons]

theorem slice_self (o : List Nat) (a : Nat) : o.slice a a = [] := by
  simp [List.slice]

theorem mem_of_mem_slice {o : List Nat} {a e x : Nat} (h : x ∈ o.slice a e) : x ∈ o :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem length_slice (o : List Nat) (a e : Nat) (h : e ≤ o.length) :
    (o.slice a e).length = e - a := by
  simp [List.slice]
  omega

/-- The positions of `L` from `s` to `min (s + w) n` are those from `s` up, sorted. -/
def BlockOK (le : Nat → Nat → Bool) (L : List Nat) (s w n : Nat) : Prop :=
  (L.slice s (min (s + w) n)).Perm (List.range' s (min (s + w) n - s)) ∧
    (L.slice s (min (s + w) n)).Pairwise (SB le)

/-- `L` holds the positions below `n` in runs of `w`, each sorted. -/
def Blk (le : Nat → Nat → Bool) (L : List Nat) (w n : Nat) : Prop :=
  L.length = n ∧ (∀ x ∈ L, x < n) ∧ ∀ s, s % w = 0 → s < n → BlockOK le L s w n

theorem mod_gap {s t m : Nat} (hs : s % m = 0) (ht : t % m = 0) (h : t < s) : t + m ≤ s := by
  obtain ⟨a, rfl⟩ := Nat.dvd_of_mod_eq_zero hs
  obtain ⟨b, rfl⟩ := Nat.dvd_of_mod_eq_zero ht
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at h
    · exact h0
  have : b < a := Nat.lt_of_mul_lt_mul_left h
  have : m * (b + 1) ≤ m * a := Nat.mul_le_mul_left m this
  rw [Nat.mul_succ] at this
  exact this

theorem slice_append_left (M X : List Nat) (s e : Nat) (h : e ≤ M.length) :
    (M ++ X).slice s e = M.slice s e := by
  unfold List.slice
  by_cases hs : s ≤ M.length
  · rw [List.drop_append_of_le_length hs, List.take_append_of_le_length (by simp; omega)]
  · have : e - s = 0 := by omega
    simp [this]

theorem slice_append_right (M X : List Nat) (e : Nat) (h : e - M.length = X.length) :
    (M ++ X).slice M.length e = X := by
  unfold List.slice
  rw [List.drop_left, h, List.take_length]

theorem blk_range (le : Nat → Nat → Bool) (n : Nat) : Blk le (List.range n) 1 n := by
  refine ⟨by simp, fun x hx => List.mem_range.mp hx, fun s _ hs => ?_⟩
  have hm : min (s + 1) n = s + 1 := by omega
  rw [BlockOK, hm, slice_cons _ _ _ (by omega) (by simp; omega), slice_self]
  simp

theorem blk_whole {le : Nat → Nat → Bool} {L : List Nat} {w n : Nat} (hb : Blk le L w n)
    (hw : n ≤ w) : L.Perm (List.range n) ∧ L.Pairwise (SB le) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have : L = [] := List.eq_nil_of_length_eq_zero hb.1
    subst this
    simp
  · have h := hb.2.2 0 (Nat.zero_mod w) h0
    have hm : min (0 + w) n = n := by omega
    rw [BlockOK, hm] at h
    have hL : L.slice 0 n = L := by
      simp [List.slice, ← hb.1]
    rw [hL] at h
    simpa [List.range_eq_range'] using h

theorem blk_wide {le : Nat → Nat → Bool} {L : List Nat} {w n : Nat} (hb : Blk le L w n)
    (hw : n ≤ w) : Blk le L n n := by
  refine ⟨hb.1, hb.2.1, fun s _ hs => ?_⟩
  have h0 : s = 0 := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exact h
    · exfalso
      have : s % n = s := Nat.mod_eq_of_lt hs
      omega
  subst h0
  have h := hb.2.2 0 (Nat.zero_mod w) hs
  have hm : min (0 + w) n = min (0 + n) n := by omega
  rw [BlockOK, hm] at h
  exact h

/-! ## The Rust: `sc_kind`, `of_one_kind`, `goes_after` -/

theorem rep_get {β : Type} {R : Nat → β → Prop} {l : List Usize} {m : List β}
    (h : List.Forall₂ R (l.map (·.val)) m) {i : Nat} (hi : i < l.length) :
    ∃ hm : i < m.length, R l[i].val m[i] := by
  have hl : (l.map (·.val)).length = m.length := h.length_eq
  have hm : i < m.length := by simp at hl; omega
  refine ⟨hm, ?_⟩
  have := (List.forall₂_iff_get.mp h).2 i (by simpa using hi) hm
  simpa using this

theorem keyAt_eq {xs : List Value} {i : Nat} (h : i < xs.length) : keyAt xs i = xs[i] := by
  simp [keyAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem thunkAt_eq {ts : List Thunk} {i : Nat} (h : i < ts.length) : thunkAt ts i = ts[i] := by
  simp [thunkAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem sc_kind_spec (heap : eval.heap.Heap) (i : Usize) (v : Value)
    (nodes : List ir.program.Node) (hv : ValueRep nodes heap i.val v) :
    eval.orders.sc_kind heap i ⦃ r => r.map (·.val) = kindOf v ⦄ := by
  unfold eval.orders.sc_kind
  cases hv with
  | bool h => rw [kd_index_cell _ _ h]; simp [kindOf]
  | num h _ _ _ => rw [kd_index_cell _ _ h]; simp [kindOf]
  | @amt _ x r m q n h hr hv hq hm =>
    rw [kd_index_cell _ _ h]
    cases m <;> cases n <;> simp only [CellMeasRep] at hm <;> simp [kindOf]
  | text h _ _ => rw [kd_index_cell _ _ h]; simp [kindOf]
  | range h _ _ => rw [kd_index_cell _ _ h]; simp [kindOf]
  | list h _ _ => rw [kd_index_cell _ _ h]; simp [kindOf]
  | inst h _ => rw [kd_index_cell _ _ h]; simp [kindOf]
  | keyed h _ _ _ => rw [kd_index_cell _ _ h]; simp [kindOf]

theorem of_one_kind_loop_spec (heap : eval.heap.Heap) (nodes : List ir.program.Node)
    (vs : Slice Usize) (xs : List Value) (hvs : ValuesRep nodes heap vs xs)
    (k : Usize) (same : Bool) (i : Usize) (hi : i.val ≤ vs.val.length) :
    eval.orders.of_one_kind_loop heap vs k same i ⦃ r =>
      (r = true ↔ same = true ∧ ∀ x ∈ xs.drop i.val, kindOf x = some k.val) ⦄ := by
  unfold eval.orders.of_one_kind_loop
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => vs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ vs.val.length ∧
      ((q.1 = true ∧ ∀ x ∈ xs.drop q.2.val, kindOf x = some k.val) ↔
        (same = true ∧ ∀ x ∈ xs.drop i.val, kindOf x = some k.val)))
  · rintro ⟨sm, j⟩ ⟨hj, hq⟩
    simp only at hj hq ⊢
    unfold eval.orders.of_one_kind_loop.body
    cases sm
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      rw [← hq]
      simp
    · simp only [↓reduceIte]
      by_cases hlt : j < Slice.len vs
      · have hlt' : j.val < vs.val.length := by have := Slice.len_val vs; scalar_tac
        simp only [hlt, ↓reduceIte]
        step as ⟨x, hx⟩
        obtain ⟨hm, hxr⟩ := rep_get hvs hlt'
        rw [← hx] at hxr
        have hd : xs.drop j.val = xs[j.val] :: xs.drop (j.val + 1) :=
          List.drop_eq_getElem_cons hm
        step with sc_kind_spec heap x _ nodes hxr as ⟨o, ho⟩
        rcases o with _ | kk
        · simp only [bind_ok]
          step as ⟨j', hj'⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [← hq, hj', hd]
          simp only [Option.map_none] at ho
          simp only [List.forall_mem_cons, ← ho]
          simp
        · simp only [bind_ok]
          step as ⟨j', hj'⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [← hq, hj', hd]
          simp only [Option.map_some] at ho
          have hkk : (kk = k) ↔ kk.val = k.val := ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
          simp only [List.forall_mem_cons, ← ho, Option.some.injEq]
          simp [hkk]
      · simp only [hlt, ↓reduceIte, spec_ok]
        have : j.val = vs.val.length := by have := Slice.len_val vs; scalar_tac
        have hl : xs.length = vs.val.length := by simpa using hvs.length_eq.symm
        rw [← hq, this, ← hl]
        simp
  · exact ⟨hi, Iff.rfl⟩

/-- `of_one_kind`: whether the values are all of one kind. -/
theorem of_one_kind_spec (heap : eval.heap.Heap) (nodes : List ir.program.Node)
    (vs : Slice Usize) (xs : List Value) (hvs : ValuesRep nodes heap vs xs) :
    eval.orders.of_one_kind heap vs ⦃ b => (b = true ↔ OneKind xs) ⦄ := by
  have hl : xs.length = vs.val.length := by simpa using hvs.length_eq.symm
  unfold eval.orders.of_one_kind
  by_cases he : vs.val.length = 0
  · have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx
    have : Slice.length vs = 0 := by simpa [Slice.length] using he
    simp [core.slice.Slice.is_empty, this, OneKind]
  · have hne : ¬ Slice.length vs = 0 := by simpa [Slice.length] using he
    simp only [core.slice.Slice.is_empty, hne, decide_false, bind_ok, Bool.false_eq_true,
      ↓reduceIte]
    have h0 : 0 < vs.val.length := by omega
    step as ⟨x, hx⟩
    obtain ⟨hm, hxr⟩ := rep_get hvs h0
    rw [← hx] at hxr
    step with sc_kind_spec heap x _ nodes hxr as ⟨o, ho⟩
    have hd : xs = xs[0] :: xs.drop 1 := by
      conv_lhs => rw [← List.take_append_drop 1 xs]
      rw [List.take_one, List.head?_eq_getElem? ]
      simp [List.getElem?_eq_getElem hm]
    rcases o with _ | k
    · simp only [Option.map_none] at ho
      simp only [spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨k, hk⟩
      have := hk xs[0] (List.getElem_mem hm)
      rw [← ho] at this
      cases this
    · simp only [Option.map_some] at ho
      refine spec_mono (of_one_kind_loop_spec heap nodes vs xs hvs k true 1#usize (by simp; omega))
        (fun r hr => ?_)
      rw [hr]
      constructor
      · rintro ⟨-, hall⟩
        refine ⟨k.val, fun y hy => ?_⟩
        rw [hd] at hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ho.symm
        · exact hall y (by simpa using hy)
      · rintro ⟨k', hk'⟩
        have h0k : kindOf xs[0] = some k' := hk' xs[0] (List.getElem_mem hm)
        rw [← ho] at h0k
        cases h0k
        exact ⟨rfl, fun y hy => hk' y (List.mem_of_mem_tail (by simpa using hy))⟩

open Lemma.Ir.Execution

variable {M : Type} {c : SortHost M} {prior : List Event} {state : M} {limit : Nat}

theorem goes_after_spec (heap : eval.heap.Heap) (d : Bool) (a b : Usize) (x y : Value)
    (nodes : List ir.program.Node) (hx : ValueRep nodes heap a.val x)
    (hy : ValueRep nodes heap b.val y) (live : c.Live limit prior state) :
    eval.orders.goes_after c.limbs heap d a b state ⦃ r =>
      c.Post limit prior (· = goesAfter d x y) r ⦄ := by
  obtain ⟨o,_,call,ho⟩ := s1_op_cmp_checked heap a b x y nodes hx hy
  obtain ⟨⟨r,t⟩,run,post⟩ := spec_imp_exists (SortHost.comparison live call)
  unfold eval.orders.goes_after
  cases r with
  | Err reason =>
    simpa [run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,SortHost.Post] using post
  | Ok v =>
  obtain ⟨next,rfl⟩ := post
  simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases d <;> rcases v with _ | ⟨_ | _ | _⟩ <;> rcases hc : opCmp x y with _ | ⟨_ | _ | _⟩ <;>
    rw [hc] at ho <;> simp_all [KdOptOrd, OrderingRep, goesAfter,SortHost.Post]

/-! ## `sorted_positions` -/

/-- The merge loop of `sorted_positions`: the merge of the runs `a..mid` and `b..e` of `order`
(by `notAfter`), after `merged`. -/
theorem merge_runs_spec (heap : eval.heap.Heap) (nodes : List ir.program.Node) (d : Bool)
    (vs : Slice Usize) (xs : List Value) (hvs : ValuesRep nodes heap vs xs)
    (order : Slice Usize) (hord : ∀ x ∈ order.val, x.val < vs.val.length)
    (merged : alloc.vec.Vec Usize) (mid e a b : Usize)
    (ha : a.val ≤ mid.val) (hm : mid.val ≤ b.val) (hb : b.val ≤ e.val)
    (he : e.val ≤ order.val.length)
    (hroom : merged.val.length + (mid.val - a.val) + (e.val - b.val) ≤ Usize.max)
    (live : c.Live limit prior state) :
    eval.orders.merge_runs_loop c.limbs heap d vs order merged state a mid e b ⦃ res =>
      c.Post limit prior (fun r =>
      r.val.map (·.val) = merged.val.map (·.val) ++
        List.merge ((order.val.map (·.val)).slice a.val mid.val)
          ((order.val.map (·.val)).slice b.val e.val) (notAfter d xs)) res ⦄ := by
  have hl : xs.length = vs.val.length := by simpa using hvs.length_eq.symm
  unfold eval.orders.merge_runs_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × M × Usize × Usize) =>
      (mid.val - q.2.2.1.val) + (e.val - q.2.2.2.val))
    (inv := fun q => c.Live limit prior q.2.1 ∧ q.2.2.1.val ≤ mid.val ∧ mid.val ≤ q.2.2.2.val ∧ q.2.2.2.val ≤ e.val ∧
      q.1.val.length + (mid.val - q.2.2.1.val) + (e.val - q.2.2.2.val) ≤ Usize.max ∧
      q.1.val.map (·.val) ++ List.merge ((order.val.map (·.val)).slice q.2.2.1.val mid.val)
          ((order.val.map (·.val)).slice q.2.2.2.val e.val) (notAfter d xs) =
        merged.val.map (·.val) ++ List.merge ((order.val.map (·.val)).slice a.val mid.val)
          ((order.val.map (·.val)).slice b.val e.val) (notAfter d xs))
  · rintro ⟨mg, s, a', b'⟩ ⟨current, ha', hm', hb', hr', hq⟩
    simp only at current ha' hm' hb' hr' hq ⊢
    unfold eval.orders.merge_runs_loop.body
    by_cases hlt : a' < mid
    · have hlt' : a'.val < mid.val := by scalar_tac
      have hsa := slice_cons (order.val.map (·.val)) a'.val mid.val hlt' (by simp; omega)
      rw [ite_eq_right (show ¬ a' ≥ mid by scalar_tac)]
      by_cases hbe : b' = e
      · rw [ite_eq_left hbe]
        have hbe' : b'.val = e.val := by rw [hbe]
        step as ⟨i, hi⟩
        step as ⟨mg', hmg'⟩
        step as ⟨a'', ha''⟩
        refine ⟨current, by scalar_tac, hm', hb', by rw [hmg', List.length_append, List.length_singleton]; omega, ?_, by scalar_tac⟩
        rw [← hq, hmg', ha'', hsa, hbe', slice_self, List.merge_right, List.merge_right]
        simp [hi]
      · rw [ite_eq_right hbe, ite_eq_left hlt]
        have hbe' : b'.val < e.val := by
          have : b'.val ≠ e.val := fun h => hbe (UScalar.eq_of_val_eq h)
          omega
        have hsb := slice_cons (order.val.map (·.val)) b'.val e.val hbe' (by simp; omega)
        step as ⟨i, hi⟩
        have hia : i.val < vs.val.length := by
          rw [hi]; exact hord _ (List.getElem_mem (by omega))
        step as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        have hib : i2.val < vs.val.length := by
          rw [hi2]; exact hord _ (List.getElem_mem (by omega))
        step as ⟨i3, hi3⟩
        obtain ⟨hxa, hra⟩ := rep_get hvs hia
        obtain ⟨hxb, hrb⟩ := rep_get hvs hib
        rw [← hi1] at hra
        rw [← hi3] at hrb
        obtain ⟨⟨res,t⟩,check,post⟩ := spec_imp_exists
          (goes_after_spec heap d i1 i3 _ _ nodes hra hrb current)
        simp only [check,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        cases res with
        | Err reason =>
          simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,SortHost.Post] using post
        | Ok g =>
        obtain ⟨paid,hg⟩ := post
        simp only [bind_ok]
        have hna : notAfter d xs i.val i2.val = !g := by
          rw [hg, notAfter, keyAt_eq hxa, keyAt_eq hxb]
        have hO1 : (order.val.map (·.val))[a'.val]'(by simp; omega) = i.val := by simp [hi]
        have hO2 : (order.val.map (·.val))[b'.val]'(by simp; omega) = i2.val := by simp [hi2]
        rw [hO1] at hsa
        rw [hO2] at hsb
        by_cases hgg : g = true
        · rw [ite_eq_left hgg]
          step as ⟨mg', hmg'⟩
          step as ⟨b'', hb''⟩
          refine ⟨paid, ha', by omega, by omega, by rw [hmg', List.length_append, List.length_singleton]; omega, ?_, by scalar_tac⟩
          rw [← hq, hmg', hb'', hsa, hsb, List.cons_merge_cons, hna, hgg]
          simp
        · rw [ite_eq_right hgg]
          have hgf : g = false := by simpa using hgg
          step as ⟨mg', hmg'⟩
          step as ⟨a'', ha''⟩
          have ha3 : a''.val = a'.val + 1 := by simpa using ha''
          refine ⟨paid, by omega, hm', hb', by rw [hmg', List.length_append, List.length_singleton]; omega,
            ?_, by omega⟩
          rw [← hq, hmg', ha3, hsa, hsb, List.cons_merge_cons, hna, hgf]
          simp
    · have hae : a'.val = mid.val := by
        have : ¬ a'.val < mid.val := fun h => hlt (by scalar_tac)
        omega
      rw [ite_eq_left (show a' ≥ mid by scalar_tac)]
      have hsa : (order.val.map (·.val)).slice a'.val mid.val = [] := by
        rw [hae, slice_self]
      by_cases hbe : b' < e
      · rw [ite_eq_right (show ¬ b' ≥ e by scalar_tac)]
        have hbe' : b'.val < e.val := by scalar_tac
        have hne : ¬ b' = e := fun h => by rw [h] at hbe'; omega
        rw [ite_eq_right hne, ite_eq_right hlt]
        have hsb := slice_cons (order.val.map (·.val)) b'.val e.val hbe' (by simp; omega)
        step as ⟨i, hi⟩
        step as ⟨mg', hmg'⟩
        step as ⟨b'', hb''⟩
        refine ⟨current, ha', by omega, by omega, by rw [hmg', List.length_append, List.length_singleton]; omega, ?_, by scalar_tac⟩
        rw [← hq, hmg', hb'', hsa, hsb, List.nil_merge, List.nil_merge]
        simp [hi]
      · rw [ite_eq_left (show b' ≥ e by scalar_tac)]
        have hbe' : b'.val = e.val := by
          have : ¬ b'.val < e.val := fun h => hbe (by scalar_tac)
          omega
        simp only [spec_ok,SortHost.Post]
        refine ⟨current,?_⟩
        rw [← hq, hsa, hbe', slice_self, List.nil_merge]
        simp
  · exact ⟨live, ha, hm, hb, hroom, rfl⟩

/-- An `if` of `sorted_positions`: the end of a run of `w` from `st`, or `n`. -/
theorem run_end_spec (st w n i : Usize) (hi : i.val = n.val - st.val) (hle : st.val ≤ n.val) :
    (if i > w then st + w else ok n : Result Usize) ⦃ e => e.val = min (st.val + w.val) n.val ⦄ := by
  by_cases h : i > w
  · rw [ite_eq_left h]
    have h' : w.val < i.val := by scalar_tac
    have : st.val + w.val ≤ Usize.max := by have := n.hBounds; scalar_tac
    step as ⟨e, he⟩
    rw [he]; omega
  · rw [ite_eq_right h]
    have h' : ¬ w.val < i.val := fun hh => h (by scalar_tac)
    simp only [spec_ok]
    omega

theorem two_dvd_mod {s w : Nat} (h : s % (2 * w) = 0) : s % w = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Dvd.intro_left 2 rfl) (Nat.dvd_of_mod_eq_zero h))

/-- A pass of `sorted_positions`: the runs of `w` of `order`, merged two by two from `start`,
after `merged`, give runs of `2 * w`. -/
theorem pass_spec (heap : eval.heap.Heap) (nodes : List ir.program.Node) (d : Bool)
    (vs : Slice Usize) (xs : List Value) (hvs : ValuesRep nodes heap vs xs) (n : Usize)
    (hn : n.val = vs.val.length) (ht : TotalOn (notAfter d xs) n.val)
    (order : Slice Usize) (width : Usize) (hw1 : 1 ≤ width.val)
    (hO : Blk (notAfter d xs) (order.val.map (·.val)) width.val n.val)
    (merged : alloc.vec.Vec Usize) (start : Usize) (hs : start.val ≤ n.val)
    (hsm : start.val % (2 * width.val) = 0 ∨ start.val = n.val)
    (hml : merged.val.length = start.val) (hmx : ∀ x ∈ merged.val, x.val < n.val)
    (hmb : ∀ s, s % (2 * width.val) = 0 → s < start.val →
      BlockOK (notAfter d xs) (merged.val.map (·.val)) s (2 * width.val) n.val)
    (live : c.Live limit prior state) :
    eval.orders.merge_pass_loop c.limbs heap d vs order width merged state n start ⦃ res =>
      c.Post limit prior (fun r =>
      Blk (notAfter d xs) (r.val.map (·.val)) (2 * width.val) n.val) res ⦄ := by
  have hOl : order.val.length = n.val := by simpa using hO.1
  have hord : ∀ x ∈ order.val, x.val < vs.val.length := fun x hx => by
    rw [← hn]; exact hO.2.1 x.val (List.mem_map_of_mem hx)
  unfold eval.orders.merge_pass_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × M × Usize) => n.val - q.2.2.val)
    (inv := fun q => c.Live limit prior q.2.1 ∧ q.2.2.val ≤ n.val ∧ (q.2.2.val % (2 * width.val) = 0 ∨ q.2.2.val = n.val) ∧
      q.1.val.length = q.2.2.val ∧ (∀ x ∈ q.1.val, x.val < n.val) ∧
      ∀ s, s % (2 * width.val) = 0 → s < q.2.2.val →
        BlockOK (notAfter d xs) (q.1.val.map (·.val)) s (2 * width.val) n.val)
  · rintro ⟨mg, s, st⟩ ⟨current, hs', hsm', hml', hmx', hmb'⟩
    simp only at current hs' hsm' hml' hmx' hmb' ⊢
    unfold eval.orders.merge_pass_loop.body
    by_cases hlt : st < n
    · rw [ite_eq_right (show ¬ st ≥ n by scalar_tac)]
      have hlt' : st.val < n.val := by scalar_tac
      have hst : st.val % (2 * width.val) = 0 := by
        rcases hsm' with h | h
        · exact h
        · omega
      step as ⟨i, hi⟩
      step with run_end_spec st width n i hi (by omega) as ⟨mid, hmid⟩
      step as ⟨i1, hi1⟩
      step with run_end_spec mid width n i1 hi1 (by omega) as ⟨en, hen⟩
      have hen' : en.val = min (st.val + 2 * width.val) n.val := by omega
      obtain ⟨⟨res,t⟩,check,post⟩ := spec_imp_exists
        (merge_runs_spec heap nodes d vs xs hvs order hord mg mid en st mid (by omega)
        (le_refl _) (by omega) (by omega)
        (by have := n.hBounds; rw [hml']; scalar_tac) current)
      simp only [eval.orders.merge_runs,check,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      cases res with
      | Err reason =>
        simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,SortHost.Post] using post
      | Ok mg' =>
      obtain ⟨paid,hmg'⟩ := post
      simp only [bind_ok,spec_ok]
      -- the runs
      set O := order.val.map (·.val) with hOdef
      set L := O.slice st.val mid.val with hLdef
      set R := O.slice mid.val en.val with hRdef
      have hLb : BlockOK (notAfter d xs) O st.val width.val n.val :=
        hO.2.2 st.val (two_dvd_mod hst) hlt'
      have hmid' : min (st.val + width.val) n.val = mid.val := by omega
      rw [BlockOK, hmid'] at hLb
      have hRb : R.Perm (List.range' mid.val (en.val - mid.val)) ∧ R.Pairwise (SB (notAfter d xs)) := by
        by_cases hmn : mid.val < n.val
        · have hm1 : mid.val = st.val + width.val := by omega
          have hmw : mid.val % width.val = 0 := by
            rw [hm1, Nat.add_mod_right]; exact two_dvd_mod hst
          have h := hO.2.2 mid.val hmw hmn
          have he2 : min (mid.val + width.val) n.val = en.val := by omega
          rw [BlockOK, he2] at h
          exact h
        · have h1 : mid.val = n.val := by omega
          have h2 : en.val = n.val := by omega
          rw [hRdef, h1, h2, slice_self]
          simp
      have hLx : ∀ x ∈ L, x < n.val := fun x hx => hO.2.1 x (mem_of_mem_slice hx)
      have hRx : ∀ x ∈ R, x < n.val := fun x hx => hO.2.1 x (mem_of_mem_slice hx)
      have hLR : ∀ a ∈ L, ∀ b ∈ R, a < b := fun a ha b hb => by
        have h1 := List.mem_range'_1.mp (hLb.1.mem_iff.mp ha)
        have h2 := List.mem_range'_1.mp (hRb.1.mem_iff.mp hb)
        omega
      have hMp : (List.merge L R (notAfter d xs)).Perm (List.range' st.val (en.val - st.val)) := by
        refine (List.merge_perm_append ..).trans ((hLb.1.append hRb.1).trans ?_)
        have hs1 : mid.val = st.val + (mid.val - st.val) := by omega
        have hs2 : en.val - st.val = (mid.val - st.val) + (en.val - mid.val) := by omega
        have : List.range' st.val (mid.val - st.val) ++
            List.range' (st.val + (mid.val - st.val)) (en.val - mid.val) =
              List.range' st.val (mid.val - st.val + (en.val - mid.val)) := List.range'_append_1
        rw [← hs1, ← hs2] at this
        rw [this]
      have hMw := merge_pw ht _ L R rfl hLx hRx hLR hLb.2 hRb.2
      have hOlen : O.length = n.val := by rw [hOdef, List.length_map]; exact hOl
      have hLl : L.length = mid.val - st.val := length_slice _ _ _ (by omega)
      have hRl : R.length = en.val - mid.val := length_slice _ _ _ (by omega)
      have hMl : (List.merge L R (notAfter d xs)).length = en.val - st.val := by
        rw [List.length_merge, hLl, hRl]; omega
      refine ⟨paid,by omega, ?_, ?_, ?_, ?_, by omega⟩
      · by_cases h : st.val + 2 * width.val ≤ n.val
        · left
          rw [hen', Nat.min_eq_left h, Nat.add_mod_right]
          exact hst
        · right; omega
      · have := congrArg List.length hmg'
        simp only [List.length_map, List.length_append] at this
        rw [this, hml', hMl]; omega
      · intro x hx
        have hx' : x.val ∈ mg'.val.map (·.val) := List.mem_map_of_mem hx
        rw [hmg'] at hx'
        rcases List.mem_append.mp hx' with h | h
        · obtain ⟨y, hy, hyx⟩ := List.mem_map.mp h
          rw [← hyx]; exact hmx' y hy
        · rcases List.mem_merge.mp h with h | h
          · exact hLx _ h
          · exact hRx _ h
      · intro s hs2 hss
        have hMlen : (mg.val.map (·.val)).length = st.val := by simp [hml']
        by_cases hlt2 : s < st.val
        · have hgap := mod_gap hst hs2 hlt2
          have := hmb' s hs2 hlt2
          rw [BlockOK] at this ⊢
          rw [hmg', slice_append_left _ _ _ _ (by rw [hMlen]; omega)]
          exact this
        · have hse : s = st.val := by
            by_contra hne
            have hgap := mod_gap hs2 hst (by omega)
            omega
          subst hse
          rw [BlockOK, hmg', ← hen', ← hMlen,
            slice_append_right _ _ _ (by rw [hMlen, hMl])]
          rw [hMlen]
          exact ⟨hMp, hMw⟩
    · rw [ite_eq_left (show st ≥ n by scalar_tac)]
      simp only [spec_ok]
      have hse : st.val = n.val := by
        have : ¬ st.val < n.val := fun h => hlt (by scalar_tac)
        omega
      refine ⟨current,by simp [hml', hse], fun x hx => ?_, fun s hs2 hsn => hmb' s hs2 (by omega)⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hmx' y hy
  · exact ⟨live,hs, hsm, hml, hmx, hmb⟩

/-- The passes of `sorted_positions`, from runs of `width`: the positions below `n`, sorted. -/
theorem widths_spec (heap : eval.heap.Heap) (nodes : List ir.program.Node) (d : Bool)
    (vs : Slice Usize) (xs : List Value) (hvs : ValuesRep nodes heap vs xs) (n : Usize)
    (hn : n.val = vs.val.length) (ht : TotalOn (notAfter d xs) n.val)
    (order : alloc.vec.Vec Usize) (width : Usize) (hw1 : 1 ≤ width.val)
    (hO : Blk (notAfter d xs) (order.val.map (·.val)) width.val n.val)
    (small : n.val ≤ limit) (live : c.Live limit prior state) :
    eval.orders.try_sorted_positions_loop1 c.limbs c.slots heap d vs state n order width ⦃ res =>
      c.Post limit prior (fun r =>
      (r.val.map (·.val)).Perm (List.range n.val) ∧
        (r.val.map (·.val)).Pairwise (SB (notAfter d xs))) res ⦄ := by
  unfold eval.orders.try_sorted_positions_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : M × alloc.vec.Vec Usize × Usize) => n.val - q.2.2.val)
    (inv := fun q => c.Live limit prior q.1 ∧ 1 ≤ q.2.2.val ∧ Blk (notAfter d xs) (q.2.1.val.map (·.val)) q.2.2.val n.val)
  · rintro ⟨s,o, w⟩ ⟨current,hw, hb⟩
    simp only at current hw hb ⊢
    unfold eval.orders.try_sorted_positions_loop1.body
    by_cases hlt : w < n
    · rw [ite_eq_right (show ¬ w ≥ n by scalar_tac)]
      have hlt' : w.val < n.val := by scalar_tac
      obtain ⟨⟨r,t⟩,reserve,granted⟩ := spec_imp_exists (SortHost.fresh current n small)
      simp only [reserve,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      cases r with
      | Err reason =>
        simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,SortHost.Post] using granted
      | Ok v =>
      obtain ⟨afterReserve,rfl⟩ := granted
      obtain ⟨⟨res,u⟩,check,post⟩ := spec_imp_exists
        (pass_spec heap nodes d vs xs hvs n hn ht o.deref w hw (by rwa [deref_val]) (alloc.vec.Vec.new Usize)
        0#usize (by simp) (by simp) (by simp [alloc.vec.Vec.new])
        (by simp [alloc.vec.Vec.new]) (by simp) afterReserve)
      have same : n = vs.len := UScalar.eq_of_val_eq (by simpa using hn)
      rw [same] at check
      simp only [eval.orders.merge_pass,check,uncurry,bind_ok]
      cases res with
      | Err reason =>
        simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,SortHost.Post] using post
      | Ok mg =>
      obtain ⟨paid,hmg⟩ := post
      step as ⟨i, hi⟩
      by_cases hle : w ≤ i
      · rw [ite_eq_left hle]
        have hle' : w.val ≤ n.val / 2 := by scalar_tac
        have : w.val * 2 ≤ Usize.max := by have := n.hBounds; scalar_tac
        step as ⟨w', hw'⟩
        refine ⟨paid,by omega, ?_, by omega⟩
        rw [hw', Nat.mul_comm]
        exact hmg
      · rw [ite_eq_right hle]
        have hle' : n.val / 2 < w.val := by
          have : ¬ w.val ≤ i.val := fun h => hle (by scalar_tac)
          omega
        simp only [spec_ok]
        exact ⟨paid,by omega, blk_wide hmg (by omega), by omega⟩
    · rw [ite_eq_left (show w ≥ n by scalar_tac)]
      simp only [spec_ok]
      have : n.val ≤ w.val := by
        have : ¬ w.val < n.val := fun h => hlt (by scalar_tac)
        omega
      exact ⟨current,blk_whole hb this⟩
  · exact ⟨live,hw1, hO⟩

theorem range_loop_spec (n : Usize) (order : alloc.vec.Vec Usize) (i : Usize)
    (hi : i.val ≤ n.val) (ho : order.val.map (·.val) = List.range i.val) :
    eval.orders.try_sorted_positions_loop0 n order i ⦃ r => r.val.map (·.val) = List.range n.val ⦄ := by
  unfold eval.orders.try_sorted_positions_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val.map (·.val) = List.range q.2.val)
  · rintro ⟨o, j⟩ ⟨hj, hq⟩
    simp only at hj hq ⊢
    unfold eval.orders.try_sorted_positions_loop0.body
    by_cases hlt : j < n
    · rw [ite_eq_left hlt]
      have hlt' : j.val < n.val := by scalar_tac
      have hol : o.val.length = j.val := by simpa using congrArg List.length hq
      have : o.val.length < Usize.max := by have := n.hBounds; scalar_tac
      step as ⟨o', ho'⟩
      step as ⟨j', hj'⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho', hj', List.map_append, hq, List.range_succ]
      simp
    · rw [ite_eq_right hlt]
      simp only [spec_ok]
      have : j.val = n.val := by
        have : ¬ j.val < n.val := fun h => hlt (by scalar_tac)
        omega
      rw [hq, this]
  · exact ⟨hi, ho⟩

/-- `sorted_positions`: the positions of the values, sorted by `SB` of their keys, for keys that
are a total preorder. -/
theorem try_sorted_positions_spec (heap : eval.heap.Heap) (nodes : List ir.program.Node) (d : Bool)
    (vs : Slice Usize) (xs : List Value) (hvs : ValuesRep nodes heap vs xs)
    (ht : TotalOn (notAfter d xs) xs.length) (small : xs.length ≤ limit)
    (live : c.Live limit prior state) :
    eval.orders.try_sorted_positions c.limbs c.slots heap d vs state ⦃ res =>
      c.Post limit prior (fun r =>
      (r.val.map (·.val)).Perm (List.range xs.length) ∧
        (r.val.map (·.val)).Pairwise (SB (notAfter d xs))) res ⦄ := by
  have hl : xs.length = vs.val.length := by simpa using hvs.length_eq.symm
  have hn : (Slice.len vs).val = vs.val.length := Slice.len_val vs
  unfold eval.orders.try_sorted_positions
  obtain ⟨⟨r,t⟩,reserve,granted⟩ := spec_imp_exists (SortHost.fresh live vs.len (by omega))
  simp only [reserve,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases r with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,SortHost.Post] using granted
  | Ok v =>
  obtain ⟨afterReserve,rfl⟩ := granted
  step with range_loop_spec (Slice.len vs) (alloc.vec.Vec.new Usize) 0#usize (by simp)
    (by simp [alloc.vec.Vec.new]) as ⟨o, ho⟩
  have len := hn.trans hl.symm
  have done := widths_spec heap nodes d vs xs hvs (Slice.len vs) hn (by rw [len]; exact ht)
    o 1#usize (by simp) (by rw [ho]; exact blk_range _ _) (by omega) afterReserve
  simpa only [len] using done

theorem sorted_positions_spec (heap : eval.heap.Heap) (nodes : List ir.program.Node) (d : Bool)
    (vs : Slice Usize) (xs : List Value) (hvs : ValuesRep nodes heap vs xs)
    (ht : TotalOn (notAfter d xs) xs.length) :
    eval.orders.sorted_positions heap d vs ⦃ r =>
      (r.val.map (·.val)).Perm (List.range xs.length) ∧
        (r.val.map (·.val)).Pairwise (SB (notAfter d xs)) ⦄ := by
  obtain ⟨order,run,ok⟩ := SortHost.result (try_sorted_positions_spec heap nodes d vs xs hvs ht
    le_rfl (SortHost.begin_call (c := SortHost.direct) (prior := []) (s := ()) trivial))
  unfold eval.orders.sorted_positions
  simp only [SortHost.direct] at run
  simp only [run,uncurry,bind_ok,spec_ok]
  exact ok

/-- `sorted_positions` for keys of one kind: the positions of the values, sorted by `SB`. -/
theorem sorted_positions_oneKind_spec (heap : eval.heap.Heap) (nodes : List ir.program.Node)
    (d : Bool) (vs : Slice Usize) (xs : List Value) (hvs : ValuesRep nodes heap vs xs)
    (hk : OneKind xs) :
    eval.orders.sorted_positions heap d vs ⦃ r =>
      (r.val.map (·.val)).Perm (List.range xs.length) ∧
        (r.val.map (·.val)).Pairwise (SB (notAfter d xs)) ⦄ :=
  sorted_positions_spec heap nodes d vs xs hvs (oneKind_totalOn d xs hk)

/-! ## `merge_sort_thunks` and `sort_thunks` -/

/-- The loop of `merge_sort_thunks`: the thunks at the positions of `order`. -/
theorem merge_sort_loop_spec {R : Nat → Thunk → Prop} (ts : Slice Usize) (ts' : List Thunk)
    (hts : List.Forall₂ R (ts.val.map (·.val)) ts') (n : Usize)
    (order sorted : alloc.vec.Vec Usize) (k : Usize) (hord : order.val.length = n.val)
    (hlt : ∀ x ∈ order.val, x.val < ts.val.length) (hk : k.val ≤ n.val)
    (hs : List.Forall₂ R (sorted.val.map (·.val))
      (((order.val.map (·.val)).take k.val).map (thunkAt ts')))
    (hsl : sorted.val.length = k.val) :
    eval.lists.merge_sort_thunks_loop ts n order sorted k ⦃ r =>
      List.Forall₂ R (r.val.map (·.val)) ((order.val.map (·.val)).map (thunkAt ts')) ⦄ := by
  unfold eval.lists.merge_sort_thunks_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val.length = q.2.val ∧
      List.Forall₂ R (q.1.val.map (·.val)) (((order.val.map (·.val)).take q.2.val).map (thunkAt ts')))
  · rintro ⟨so, j⟩ ⟨hj, hjl, hq⟩
    simp only at hj hjl hq ⊢
    unfold eval.lists.merge_sort_thunks_loop.body
    by_cases hlt' : j < n
    · rw [ite_eq_left hlt']
      have hj' : j.val < n.val := by scalar_tac
      step as ⟨i, hi⟩
      have hix : i.val < ts.val.length := by rw [hi]; exact hlt _ (List.getElem_mem (by omega))
      step as ⟨i1, hi1⟩
      have : so.val.length < Usize.max := by have := n.hBounds; scalar_tac
      step as ⟨so', hso'⟩
      step as ⟨j', hjj'⟩
      obtain ⟨hm, hr⟩ := rep_get hts hix
      refine ⟨by omega, by rw [hso', List.length_append, List.length_singleton]; omega, ?_, by omega⟩
      have htk : (order.val.map (·.val)).take j'.val =
          (order.val.map (·.val)).take j.val ++ [i.val] := by
        rw [hjj', List.take_succ_eq_append_getElem (by simp; omega)]
        simp [hi]
      rw [hso', htk, List.map_append, List.map_append]
      refine List.rel_append hq (.cons ?_ .nil)
      rw [hi1, thunkAt_eq hm]
      exact hr
    · rw [ite_eq_right hlt']
      simp only [spec_ok]
      have : j.val = n.val := by
        have : ¬ j.val < n.val := fun h => hlt' (by scalar_tac)
        omega
      rw [this, ← hord, ← List.length_map (f := fun x : Usize => x.val), List.take_length] at hq
      exact hq
  · exact ⟨hk, hsl, hs⟩

theorem oneKind_take {xs : List Value} (h : OneKind xs) (n : Nat) : OneKind (xs.take n) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, fun x hx => hk x (List.mem_of_mem_take hx)⟩

theorem keyAt_take {xs : List Value} {n i : Nat} (hi : i < n) : keyAt (xs.take n) i = keyAt xs i := by
  simp [keyAt, List.getD_eq_getElem?_getD, hi]

/-- The order uniquely determines the IDs copied by the final pass.
This is stronger than specifying just the values represented by those IDs. -/
def Selected (nodes : List ir.program.Node) (heap : eval.heap.Heap) (d : Bool)
    (ts : Slice Usize) (ts' : List Thunk) (xs : List Value) (r : alloc.vec.Vec Usize) : Prop :=
  List.Forall₂ (ThunkRep nodes heap) (r.val.map (·.val)) (sortThunks d ts' xs) ∧
  ∃ n : Usize, n.val = min ts'.length xs.length ∧ r.val.length = n.val ∧
    ∃ order : alloc.vec.Vec Usize, order.val.map (·.val) = insSort (notAfter d xs) n.val ∧
      eval.lists.merge_sort_thunks_loop ts n order (alloc.vec.Vec.new Usize) 0#usize = ok r

theorem Selected.unique {nodes heap d ts ts' xs r s}
    (a : Selected nodes heap d ts ts' xs r) (b : Selected nodes heap d ts ts' xs s) : r = s := by
  obtain ⟨_,n,n1,_,o,order1,first⟩ := a
  obtain ⟨_,k,n2,_,p,order2,second⟩ := b
  have eq := UScalar.eq_of_val_eq (n1.trans n2.symm)
  subst k
  have same := alloc.vec.Vec.ext o p (rr_ids_inj (order1.trans order2.symm))
  subst p
  exact ok_injective (first.symm.trans second)

/-- `merge_sort_thunks`: for keys of one kind, the thunks in the order of `sortThunks`. -/
theorem merge_sort_thunks_spec (heap : eval.heap.Heap) (nodes : List ir.program.Node) (d : Bool)
    (ts ks : Slice Usize) (ts' : List Thunk) (xs : List Value)
    (hts : List.Forall₂ (ThunkRep nodes heap) (ts.val.map (·.val)) ts')
    (hks : ValuesRep nodes heap ks xs) (hk : OneKind xs)
    (small : ts'.length ≤ limit) (live : c.Live limit prior state) :
    eval.lists.merge_sort_thunks c.limbs c.slots heap d ts ks state ⦃ r =>
      c.Post limit prior (Selected nodes heap d ts ts' xs) r ⦄ := by
  have hlt : ts'.length = ts.val.length := by simpa using hts.length_eq.symm
  have hlk : xs.length = ks.val.length := by simpa using hks.length_eq.symm
  unfold eval.lists.merge_sort_thunks
  obtain ⟨n, hn1, hn2⟩ : ∃ n : Usize, (if Slice.len ts < Slice.len ks then ok (Slice.len ts)
      else ok (Slice.len ks) : Result Usize) = ok n ∧
      n.val = min ts.val.length ks.val.length := by
    by_cases h : Slice.len ts < Slice.len ks
    · refine ⟨Slice.len ts, by rw [ite_eq_left h], ?_⟩
      have : ts.val.length < ks.val.length := by scalar_tac
      simp; omega
    · refine ⟨Slice.len ks, by rw [ite_eq_right h], ?_⟩
      have : ¬ ts.val.length < ks.val.length := fun hh => h (by scalar_tac)
      simp; omega
  simp only [hn1, bind_ok]
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
  have hcond : (0#usize) ≤ n ∧ n ≤ Slice.length ks := by
    constructor
    · scalar_tac
    · have : n.val ≤ ks.val.length := by omega
      scalar_tac
  rw [ite_eq_left hcond, bind_ok]
  set s : Slice Usize := Slice.from (ks.val.slice (0#usize).val n.val) (by scalar_tac) with hsdef
  have hsv : s.val = ks.val.take n.val := by simp [hsdef, Slice.from_val, List.slice]
  have hss : ValuesRep nodes heap s (xs.take n.val) := by
    unfold ValuesRep
    rw [hsv, List.map_take]
    exact List.forall₂_take n.val hks
  have hxl : (xs.take n.val).length = n.val := by simp; omega
  obtain ⟨⟨res,t⟩,check,post⟩ := spec_imp_exists (try_sorted_positions_spec heap nodes d s
    (xs.take n.val) hss (oneKind_totalOn d _ (oneKind_take hk n.val)) (by omega) live)
  simp only [check,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases res with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,SortHost.Post] using post
  | Ok order =>
  obtain ⟨here,hp,hw⟩ := post
  rw [hxl] at hp
  -- the order is that of the fold of `insertStable`
  have htot : TotalOn (notAfter d xs) n.val :=
    totalOn_mono (by omega) (oneKind_totalOn d xs hk)
  have hin := insSort_spec htot n.val le_rfl
  have hlt' : ∀ x ∈ order.val.map (·.val), x < n.val := fun x hx =>
    List.mem_range.mp (hp.mem_iff.mp hx)
  have hw' : (order.val.map (·.val)).Pairwise (SB (notAfter d xs)) := by
    refine hw.imp_of_mem (fun {i j} hi hj h => ?_)
    have hi' := hlt' i hi
    have hj' := hlt' j hj
    simpa [SB, notAfter, keyAt_take hi', keyAt_take hj'] using h
  have heq : order.val.map (·.val) = insSort (notAfter d xs) n.val :=
    sb_unique (hp.trans hin.1.symm) hw' hin.2
  have hsort : sortThunks d ts' xs = (insSort (notAfter d xs) n.val).map (thunkAt ts') := by
    rw [sortThunks_eq]
    congr 2
    omega
  have hol : order.val.length = n.val := by simpa using hp.length_eq
  obtain ⟨⟨r,u⟩,reserve,granted⟩ := spec_imp_exists (SortHost.fresh here n (by omega))
  simp only [reserve,uncurry,bind_ok]
  cases r with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,SortHost.Post] using granted
  | Ok v =>
  obtain ⟨afterReserve,rfl⟩ := granted
  obtain ⟨dst,copy,rep⟩ := spec_imp_exists (merge_sort_loop_spec ts ts' hts n order
    (alloc.vec.Vec.new Usize) 0#usize hol
    (fun x hx => by have := hlt' x.val (List.mem_map_of_mem hx); omega) (by simp)
    (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new]))
  simp only [copy,bind_ok,spec_ok]
  refine ⟨afterReserve,?_,n,by omega,?_,order,heq,copy⟩
  · rwa [hsort,← heq]
  · simpa [hol] using rep.length_eq

/-- Values of an ordered type (`Elem.Ordered`) are of one kind. -/
theorem oneKind_of_ordered {K : Elem} (hK : K.Ordered) {xs : List Value}
    (h : ∀ x ∈ xs, x.OfElem K) : OneKind xs := by
  cases K with
  | number =>
    refine ⟨1, fun x hx => ?_⟩
    have := h x hx
    rcases x with _ | _ | ⟨_, _ | _⟩ | _ | _ | _ | _ | _ <;> simp_all [Value.OfElem, kindOf]
  | measure m =>
    cases m with
    | ratio =>
      refine ⟨2, fun x hx => ?_⟩
      have := h x hx
      rcases x with _ | _ | ⟨_, _ | _⟩ | _ | _ | _ | _ | _ <;> simp_all [Value.OfElem, kindOf]
    | dimension dd =>
      refine ⟨1, fun x hx => ?_⟩
      have := h x hx
      rcases x with _ | _ | ⟨_, _ | _⟩ | _ | _ | _ | _ | _ <;> simp_all [Value.OfElem, kindOf]
  | _ => simp [Elem.Ordered] at hK

/-- `sort_thunks`: for the keys of a typed sort, the thunks in the order of `sortThunks`. -/
theorem try_sort_thunks_spec (heap : eval.heap.Heap) (nodes : List ir.program.Node) (d : Bool)
    (ts ks : Slice Usize) (ts' : List Thunk) (xs : List Value)
    (hts : List.Forall₂ (ThunkRep nodes heap) (ts.val.map (·.val)) ts')
    (hks : ValuesRep nodes heap ks xs) (hk : OneKind xs)
    (small : ts'.length ≤ limit) (live : c.Live limit prior state) :
    eval.lists.try_sort_thunks c.limbs c.slots heap d ts ks state ⦃ r =>
      c.Post limit prior (Selected nodes heap d ts ts' xs) r ⦄ := by
  unfold eval.lists.try_sort_thunks
  step with of_one_kind_spec heap nodes ks xs hks as ⟨b, hb⟩
  have hbt : b = true := hb.mpr hk
  subst hbt
  rw [massert, ite_eq_left rfl, bind_ok]
  exact merge_sort_thunks_spec heap nodes d ts ks ts' xs hts hks hk small live

/-- `sort_thunks`: for the keys of a typed sort, the thunks in the order of `sortThunks`. -/
theorem sort_thunks_spec (heap : eval.heap.Heap) (nodes : List ir.program.Node) (d : Bool)
    (ts ks : Slice Usize) (ts' : List Thunk) (xs : List Value)
    (hts : List.Forall₂ (ThunkRep nodes heap) (ts.val.map (·.val)) ts')
    (hks : ValuesRep nodes heap ks xs) (hk : OneKind xs) :
    eval.lists.sort_thunks heap d ts ks ⦃ r =>
      List.Forall₂ (ThunkRep nodes heap) (r.val.map (·.val)) (sortThunks d ts' xs) ⦄ := by
  obtain ⟨r,run,spec⟩ := SortHost.result (try_sort_thunks_spec heap nodes d ts ks ts' xs hts hks hk
    le_rfl (SortHost.begin_call (c := SortHost.direct) (prior := []) (s := ()) trivial))
  unfold eval.lists.sort_thunks
  simp only [SortHost.direct] at run
  simp only [run,uncurry,bind_ok,spec_ok]
  exact spec.1

end Lemma.Link.Merge
