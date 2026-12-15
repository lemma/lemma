module
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Specification.Ir.Query
public import Specification.Ir.Hnf

/-! The Hermite normal form of integer vectors and the membership of a vector in their integer
span (`engine/src/core/eval/query/hnf.rs`, `hnf`, `member`): what the model of `Specification/Ir/Hnf.lean`
decides: the rows of the form span what the vectors span
(`hnf_span`), they are in echelon form with positive pivots (`hnf_echelon`), `member` decides the
integer span (`member_iff`), and with it whether an amount of a dimension may be supplied that names
a unit under a list (`nameable_iff`, the shaped amounts of `Ctx.Consults`).

A row is a list of integers; its first `n` entries are a vector of `Fin n → ℤ` (`vec`), an entry
past the end of the list being 0. The Rust takes rows of `n` entries and panics otherwise. -/

@[expose] public section

namespace Lemma.Ir.Hnf

/-! ## Vectors -/

/-- The vector of the first `n` entries of a row. -/
def vec (n : Nat) (r : List Int) : Fin n → ℤ := fun i => entry r i

/-- The vectors of a list of rows, as a set. -/
def rowSet (n : Nat) (L : List (List Int)) : Set (Fin n → ℤ) := {v | ∃ r ∈ L, vec n r = v}

theorem vec_minusMultiple (n : Nat) (a : List Int) (q : Int) (b : List Int) :
    vec n (minusMultiple n a q b) = vec n a - q • vec n b := by
  funext i
  simp [vec, entry_minusMultiple, i.isLt]

theorem vec_negated (n : Nat) (a : List Int) : vec n (negated n a) = -vec n a := by
  funext i
  simp [vec, negated, entry_map_range, i.isLt]

theorem vec_copied (n : Nat) (a : List Int) : vec n (copied n a) = vec n a := by
  funext i
  simp [vec, copied, entry_map_range, i.isLt]

theorem vec_zeros (n : Nat) : vec n (zeros n) = 0 := by
  funext i
  show entry (zeros n) i = 0
  rw [zeros, entry_map_range]
  simp

theorem rowSet_nil (n : Nat) : rowSet n [] = ∅ := by
  ext v; simp [rowSet]

theorem rowSet_cons (n : Nat) (r : List Int) (L : List (List Int)) :
    rowSet n (r :: L) = insert (vec n r) (rowSet n L) := by
  ext v; simp [rowSet, eq_comm]

theorem rowSet_append (n : Nat) (L M : List (List Int)) :
    rowSet n (L ++ M) = rowSet n L ∪ rowSet n M := by
  ext v; simp [rowSet, or_and_right, exists_or]

theorem range_get_eq_rowSet (n : Nat) (L : List (List Int)) :
    Set.range (fun i : Fin L.length => vec n L[i]) = rowSet n L := by
  ext v
  simp only [Set.mem_range, rowSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨L[i], List.getElem_mem _, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact ⟨⟨i, hi⟩, rfl⟩

/-- Two sets span the same when each lies in the span of the other. -/
theorem span_eq_of_mem {s t : Set (Fin n → ℤ)}
    (h1 : ∀ v ∈ s, v ∈ Submodule.span ℤ t) (h2 : ∀ v ∈ t, v ∈ Submodule.span ℤ s) :
    Submodule.span ℤ s = Submodule.span ℤ t :=
  le_antisymm (Submodule.span_le.2 h1) (Submodule.span_le.2 h2)

/-- A row operation of Euclid keeps the span. -/
theorem span_euclid_step (n : Nat) (a b : Fin n → ℤ) (q : ℤ) (T : Set (Fin n → ℤ)) :
    Submodule.span ℤ (insert b (insert (a - q • b) T)) =
      Submodule.span ℤ (insert a (insert b T)) := by
  apply span_eq_of_mem
  · intro v hv
    rcases hv with rfl | rfl | hv
    · exact Submodule.subset_span (by simp)
    · exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · exact Submodule.subset_span (by simp [hv])
  · intro v hv
    rcases hv with rfl | rfl | hv
    · have h : v = (v - q • b) + q • b := by abel
      rw [h]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp [hv])

/-! ## Euclid -/

/-- What Euclid gives: the same span, the second row zero at the column, the first not zero there
when the second was not, and every property of rows that `minusMultiple` keeps. -/
theorem euclid_spec (n col : Nat) (P : List Int → Prop)
    (hP : ∀ a q b, P a → P b → P (minusMultiple n a q b)) :
    ∀ (k : Nat) (a b : List Int), (entry b col).natAbs = k → P a → P b →
      (∀ T : Set (Fin n → ℤ), Submodule.span ℤ
          (insert (vec n (euclid n col a b).1) (insert (vec n (euclid n col a b).2) T)) =
        Submodule.span ℤ (insert (vec n a) (insert (vec n b) T))) ∧
      entry (euclid n col a b).2 col = 0 ∧
      (entry b col ≠ 0 → entry (euclid n col a b).1 col ≠ 0) ∧
      (entry b col = 0 → euclid n col a b = (a, b)) ∧
      P (euclid n col a b).1 ∧ P (euclid n col a b).2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a b hk ha hb
    by_cases h0 : entry b col = 0
    · have he : euclid n col a b = (a, b) := by rw [euclid, ite_eq_left h0]
      rw [he]
      exact ⟨fun T => rfl, h0, fun h => absurd h0 h, fun _ => rfl, ha, hb⟩
    · have he : euclid n col a b =
          euclid n col b (minusMultiple n a (entry a col / entry b col) b) := by
        rw [euclid, ite_eq_right h0]
      rw [he]
      have hlt := natAbs_remainder_lt n col a b h0
      obtain ⟨hs, hz, -, -, hpa, hpb⟩ := ih _ (hk ▸ hlt) b _ rfl hb (hP _ _ _ ha hb)
      refine ⟨fun T => ?_, hz, fun _ => ?_, fun h => absurd h h0, hpa, hpb⟩
      · rw [hs, vec_minusMultiple, span_euclid_step]
      · obtain ⟨-, -, hne, hid, -, -⟩ := ih _ (hk ▸ hlt) b
          (minusMultiple n a (entry a col / entry b col) b) rfl hb (hP _ _ _ ha hb)
        by_cases hr : entry (minusMultiple n a (entry a col / entry b col) b) col = 0
        · rw [hid hr]; exact h0
        · exact hne hr

/-! ## The loop of a column -/

/-- A row is zero before a column. -/
def ZeroBefore (k : Nat) (r : List Int) : Prop := ∀ i < k, entry r i = 0

theorem zeroBefore_minusMultiple {n k : Nat} {a b : List Int} (q : Int) (ha : ZeroBefore k a)
    (hb : ZeroBefore k b) : ZeroBefore k (minusMultiple n a q b) := by
  intro i hi
  rw [entry_minusMultiple, ha i hi, hb i hi]
  simp

theorem zeroBefore_negated {n k : Nat} {a : List Int} (ha : ZeroBefore k a) :
    ZeroBefore k (negated n a) := by
  intro i hi
  rw [negated, entry_map_range, ha i hi]
  simp

theorem zeroBefore_zeros (n k : Nat) : ZeroBefore k (zeros n) := by
  intro i _
  rw [zeros, entry_map_range]
  simp

theorem rowSet_congr (n : Nat) {L M : List (List Int)} (h : ∀ r, r ∈ L ↔ r ∈ M) :
    rowSet n L = rowSet n M := by
  ext v
  simp only [rowSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨r, hr, e⟩ => ⟨r, (h r).1 hr, e⟩, fun ⟨r, hr, e⟩ => ⟨r, (h r).2 hr, e⟩⟩

theorem rowSet_middle (n : Nat) (a : List Int) (L M : List (List Int)) :
    rowSet n (L ++ a :: M) = insert (vec n a) (rowSet n (L ++ M)) := by
  rw [← rowSet_cons]
  exact rowSet_congr n fun _ => List.perm_middle.mem_iff

theorem span_rowSet_cons_zero (n : Nat) (r : List Int) (L : List (List Int)) (h : vec n r = 0) :
    Submodule.span ℤ (rowSet n (r :: L)) = Submodule.span ℤ (rowSet n L) := by
  rw [rowSet_cons, h, Submodule.span_insert_zero]

/-- What the loop of a column gives: the same span, the gathered row zero before the column and
either zero or not zero at the column, the other rows zero before the column and at it. -/
theorem gather_spec (n col : Nat) :
    ∀ (ys : List (List Int)) (acc : List Int) (others : List (List Int)),
      ZeroBefore col acc → (vec n acc = 0 ∨ entry acc col ≠ 0) →
      (∀ r ∈ others, ZeroBefore col r ∧ entry r col = 0) → (∀ y ∈ ys, ZeroBefore col y) →
      (∀ T : List (List Int),
          Submodule.span ℤ (rowSet n ((gather n col acc others ys).1 ::
            ((gather n col acc others ys).2 ++ T))) =
          Submodule.span ℤ (rowSet n (acc :: (others ++ ys ++ T)))) ∧
      ZeroBefore col (gather n col acc others ys).1 ∧
      (vec n (gather n col acc others ys).1 = 0 ∨ entry (gather n col acc others ys).1 col ≠ 0) ∧
      (∀ r ∈ (gather n col acc others ys).2, ZeroBefore col r ∧ entry r col = 0) := by
  intro ys
  induction ys with
  | nil =>
    intro acc others ha hv ho _
    refine ⟨fun T => ?_, ha, hv, ho⟩
    simp [gather]
  | cons y ys ih =>
    intro acc others ha hv ho hy
    obtain ⟨hs, hz, hne, hid, hp1, hp2⟩ :=
      euclid_spec n col (ZeroBefore col) (fun _ q _ h1 h2 => zeroBefore_minusMultiple q h1 h2)
        _ acc y rfl ha (hy y (by simp))
    have hv' : vec n (euclid n col acc y).1 = 0 ∨ entry (euclid n col acc y).1 col ≠ 0 := by
      by_cases h : entry y col = 0
      · rw [hid h]; exact hv
      · exact Or.inr (hne h)
    have ho' : ∀ r ∈ others ++ [(euclid n col acc y).2], ZeroBefore col r ∧ entry r col = 0 := by
      intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact ho r hr
      · rw [List.mem_singleton.1 hr]; exact ⟨hp2, hz⟩
    obtain ⟨hs', hz', hv'', ho''⟩ :=
      ih _ _ hp1 hv' ho' (fun y' hy' => hy y' (by simp [hy']))
    refine ⟨fun T => ?_, hz', hv'', ho''⟩
    simp only [gather]
    rw [hs' T]
    have e1 : rowSet n ((euclid n col acc y).1 :: (others ++ [(euclid n col acc y).2] ++ ys ++ T)) =
        insert (vec n (euclid n col acc y).1) (insert (vec n (euclid n col acc y).2)
          (rowSet n (others ++ ys ++ T))) := by
      simp only [rowSet_cons, List.append_assoc, List.cons_append, List.nil_append,
        rowSet_middle]
    have e2 : rowSet n (acc :: (others ++ y :: ys ++ T)) =
        insert (vec n acc) (insert (vec n y) (rowSet n (others ++ ys ++ T))) := by
      simp only [rowSet_cons, List.append_assoc, List.cons_append, rowSet_middle]
    rw [e1, e2, hs]

/-! ## Reducing by the pivots -/

/-- An element of the span of vectors that are zero at a coordinate is zero there. -/
theorem span_vanish {n : Nat} {S : Set (Fin n → ℤ)} (j : Fin n) (h : ∀ v ∈ S, v j = 0) :
    ∀ z ∈ Submodule.span ℤ S, z j = 0 := by
  intro z hz
  have hle : Submodule.span ℤ S ≤ LinearMap.ker (LinearMap.proj j : (Fin n → ℤ) →ₗ[ℤ] ℤ) :=
    Submodule.span_le.2 fun v hv => by simpa using h v hv
  simpa using hle hz

/-- `reduces` decides the span of the rows of pivots in increasing columns, each not zero at its
column and zero before it. -/
theorem reduces_iff (n : Nat) :
    ∀ (L : List Pivot), L.Pairwise (fun p q => p.column < q.column) →
      (∀ p ∈ L, p.column < n ∧ entry p.row p.column ≠ 0 ∧ ZeroBefore p.column p.row) →
      ∀ y : List Int,
        (reduces n L y = true ↔ vec n y ∈ Submodule.span ℤ (rowSet n (L.map Pivot.row))) := by
  intro L
  induction L with
  | nil =>
    intro _ _ y
    simp only [reduces, List.map_nil, rowSet_nil, Submodule.span_empty, Submodule.mem_bot,
      List.all_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · intro h; funext i; exact h i i.isLt
    · intro h i hi; exact congrFun h ⟨i, hi⟩
  | cons p ps ih =>
    intro hpw hL y
    obtain ⟨hc, hr, -⟩ := hL p (by simp)
    have hpw' := List.pairwise_cons.1 hpw
    have ih' := ih hpw'.2 (fun q hq => hL q (by simp [hq]))
    have hvan : ∀ z ∈ Submodule.span ℤ (rowSet n (ps.map Pivot.row)), z ⟨p.column, hc⟩ = 0 := by
      apply span_vanish
      intro v hv
      obtain ⟨r, hr', rfl⟩ := hv
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr'
      exact (hL q (by simp [hq])).2.2 _ (hpw'.1 q hq)
    rw [List.map_cons, rowSet_cons, Submodule.mem_span_insert]
    by_cases hd : entry y p.column % entry p.row p.column = 0
    · simp only [reduces, hd, ite_true, ih', vec_minusMultiple]
      constructor
      · intro h
        exact ⟨entry y p.column / entry p.row p.column, _, h, by abel⟩
      · rintro ⟨a, z, hz, hy⟩
        have hyc : entry y p.column = a * entry p.row p.column := by
          have := congrFun hy ⟨p.column, hc⟩
          simpa [vec, hvan z hz] using this
        have hq : entry y p.column / entry p.row p.column = a := by
          rw [hyc, Int.mul_ediv_cancel _ hr]
        rw [hq, hy]
        simpa using hz
    · simp only [reduces, hd, ite_false, Bool.false_eq_true, false_iff]
      rintro ⟨a, z, hz, hy⟩
      apply hd
      have hyc : entry y p.column = a * entry p.row p.column := by
        have := congrFun hy ⟨p.column, hc⟩
        simpa [vec, hvan z hz] using this
      rw [hyc]
      simp

/-! ## The form -/

theorem span_insert_neg {n : Nat} (v : Fin n → ℤ) (S : Set (Fin n → ℤ)) :
    Submodule.span ℤ (insert (-v) S) = Submodule.span ℤ (insert v S) := by
  apply span_eq_of_mem
  · intro w hw
    rcases hw with rfl | hw
    · exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
    · exact Submodule.subset_span (by simp [hw])
  · intro w hw
    rcases hw with rfl | hw
    · have h : w = -(-w) := by simp
      rw [h]
      exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
    · exact Submodule.subset_span (by simp [hw])

/-- Taking multiples of a vector of the set from other rows keeps the span. -/
theorem span_reduce_rows {n : Nat} (v : Fin n → ℤ) (f : List Int → List Int)
    (hf : ∀ d, ∃ q : ℤ, vec n (f d) = vec n d - q • v) (D M : List (List Int)) :
    Submodule.span ℤ (insert v (rowSet n (D.map f ++ M))) =
      Submodule.span ℤ (insert v (rowSet n (D ++ M))) := by
  have hv : ∀ {S : Set (Fin n → ℤ)}, v ∈ Submodule.span ℤ (insert v S) :=
    Submodule.subset_span (by simp)
  have hin : ∀ {S : Set (Fin n → ℤ)} {w}, w ∈ S → w ∈ Submodule.span ℤ (insert v S) :=
    fun hw => Submodule.subset_span (Set.mem_insert_of_mem _ hw)
  apply span_eq_of_mem
  · intro w hw
    rcases hw with rfl | ⟨r, hr, rfl⟩
    · exact hv
    · rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hr
        obtain ⟨q, hq⟩ := hf d
        rw [hq]
        exact Submodule.sub_mem _ (hin ⟨d, List.mem_append_left _ hd, rfl⟩)
          (Submodule.smul_mem _ _ hv)
      · exact hin ⟨r, List.mem_append_right _ hr, rfl⟩
  · intro w hw
    rcases hw with rfl | ⟨r, hr, rfl⟩
    · exact hv
    · rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨q, hq⟩ := hf r
        have h : vec n r = vec n (f r) + q • v := by rw [hq]; abel
        rw [h]
        exact Submodule.add_mem _
          (hin ⟨f r, List.mem_append_left _ (List.mem_map_of_mem hr), rfl⟩)
          (Submodule.smul_mem _ _ hv)
      · exact hin ⟨r, List.mem_append_right _ hr, rfl⟩

theorem span_drop_zero_rows (n : Nat) (D R : List (List Int)) (h : ∀ r ∈ R, vec n r = 0) :
    Submodule.span ℤ (rowSet n (D ++ R)) = Submodule.span ℤ (rowSet n D) := by
  apply span_eq_of_mem
  · rintro w ⟨r, hr, rfl⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact Submodule.subset_span ⟨r, hr, rfl⟩
    · rw [h r hr]; exact Submodule.zero_mem _
  · rintro w ⟨r, hr, rfl⟩
    exact Submodule.subset_span ⟨r, List.mem_append_left _ hr, rfl⟩

theorem span_append_comm (n : Nat) (L M : List (List Int)) :
    Submodule.span ℤ (rowSet n (L ++ M)) = Submodule.span ℤ (rowSet n (M ++ L)) := by
  rw [rowSet_congr n fun _ => List.perm_append_comm.mem_iff]

/-- The pivots found before a column: in increasing columns, each before the column, above zero
at its column and zero before it. -/
def Found (col : Nat) (done : List Pivot) : Prop :=
  done.Pairwise (fun p q => p.column < q.column) ∧
    ∀ p ∈ done, p.column < col ∧ 0 < entry p.row p.column ∧ ZeroBefore p.column p.row

/-- One pass of the column loop keeps the span, finds the pivots before the next column, and leaves
the other rows zero before it. -/
theorem column_spec (n col : Nat) (hc : col < n) (done : List Pivot) (rest : List (List Int))
    (hd : Found col done) (hr : ∀ r ∈ rest, ZeroBefore col r) :
    Submodule.span ℤ (rowSet n ((column n col done rest).1.map Pivot.row ++
        (column n col done rest).2)) =
      Submodule.span ℤ (rowSet n (done.map Pivot.row ++ rest)) ∧
    Found (col + 1) (column n col done rest).1 ∧
    ∀ r ∈ (column n col done rest).2, ZeroBefore (col + 1) r := by
  obtain ⟨hs, hz, hv, ho⟩ := gather_spec n col rest (zeros n) [] (zeroBefore_zeros n col)
    (Or.inl (vec_zeros n)) (by simp) hr
  have hs' := hs (done.map Pivot.row)
  rw [span_rowSet_cons_zero n _ _ (vec_zeros n), List.nil_append] at hs'
  have ho' : ∀ r ∈ (gather n col (zeros n) [] rest).2, ZeroBefore (col + 1) r := by
    intro r hr' i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact (ho r hr').1 i hi
    · exact (ho r hr').2
  unfold column
  generalize gather n col (zeros n) [] rest = g at *
  obtain ⟨acc, others⟩ := g
  simp only at hs' hz hv ho ho' ⊢
  by_cases h0 : entry acc col = 0
  · rw [ite_eq_left h0]
    have hacc : vec n acc = 0 := hv.resolve_right (by simp [h0])
    refine ⟨?_, ?_, ho'⟩
    · rw [span_append_comm, ← span_rowSet_cons_zero n acc _ hacc, hs', span_append_comm]
    · exact ⟨hd.1, fun p hp => ⟨Nat.lt_succ_of_lt (hd.2 p hp).1, (hd.2 p hp).2⟩⟩
  · rw [ite_eq_right h0]
    simp only
    generalize hrow : (if entry acc col < 0 then negated n acc else acc) = row
    have hrow1 : 0 < entry row col ∧ ZeroBefore col row ∧
        ∀ S, Submodule.span ℤ (insert (vec n row) S) = Submodule.span ℤ (insert (vec n acc) S) := by
      rw [← hrow]
      by_cases hn : entry acc col < 0
      · rw [ite_eq_left hn]
        refine ⟨?_, zeroBefore_negated hz, fun S => by rw [vec_negated, span_insert_neg]⟩
        rw [negated, entry_map_range, ite_eq_left hc]
        omega
      · rw [ite_eq_right hn]
        exact ⟨by omega, hz, fun S => rfl⟩
    obtain ⟨hpos, hzr, hspan⟩ := hrow1
    have hmap : (reducedAbove n col done row).map Pivot.row =
        (done.map Pivot.row).map fun r => minusMultiple n r (entry r col / entry row col) row := by
      simp [reducedAbove, List.map_map, Function.comp_def]
    refine ⟨?_, ⟨?_, ?_⟩, ho'⟩
    · rw [List.map_append, hmap, List.map_singleton, List.append_assoc, List.singleton_append,
        rowSet_middle, span_reduce_rows (vec n row) _
          (fun d => ⟨_, vec_minusMultiple n d _ row⟩), hspan, ← rowSet_cons,
        span_append_comm, ← List.cons_append, span_append_comm]
      rw [rowSet_middle, ← rowSet_cons, hs']
    · rw [List.pairwise_append]
      refine ⟨?_, by simp, ?_⟩
      · simp only [reducedAbove, List.pairwise_map]
        exact hd.1
      · intro a ha b hb
        rw [List.mem_singleton.1 hb]
        obtain ⟨d, hdd, rfl⟩ := List.mem_map.1 ha
        exact (hd.2 d hdd).1
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨d, hdd, rfl⟩ := List.mem_map.1 hp
        obtain ⟨h1, h2, h3⟩ := hd.2 d hdd
        have hzd : ZeroBefore d.column row := fun i hi => hzr i (Nat.lt_trans hi h1)
        refine ⟨Nat.lt_succ_of_lt h1, ?_, zeroBefore_minusMultiple _ h3 hzd⟩
        simp only
        rw [entry_minusMultiple, ite_eq_left (Nat.lt_trans h1 hc), hzr _ h1]
        simpa using h2
      · rw [List.mem_singleton.1 hp]
        exact ⟨Nat.lt_succ_self col, hpos, hzr⟩

theorem columns_succ (n col : Nat) (done : List Pivot) (rest : List (List Int)) (h : col < n) :
    columns n col done rest =
      columns n (col + 1) (column n col done rest).1 (column n col done rest).2 := by
  rw [columns, ite_eq_left h]

theorem columns_stop (n col : Nat) (done : List Pivot) (rest : List (List Int)) (h : ¬ col < n) :
    columns n col done rest = done := by
  rw [columns, ite_eq_right h]

/-- The column loop keeps the span, and finds the pivots of every column. -/
theorem columns_spec (n : Nat) :
    ∀ (k col : Nat) (done : List Pivot) (rest : List (List Int)), n - col = k → col ≤ n →
      Found col done → (∀ r ∈ rest, ZeroBefore col r) →
      Submodule.span ℤ (rowSet n ((columns n col done rest).map Pivot.row)) =
        Submodule.span ℤ (rowSet n (done.map Pivot.row ++ rest)) ∧
      Found n (columns n col done rest) := by
  intro k
  induction k with
  | zero =>
    intro col done rest hk hle hd hr
    have hcn : col = n := by omega
    subst hcn
    rw [columns_stop _ _ _ _ (Nat.lt_irrefl _)]
    refine ⟨?_, hd⟩
    rw [span_drop_zero_rows]
    intro r hr'
    funext i
    exact hr r hr' i i.isLt
  | succ k ih =>
    intro col done rest hk hle hd hr
    have hc : col < n := by omega
    obtain ⟨hs, hd', hr'⟩ := column_spec n col hc done rest hd hr
    rw [columns_succ _ _ _ _ hc, ← hs]
    exact ih (col + 1) _ _ (by omega) hc hd' hr'

theorem range_pivots_eq_rowSet (n : Nat) (L : List Pivot) :
    Set.range (fun i : Fin L.length => vec n L[i].row) = rowSet n (L.map Pivot.row) := by
  ext v
  simp only [Set.mem_range, rowSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨L[i].row, List.mem_map_of_mem (List.getElem_mem _), rfl⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ⟨⟨i, hi⟩, rfl⟩

/-- The rows of the Hermite normal form span what the vectors span. -/
theorem hnf_span (n : Nat) (vs : List (List Int)) :
    Submodule.span ℤ (Set.range fun i : Fin (hnf n vs).length => vec n (hnf n vs)[i].row) =
      Submodule.span ℤ (Set.range fun i : Fin vs.length => vec n vs[i]) := by
  rw [range_pivots_eq_rowSet, range_get_eq_rowSet, hnf,
    (columns_spec n _ 0 [] vs rfl (Nat.zero_le n) ⟨List.Pairwise.nil, by simp⟩
      (fun _ _ i hi => absurd hi (Nat.not_lt_zero i))).1]
  simp

/-- The Hermite normal form is in echelon form: its pivots are in increasing columns, each below
the width, above zero at its column and zero before it. -/
theorem hnf_echelon (n : Nat) (vs : List (List Int)) :
    (hnf n vs).Pairwise (fun p q => p.column < q.column) ∧
      ∀ p ∈ hnf n vs, p.column < n ∧ 0 < entry p.row p.column ∧
        ∀ i < p.column, entry p.row i = 0 :=
  (columns_spec n _ 0 [] vs rfl (Nat.zero_le n) ⟨List.Pairwise.nil, by simp⟩
    (fun _ _ i hi => absurd hi (Nat.not_lt_zero i))).2

/-- `member` decides the integer span. -/
theorem member_iff (vs : List (List Int)) (x : List Int) :
    member vs x = true ↔
      vec x.length x ∈ Submodule.span ℤ (Set.range fun i : Fin vs.length => vec x.length vs[i]) := by
  obtain ⟨hpw, hp⟩ := hnf_echelon x.length vs
  rw [member, reduces_iff x.length (hnf x.length vs) hpw
      (fun p h => ⟨(hp p h).1, ne_of_gt (hp p h).2.1, (hp p h).2.2⟩),
    vec_copied, ← range_pivots_eq_rowSet, hnf_span]

/-! ## Nameable dimensions -/

theorem member_iff_width (vs : List (List Int)) (x : List Int) (n : Nat) (hn : x.length = n) :
    member vs x = true ↔
      vec n x ∈ Submodule.span ℤ (Set.range fun i : Fin vs.length => vec n vs[i]) := by
  subst hn
  exact member_iff vs x

/-- The entries of a dimension at the measures of a list, as a vector. -/
noncomputable def dense (axes : List Nat) : Dimension →ₗ[ℤ] (Fin axes.length → ℤ) :=
  LinearMap.pi fun i => Finsupp.lapply axes[i]

theorem dense_apply (axes : List Nat) (v : Dimension) (i : Fin axes.length) :
    dense axes v i = v axes[i] := rfl

theorem vec_axes (axes : List Nat) (v : Dimension) :
    vec axes.length (axes.map fun i => v i) = dense axes v := by
  funext i
  simp [vec, entry, dense_apply, List.getD_eq_getElem?_getD]

/-- A unit that an amount supplied for the member `l` of the definition `d` may name
(`Shape.amount`, `hu`): the unit `u` of the measure `m` of the table of the instance at the path
`p`, of a rank lower than the member. -/
def Nameable (c : Ctx) (d l : Nat) (p : Key) (m u : Nat) : Prop :=
  ∃ dd e, c.evidence.site p = some dd ∧ (c.prog.definitions[dd]?).bind (·.size m u) = some e ∧
    c.evidence.unit dd m u < c.evidence.member d l

theorem fits_one : Fits 1 := by
  have h : 1 < 2 ^ bits := Nat.one_lt_two_pow (by simp [bits])
  exact ⟨by simpa using h, by simpa using h⟩

/-- The shaped amounts of `Ctx.Consults`: an amount of the dimension `dim` that has the shape of
the member `l` of the definition `d` and names a row of the list at `κ` exists iff `dim` is in
the integer span of the dimensions of the measures `ms` of the units that such an amount may name
(decided by `member` on their entries at the measures `axes`), and some unit that it may name is at
a path through a row of the list at `κ`. The exponent of a factor may be 0, so the unit under `κ`
need not count towards `dim`. -/
theorem nameable_iff (c : Ctx) (d l : Nat) (dim : Dimension) (κ : Key) (ms axes : List Nat)
    (hms : ∀ m, m ∈ ms ↔ ∃ p u, Nameable c d l p m u)
    (hax : ∀ i, (dim i ≠ 0 ∨ ∃ m ∈ ms, c.prog.dim m i ≠ 0) → i ∈ axes) :
    (∃ n fs, Shape c d l (.elem (.measure (.dimension dim))) (.amount n fs) ∧
        ReqVal.RowKey (.amount n fs) κ) ↔
      member (ms.map fun m => axes.map fun i => c.prog.dim m i) (axes.map fun i => dim i) = true ∧
      ∃ p m u, Nameable c d l p m u ∧
        ∃ q l' j rest, p = q ++ [.label l', .position j] ++ rest ∧ κ = q ++ [.label l'] := by
  rw [member_iff_width _ _ axes.length (by simp), range_get_eq_rowSet, vec_axes]
  have hrow : ∀ m ∈ ms, dense axes (c.prog.dim m) ∈
      rowSet axes.length (ms.map fun m => axes.map fun i => c.prog.dim m i) := by
    intro m hm
    exact ⟨_, List.mem_map_of_mem hm, vec_axes axes _⟩
  constructor
  · rintro ⟨n, fs, hsh, hk⟩
    cases hsh with
    | amount h hf hu hd =>
      cases hk with
      | amount hf' hq =>
        refine ⟨?_, ⟨_, _, _, hu _ hf', _, _, _, _, hq, rfl⟩⟩
        rw [← hd, Program.factorsDim]
        clear hd hf' hq hf
        induction fs with
        | nil => simp
        | cons f fs ih =>
          rw [List.map_cons, List.sum_cons, map_add, map_smul]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
            (ih fun g hg => hu g (by simp [hg]))
          obtain ⟨dd, e, h1, h2, h3⟩ := hu f (by simp)
          exact hrow _ ((hms _).2 ⟨_, _, dd, e, h1, h2, h3⟩)
  · rintro ⟨hmem, p0, m0, u0, hn0, q, l', j, rest, hp0, rfl⟩
    rw [← range_get_eq_rowSet, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨cf, hcf⟩ := hmem
    have hlen : (ms.map fun m => axes.map fun i => c.prog.dim m i).length = ms.length := by simp
    let mOf : Fin (ms.map fun m => axes.map fun i => c.prog.dim m i).length → Nat :=
      fun i => ms[i.val]'(hlen ▸ i.isLt)
    have hmOf : ∀ i, mOf i ∈ ms := fun i => List.getElem_mem _
    choose pOf uOf hOf using fun i => (hms (mOf i)).1 (hmOf i)
    let w : Dimension := ∑ i, cf i • c.prog.dim (mOf i)
    have hw : w = dim := by
      have hdw : dense axes w = dense axes dim := by
        rw [← hcf, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, ← vec_axes]
        congr 2
        simp [mOf]
      ext j'
      by_cases hj : j' ∈ axes
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
        exact congrFun hdw ⟨k, hk⟩
      · have hd0 : dim j' = 0 := by
          by_contra hne
          exact hj (hax _ (Or.inl hne))
        rw [hd0]
        simp only [w]
        rw [Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Finsupp.smul_apply, smul_eq_mul]
        have h0 : c.prog.dim (mOf i) j' = 0 := by
          by_contra hne
          exact hj (hax _ (Or.inr ⟨_, hmOf i, hne⟩))
        rw [h0, mul_zero]
    let fs : List (Key × Nat × Nat × Int) :=
      List.ofFn (fun i => (pOf i, mOf i, uOf i, cf i)) ++ [(p0, m0, u0, 0)]
    refine ⟨1, fs, Shape.amount fits_one (by simp [fs]) ?_ ?_,
      ReqVal.RowKey.amount (f := (p0, m0, u0, 0)) (by simp [fs]) hp0⟩
    · intro f hf
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
        exact hOf i
      · rw [List.mem_singleton.1 hf]
        exact hn0
    · rw [Program.factorsDim, ← hw]
      simp only [fs, List.map_append, List.map_ofFn, List.sum_append, List.sum_ofFn, w,
        Function.comp_def, List.map_singleton, List.sum_singleton, zero_smul, add_zero]

/-! ## The vectors of `nameable_units` -/

/-- The measures of the units of `nameable_units` are those of the units that an amount of the
shape of the member may name: the premise `ms` of `nameable_iff`. -/
theorem mem_unitMeasures (c : Ctx) (d l x : Nat) :
    x ∈ unitMeasures c.prog c.ann d l ↔ ∃ p u, Nameable c d l p x u := by
  simp only [unitMeasures, nameableUnits, List.mem_map, List.mem_eraseDups, List.mem_filter,
    List.mem_flatMap, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨dd, m, u⟩, ⟨⟨dd', hdd, hin⟩, hun, hrank⟩, rfl⟩
    by_cases hs : SiteDef c.prog c.ann dd'
    · rw [ite_eq_left hs] at hin
      unfold tableUnits at hin
      split at hin
      · simp only [List.mem_flatMap, List.mem_map] at hin
        obtain ⟨t, -, r, -, he⟩ := hin
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, -, -⟩ := he
        obtain ⟨p, hp⟩ := hs
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hun
        exact ⟨p, u, dd', e, hp, he, hrank⟩
      · simp at hin
    · rw [ite_eq_right hs] at hin
      simp at hin
  · rintro ⟨p, u, dd, e, hp, he, hrank⟩
    obtain ⟨D, hD, hsz⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨t, ht, hrow⟩ := Option.bind_eq_some_iff.mp hsz
    obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.mp hrow
    have htm := List.find?_some ht
    have hrn := List.find?_some hr
    simp only [decide_eq_true_eq] at htm hrn
    refine ⟨(dd, x, u), ⟨⟨dd, (List.getElem?_eq_some_iff.mp hD).1, ?_⟩, ?_, hrank⟩, rfl⟩
    · rw [ite_eq_left ⟨p, hp⟩]
      unfold tableUnits
      rw [hD]
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨t, List.mem_of_find?_eq_some ht, r, List.mem_of_find?_eq_some hr, by rw [htm, hrn]⟩
    · exact Option.isSome_iff_exists.mpr ⟨e, he⟩

/-- The columns of `nameable_units` hold every measure of the dimension of the member and of the
dimensions of the measures of the units: the premise `axes` of `nameable_iff`. -/
theorem unitAxes_cover (P : Program) (A : Annotations) (d l : Nat) (dim : Dimension) (i : Nat)
    (h : dim i ≠ 0 ∨ ∃ x ∈ unitMeasures P A d l, P.dim x i ≠ 0) : i ∈ unitAxes P A d l dim := by
  simp only [unitAxes, dimAxes, List.mem_eraseDups, List.mem_append, List.mem_flatMap,
    Finset.mem_sort, Finsupp.mem_support_iff]
  rcases h with h | ⟨x, hx, h⟩
  · exact Or.inr h
  · exact Or.inl ⟨x, hx, h⟩

/-- `nameable_iff` for the vectors of `nameable_units`. -/
theorem nameable_iff_units (c : Ctx) (d l : Nat) (dim : Dimension) (κ : Key) :
    (∃ n fs, Shape c d l (.elem (.measure (.dimension dim))) (.amount n fs) ∧
        ReqVal.RowKey (.amount n fs) κ) ↔
      member (unitVectors c.prog c.ann d l dim) (unitTarget c.prog c.ann d l dim) = true ∧
      ∃ p m u, Nameable c d l p m u ∧
        ∃ q l' j rest, p = q ++ [.label l', .position j] ++ rest ∧ κ = q ++ [.label l'] :=
  nameable_iff c d l dim κ _ _ (mem_unitMeasures c d l) (unitAxes_cover c.prog c.ann d l dim)

end Lemma.Ir.Hnf
