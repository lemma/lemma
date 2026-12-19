module

public import Proofs.Query.SizeBase
public import Proofs.Query.RustWorldGlobalUnits
public import Specification.Link.Works

/-! The room that the integers of the Hermite normal form need (`Hnf.memberBits`), and what
`nameable_units` gives (`Program.unitWork`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Ir Lemma.Ir.Hnf Lemma.Link.QueryHnf Lemma.Link.HeapSpec Lemma.Link.RoomUnit

/-! ## The bits of rows -/

theorem foldr_max_le {xs : List Nat} {m : Nat} : xs.foldr max 0 ≤ m ↔ ∀ x ∈ xs, x ≤ m := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem rowBits_le {r : List Int} {m : Nat} : rowBits r ≤ m ↔ ∀ z ∈ r, z.natAbs.size ≤ m := by
  unfold rowBits
  rw [foldr_max_le]
  simp

theorem entry_bits {r : List Int} {m : Nat} (h : rowBits r ≤ m) (i : Nat) : (entry r i).natAbs.size ≤ m := by
  unfold entry
  rw [List.getD_eq_getElem?_getD]
  cases hi : r[i]? with
  | none => simp
  | some z => exact rowBits_le.mp h z (List.mem_of_getElem? hi)

theorem rowBits_range {n : Nat} {f : Nat → Int} {m : Nat} (h : ∀ i, (f i).natAbs.size ≤ m) :
    rowBits ((List.range n).map f) ≤ m := by
  rw [rowBits_le]
  intro z hz
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hz
  exact h i

theorem pivotBits_le {ps : List Pivot} {m : Nat} : pivotBits ps ≤ m ↔ ∀ p ∈ ps, rowBits p.row ≤ m := by
  unfold pivotBits
  rw [foldr_max_le]
  simp

theorem zeros_bits (n m : Nat) : rowBits (zeros n) ≤ m := rowBits_range fun _ => by simp

theorem copied_bits {n m : Nat} {r : List Int} (h : rowBits r ≤ m) : rowBits (copied n r) ≤ m :=
  rowBits_range fun i => entry_bits h i

theorem negated_bits {n m : Nat} {r : List Int} (h : rowBits r ≤ m) : rowBits (negated n r) ≤ m :=
  rowBits_range fun i => by rw [Int.natAbs_neg]; exact entry_bits h i

theorem ediv_bits {a b : Int} {m : Nat} (h : a.natAbs.size ≤ m) : (a / b).natAbs.size ≤ m :=
  (Nat.size_le_size (Int.natAbs_ediv_le_natAbs a b)).trans h

theorem mul_bits {a b : Int} {m k : Nat} (ha : a.natAbs.size ≤ m) (hb : b.natAbs.size ≤ k) :
    (a * b).natAbs.size ≤ m + k := by
  rw [Nat.size_le] at *
  rw [Int.natAbs_mul, pow_add]
  exact Nat.mul_lt_mul'' ha hb

/-! ## One operation -/

/-- The limbs of an integer are at most its bits. -/
theorem limbs_le {a : eval.query.hnf.Integer} {z : Int} (h : IntRep a z) {m : Nat} (hm : z.natAbs.size ≤ m) :
    a.magnitude.limbs.val.length ≤ m := by
  rw [Natural.length_iff h.1, ← h.natAbs]
  refine (Nat.size_le.mp hm).trans_le (Nat.pow_le_pow_left ?_ m)
  decide

theorem operands_room_size {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z) (hb : IntRep b w)
    {m : Nat} (hm : z.natAbs.size ≤ m) (hk : w.natAbs.size ≤ m) :
    Post (eval.query.hnf.operands_room a b) fun r => OnErr r (Full m) := by
  have h1 := limbs_le ha hm
  have h2 := limbs_le hb hk
  unfold eval.query.hnf.operands_room
  refine post_bind (post_eq _) fun i hi => post_bind (eval_storage_room _) fun r hr => ?_
  simp only [math.naturals.limb_count, ok.injEq] at hi
  subst hi
  refine post_branch (fun _ h => ?_) (fun e h => ?_) <;> subst h
  · refine post_bind (post_eq _) fun i hi => post_mono (eval_storage_room _) fun r hr => ?_
    simp only [math.naturals.limb_count, ok.injEq] at hi
    subst hi
    exact hr.mono fun h => h.mono (by simpa using h2)
  · exact post_residual_end (Full.mono hr (by simpa using h1))

theorem add_size {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z) (hb : IntRep b w)
    {m : Nat} (hm : z.natAbs.size ≤ m) (hk : w.natAbs.size ≤ m) :
    Post (eval.query.hnf.add a b) fun r => OnErr r (Full m) := by
  unfold eval.query.hnf.add
  refine post_bind (operands_room_size ha hb hm hk) fun r hr => ?_
  refine post_branch (fun _ h => ?_) (fun e h => ?_) <;> subst h
  · dsimp only
    split
    · exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => post_ok.mpr trivial
    · refine post_bind (post_true _) fun o _ => ?_
      cases o with
      | Equal => exact post_bind (post_true _) fun _ _ => post_ok.mpr trivial
      | _ => exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => post_ok.mpr trivial
  · exact post_residual_end hr

theorem subtract_size {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z) (hb : IntRep b w)
    {m : Nat} (hm : z.natAbs.size ≤ m) (hk : w.natAbs.size ≤ m) :
    Post (eval.query.hnf.subtract a b) fun r => OnErr r (Full m) := by
  unfold eval.query.hnf.subtract
  exact post_bind (post_spec (negate_spec hb)) fun n hn =>
    add_size ha hn.1 hm (by rw [Int.natAbs_neg]; exact hk)

theorem multiply_size {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z) (hb : IntRep b w)
    {m : Nat} (hm : z.natAbs.size ≤ m) (hk : w.natAbs.size ≤ m) :
    Post (eval.query.hnf.multiply a b) fun r => OnErr r (Full m) := by
  unfold eval.query.hnf.multiply
  refine post_bind (operands_room_size ha hb hm hk) fun r hr => ?_
  refine post_branch (fun _ h => ?_) (fun e h => ?_) <;> subst h
  · exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ =>
      post_bind (post_true _) fun _ _ => post_ok.mpr trivial
  · exact post_residual_end hr

theorem divide_size {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z) (hb : IntRep b w)
    {m : Nat} (hm : z.natAbs.size ≤ m) (hk : w.natAbs.size ≤ m) :
    Post (eval.query.hnf.divide a b) fun r => OnErr r (Full m) := by
  unfold eval.query.hnf.divide
  refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => ?_
  refine post_bind (operands_room_size ha hb hm hk) fun r hr => ?_
  refine post_branch (fun _ h => ?_) (fun e h => ?_) <;> subst h
  · post_walk <;> exact trivial
  · exact post_residual_end hr

/-! ## Rows -/

theorem minus_multiple_size {a b : Slice eval.query.hnf.Integer} {q : eval.query.hnf.Integer} {width : Usize}
    {ra rb : List Int} {z : Int} (ha : RowRep a.val ra) (hq : IntRep q z) (hb : RowRep b.val rb)
    (hwa : width.val ≤ ra.length) (hwb : width.val ≤ rb.length) {m : Nat} (h1 : rowBits ra ≤ m)
    (h2 : z.natAbs.size ≤ m) (h3 : rowBits rb ≤ m) :
    Post (eval.query.hnf.minus_multiple a q b width) fun r => OnErr r (Full (2 * m)) := by
  unfold eval.query.hnf.minus_multiple
  refine post_bind (post_true _) fun z0 _ => ?_
  split
  · exact post_bind (post_true _) fun _ _ => post_ok.mpr trivial
  unfold eval.query.hnf.minus_multiple_loop
  refine post_loop (fun _ => True) trivial ?_
  rintro ⟨o, j⟩ -
  unfold eval.query.hnf.minus_multiple_loop.body
  dsimp only
  split
  swap
  · exact post_ok.mpr trivial
  rename_i hlt
  have hlt' : j.val < width.val := hlt
  obtain ⟨x, hx, hxv⟩ := rowRep_get ha (i := j.val) (by omega)
  obtain ⟨y, hy, hyv⟩ := rowRep_get hb (i := j.val) (by omega)
  have e1 := entry_bits h1 j.val
  have e2 := entry_bits h3 j.val
  rw [slice_index_ok hy, bind_ok]
  refine post_bind (post_and (post_spec (multiply_spec hq hyv)) (multiply_size hq hyv h2 e2)) ?_
  rintro r ⟨hp, hs⟩
  refine post_branch (fun p h => ?_) (fun e h => ?_) <;> subst h
  swap
  · exact post_residual (post_ok.mpr (Full.mono hs (by omega)))
  dsimp only
  rw [slice_index_ok hx, bind_ok]
  refine post_bind (subtract_size (m := 2 * m) hxv hp (by omega) ((mul_bits h2 e2).trans (by omega))) fun r hr => ?_
  refine post_branch (fun p h => ?_) (fun e h => ?_) <;> subst h
  · exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => post_ok.mpr trivial
  · exact post_residual (post_ok.mpr hr)

/-! ## Euclid -/

theorem euclidBits_le {n col : Nat} {a b : List Int} {m : Nat} (h : euclidBits n col a b ≤ m) :
    rowBits a ≤ m ∧ rowBits b ≤ m ∧ (entry b col ≠ 0 →
      euclidBits n col b (minusMultiple n a (entry a col / entry b col) b) ≤ m) := by
  rw [euclidBits] at h
  split at h
  · rename_i h0
    exact ⟨by omega, by omega, fun h => absurd h0 h⟩
  · rename_i h0
    have h1 : euclidBits n col b (minusMultiple n a (entry a col / entry b col) b) ≤ m := by omega
    refine ⟨by omega, ?_, fun _ => h1⟩
    rw [euclidBits] at h1
    split at h1 <;> omega

theorem euclid_bits (n col : Nat) : ∀ (k : Nat) (a b : List Int), (entry b col).natAbs = k → ∀ {m : Nat},
    euclidBits n col a b ≤ m → rowBits (euclid n col a b).1 ≤ m ∧ rowBits (euclid n col a b).2 ≤ m := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a b hk m h
    obtain ⟨h1, h2, h3⟩ := euclidBits_le h
    by_cases h0 : entry b col = 0
    · rw [euclid_zero h0]; exact ⟨h1, h2⟩
    · rw [euclid_step h0]
      exact ih _ (hk ▸ natAbs_remainder_lt n col a b h0) _ _ rfl (h3 h0)

theorem euclid_size {a b : alloc.vec.Vec eval.query.hnf.Integer} {column width : Usize}
    {ra rb : List Int} (ha : RowRep a.val ra) (hb : RowRep b.val rb)
    (hla : ra.length = width.val) (hlb : rb.length = width.val) (hc : column.val < width.val) {m : Nat}
    (hm : euclidBits width.val column.val ra rb ≤ m) :
    Post (eval.query.hnf.euclid a b column width) fun r => OnErr r (Full (2 * m)) := by
  unfold eval.query.hnf.euclid eval.query.hnf.euclid_loop
  refine post_loop (fun p => ∃ xa xb, RowRep p.1.val xa ∧ RowRep p.2.val xb ∧ xa.length = width.val ∧
      xb.length = width.val ∧ euclidBits width.val column.val xa xb ≤ m) ⟨ra, rb, ha, hb, hla, hlb, hm⟩ ?_
  rintro ⟨A, B⟩ ⟨xa, xb, hA, hB, hxa, hxb, he⟩
  dsimp only at hA hB ⊢
  obtain ⟨h1, h2, h3⟩ := euclidBits_le he
  unfold eval.query.hnf.euclid_loop.body
  obtain ⟨y, hy, hyv⟩ := rowRep_get hB (i := column.val) (by omega)
  rw [vec_index_ok hy, bind_ok]
  refine post_bind (post_spec (is_zero_spec hyv)) fun b1 hb1 => ?_
  split
  · exact post_ok.mpr trivial
  rename_i hz
  have h0 : entry xb column.val ≠ 0 := fun h => hz (hb1.mpr h)
  obtain ⟨x, hx, hxv⟩ := rowRep_get hA (i := column.val) (by omega)
  rw [vec_index_ok hx, bind_ok]
  refine post_bind (post_and (post_spec (divide_spec hxv hyv h0))
    (divide_size hxv hyv (entry_bits h1 _) (entry_bits h2 _))) ?_
  rintro r ⟨hd, hs⟩
  refine post_branch (fun d h => ?_) (fun e h => ?_) <;> subst h
  swap
  · exact post_residual (post_ok.mpr (Full.mono hs (by omega)))
  have hA' : RowRep (alloc.vec.Vec.deref A).val xa := by simpa using hA
  have hB' : RowRep (alloc.vec.Vec.deref B).val xb := by simpa using hB
  refine post_bind (post_and (post_spec (minus_multiple_spec _ d.quotient _ width hA' hd.1 hB' (by omega)
    (by omega))) (minus_multiple_size hA' hd.1 hB' (by omega) (by omega) h1
      (ediv_bits (entry_bits h1 _)) h2)) ?_
  rintro r ⟨hr, hs⟩
  refine post_branch (fun d h => ?_) (fun e h => ?_) <;> subst h
  · exact post_ok.mpr ⟨xb, _, hB, hr, hxb, minusMultiple_length _ _ _ _, h3 h0⟩
  · exact post_residual (post_ok.mpr hs)

/-! ## The columns -/

theorem gather_bits (n col : Nat) : ∀ (ys : List (List Int)) (acc : List Int) (others : List (List Int)) {m : Nat},
    gatherBits n col acc ys ≤ m → rowBits (gather n col acc others ys).1 ≤ m
  | [], acc, others, _, h => h
  | y :: ys, acc, others, m, h => by
    unfold gatherBits at h
    exact gather_bits n col ys _ _ (by omega)

theorem gather_size {rest : Slice (alloc.vec.Vec eval.query.hnf.Integer)} {column width : Usize}
    {R : List (List Int)} (hR : RowsRep rest.val R) (hRl : ∀ r ∈ R, r.length = width.val)
    (hc : column.val < width.val) {m : Nat} (hm : gatherBits width.val column.val (zeros width.val) R ≤ m) :
    Post (eval.query.hnf.gather rest column width) fun r => OnErr r (Full (2 * m)) := by
  unfold eval.query.hnf.gather
  refine post_bind (post_spec (zeros_spec width)) fun acc hacc => ?_
  have hlen := hR.length_eq
  unfold eval.query.hnf.gather_loop
  refine post_loop (fun p => ∃ ya, RowRep p.1.val ya ∧ ya.length = width.val ∧
    gatherBits width.val column.val ya (R.drop p.2.2.val) ≤ m) ⟨_, hacc, zeros_length _, by simpa using hm⟩ ?_
  rintro ⟨A, O, k⟩ ⟨ya, hA, hya, hb⟩
  dsimp only at hA hb ⊢
  unfold eval.query.hnf.gather_loop.body
  dsimp only
  split
  swap
  · exact post_ok.mpr trivial
  rename_i hlt
  have hlt' : k.val < R.length := by
    have : k.val < rest.val.length := by scalar_tac
    omega
  have hv : RowRep (rest.val[k.val]'(by omega)).val R[k.val] :=
    (List.forall₂_iff_get.mp hR).2 k.val (by omega) hlt'
  rw [slice_index_ok (x := rest.val[k.val]'(by omega)) (List.getElem?_eq_getElem _), bind_ok,
    row_clone_eq, bind_ok]
  have hRk := hRl _ (List.getElem_mem hlt')
  rw [List.drop_eq_getElem_cons hlt', gatherBits] at hb
  refine post_bind (post_and (post_spec (euclid_rust_spec A (rest.val[k.val]'(by omega)) column width hA hv hya
    hRk hc)) (euclid_size hA hv hya hRk hc (m := m) (by omega))) ?_
  rintro r ⟨he, hs⟩
  refine post_branch (fun d h => ?_) (fun e h => ?_) <;> subst h
  swap
  · exact post_residual (post_ok.mpr hs)
  obtain ⟨e1, e2⟩ := d
  obtain ⟨he1, he2⟩ := he
  dsimp only [uncurry]
  refine post_bind (post_true _) fun _ _ => post_bind (HAdd_hAdd _ _) fun k1 hk1 => post_ok.mpr
    ⟨_, he1, (euclid_length hya hRk).1, ?_⟩
  have hk1' : k1.val = k.val + 1 := by simpa using hk1
  dsimp only
  rw [hk1']
  omega

theorem reduced_above_size {done : Slice eval.query.hnf.Pivot} {row : Slice eval.query.hnf.Integer}
    {column width : Usize} {D : List Pivot} {rr : List Int} (hD : List.Forall₂ PivotRep done.val D)
    (hr : RowRep row.val rr) (hrl : rr.length = width.val) (hDl : ∀ P ∈ D, P.row.length = width.val)
    (hc : column.val < width.val) (h0 : entry rr column.val ≠ 0) {m : Nat} (h1 : pivotBits D ≤ m)
    (h2 : rowBits rr ≤ m) :
    Post (eval.query.hnf.reduced_above done row column width) fun r => OnErr r (Full (2 * m)) := by
  unfold eval.query.hnf.reduced_above eval.query.hnf.reduced_above_loop
  have hlen := hD.length_eq
  refine post_loop (fun _ => True) trivial ?_
  rintro ⟨o, j⟩ -
  unfold eval.query.hnf.reduced_above_loop.body
  dsimp only
  split
  swap
  · exact post_ok.mpr trivial
  rename_i hlt
  have hlt' : j.val < D.length := by
    have : j.val < done.val.length := by scalar_tac
    omega
  have hP : PivotRep (done.val[j.val]'(by omega)) D[j.val] :=
    (List.forall₂_iff_get.mp hD).2 j.val (by omega) hlt'
  rw [slice_index_ok (x := done.val[j.val]'(by omega)) (List.getElem?_eq_getElem _), bind_ok]
  have hPm : D[j.val] ∈ D := List.getElem_mem _
  have hPl := hDl _ hPm
  have hPb := pivotBits_le.mp h1 _ hPm
  obtain ⟨hpc, hpr⟩ := hP
  obtain ⟨x, hx, hxv⟩ := rowRep_get hpr (i := column.val) (by omega)
  rw [vec_index_ok hx, bind_ok]
  obtain ⟨y, hy, hyv⟩ := rowRep_get hr (i := column.val) (by omega)
  rw [slice_index_ok hy, bind_ok]
  refine post_bind (post_and (post_spec (divide_spec hxv hyv h0))
    (divide_size hxv hyv (entry_bits hPb _) (entry_bits h2 _))) ?_
  rintro r ⟨hd, hs⟩
  refine post_branch (fun d h => ?_) (fun e h => ?_) <;> subst h
  swap
  · exact post_residual (post_ok.mpr (Full.mono hs (by omega)))
  refine post_bind (minus_multiple_size (by simpa using hpr) hd.1 hr (by omega) (by omega) hPb
    (ediv_bits (entry_bits hPb _)) h2) fun r hr => ?_
  refine post_branch (fun d h => ?_) (fun e h => ?_) <;> subst h
  · exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => post_ok.mpr trivial
  · exact post_residual (post_ok.mpr hr)

theorem pivotRow_bits {n col m : Nat} {g : List Int} (h : rowBits g ≤ m) : rowBits (pivotRow n col g) ≤ m := by
  unfold pivotRow
  split
  · exact negated_bits h
  · exact h

theorem columnsBits_lt {n col : Nat} {D : List Pivot} {R : List (List Int)} {m : Nat} (hc : col < n)
    (h : columnsBits n col D R ≤ m) : pivotBits D ≤ m ∧ gatherBits n col (zeros n) R ≤ m ∧
      columnsBits n (col + 1) (column n col D R).1 (column n col D R).2 ≤ m := by
  rw [columnsBits, ite_eq_left hc] at h
  dsimp only at h
  exact ⟨by omega, by omega, by omega⟩

/-- The column loop of `hnf`. -/
theorem columns_size {width : Usize} {rest : alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer)}
    {done : alloc.vec.Vec eval.query.hnf.Pivot} {start : Usize} {R : List (List Int)}
    {D : List Pivot} (hR : RowsRep rest.val R)
    (hD : List.Forall₂ PivotRep done.val D) (hRl : ∀ r ∈ R, r.length = width.val)
    (hDl : ∀ P ∈ D, P.row.length = width.val) {m : Nat} (hm : columnsBits width.val start.val D R ≤ m) :
    Post (eval.query.hnf.hnf_loop1 width rest done start) fun r => OnErr r (Full (2 * m)) := by
  unfold eval.query.hnf.hnf_loop1
  refine post_loop (fun p => ∃ R' D', RowsRep p.1.val R' ∧ List.Forall₂ PivotRep p.2.1.val D' ∧
    (∀ r ∈ R', r.length = width.val) ∧ (∀ P ∈ D', P.row.length = width.val) ∧
    columnsBits width.val p.2.2.val D' R' ≤ m) ⟨R, D, hR, hD, hRl, hDl, hm⟩ ?_
  rintro ⟨RR, DD, c⟩ ⟨R', D', hR', hD', hRl', hDl', hb⟩
  dsimp only at hR' hD' hb ⊢
  unfold eval.query.hnf.hnf_loop1.body
  dsimp only
  split
  swap
  · exact post_ok.mpr trivial
  rename_i hlt
  have hlt' : c.val < width.val := hlt
  obtain ⟨b1, b2, b3⟩ := columnsBits_lt hlt' hb
  set g := gather width.val c.val (zeros width.val) [] R' with hg
  have hgl := gather_length width.val c.val R' (zeros width.val) [] (zeros_length _) (by simp) hRl'
  have hgb : rowBits g.1 ≤ m := gather_bits _ _ _ _ _ b2
  have hRd : RowsRep (alloc.vec.Vec.deref RR).val R' := by simpa using hR'
  refine post_bind (post_and (post_spec (gather_spec _ c width hRd hRl' hlt')) (gather_size hRd hRl' hlt' b2)) ?_
  rintro r ⟨hga, hs⟩
  refine post_branch (fun d h => ?_) (fun e h => ?_) <;> subst h
  swap
  · exact post_residual (post_ok.mpr hs)
  obtain ⟨acc1, others⟩ := d
  obtain ⟨ha1, ho1, -, -⟩ := hga
  dsimp only [uncurry] at ha1 ho1 ⊢
  obtain ⟨y, hy, hyv⟩ := rowRep_get ha1 (i := c.val) (by rw [hgl.1]; exact hlt')
  rw [vec_index_ok hy, bind_ok]
  refine post_bind (post_spec (is_zero_spec hyv)) fun b hbv => ?_
  split
  · rename_i hz
    have hcol := column_zero (done := D') (hbv.mp hz)
    refine post_bind (HAdd_hAdd _ _) fun c1 hc1 => post_ok.mpr ⟨g.2, D', ho1, hD', hgl.2, hDl', ?_⟩
    have hc1' : c1.val = c.val + 1 := by simpa using hc1
    rw [hcol] at b3
    dsimp only
    rw [hc1']
    exact b3
  rename_i hz
  have hnz : entry g.1 c.val ≠ 0 := fun h => hz (hbv.mpr h)
  have hcol := column_pivot (done := D') hnz
  rw [hcol] at b3
  refine post_bind (post_spec (is_negative_spec hyv)) fun b' hbn => ?_
  refine post_bind (P := fun row => RowRep row.val (pivotRow width.val c.val g.1)) ?_ fun row hrow => ?_
  · split
    · rename_i hneg
      rw [pivotRow, ite_eq_left (hbn.mp hneg)]
      exact post_spec (negated_spec _ width (by simpa using ha1) (by rw [hgl.1]))
    · rename_i hneg
      rw [pivotRow, ite_eq_right fun h => hneg (hbn.mpr h)]
      exact post_ok.mpr ha1
  have hprl : (pivotRow width.val c.val g.1).length = width.val := by
    unfold pivotRow; split
    · exact negated_length _ _
    · exact hgl.1
  have hpr0 : entry (pivotRow width.val c.val g.1) c.val ≠ 0 := by
    unfold pivotRow; split
    · rw [Lemma.Ir.Hnf.negated, entry_map_range]
      simp [hlt', hnz]
    · exact hnz
  have hDd : List.Forall₂ PivotRep (alloc.vec.Vec.deref DD).val D' := by simpa using hD'
  have hrd : RowRep (alloc.vec.Vec.deref row).val (pivotRow width.val c.val g.1) := by simpa using hrow
  refine post_bind (post_and (post_spec (reduced_above_spec _ _ c width hDd hrd hprl hDl' hlt' hpr0))
    (reduced_above_size hDd hrd hprl hDl' hlt' hpr0 b1 (pivotRow_bits hgb))) ?_
  rintro r ⟨hd3, hs⟩
  refine post_branch (fun d h => ?_) (fun e h => ?_) <;> subst h
  swap
  · exact post_residual (post_ok.mpr hs)
  refine post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun d4 hd4 => ?_
  refine post_bind (HAdd_hAdd _ _) fun c1 hc1 => post_ok.mpr ⟨g.2,
    reducedAbove width.val c.val D' (pivotRow width.val c.val g.1) ++
      [{ column := c.val, row := pivotRow width.val c.val g.1 }], ho1, ?_, hgl.2, ?_, ?_⟩
  · dsimp only
    rw [hd4]
    exact List.rel_append hd3 (List.Forall₂.cons ⟨rfl, hrow⟩ List.Forall₂.nil)
  · intro P hP
    rcases List.mem_append.mp hP with h | h
    · simp only [reducedAbove, List.mem_map] at h
      obtain ⟨Q, -, rfl⟩ := h
      exact minusMultiple_length _ _ _ _
    · rw [List.mem_singleton.mp h]; exact hprl
  · have hc1' : c1.val = c.val + 1 := by simpa using hc1
    dsimp only
    rw [hc1']
    exact b3

theorem hnf_size {vectors : Slice (alloc.vec.Vec eval.query.hnf.Integer)} {width : Usize}
    {V : List (List Int)} (hV : RowsRep vectors.val V) (hVl : ∀ r ∈ V, r.length = width.val) {m : Nat}
    (hm : columnsBits width.val 0 [] V ≤ m) :
    Post (eval.query.hnf.hnf vectors width) fun r => OnErr r (Full (2 * m)) := by
  unfold eval.query.hnf.hnf
  dsimp only
  refine post_bind (post_spec (hnf_copy_loop_spec vectors width hV hVl
    (alloc.vec.Vec.with_capacity _ (Slice.len vectors)) 0#usize (by simp)
    (by simp [QueryHnf.RowsRep, alloc.vec.Vec.with_capacity]))) fun rest hr => ?_
  exact columns_size hr (D := []) (by simp [alloc.vec.Vec.new]) hVl (by simp) (by simpa using hm)

/-! ## `reduces` and `member` -/

theorem reduces_size {basis : Slice eval.query.hnf.Pivot} {x : Slice eval.query.hnf.Integer}
    {width : Usize} {B : List Pivot} {xm : List Int} (hB : List.Forall₂ PivotRep basis.val B)
    (hBp : BasisOk width.val B) (hx : RowRep x.val xm) (hxl : xm.length = width.val) {m : Nat}
    (hm : reducesBits width.val B (copied width.val xm) ≤ m) :
    Post (eval.query.hnf.reduces basis x width) fun r => OnErr r (Full (2 * m)) := by
  unfold eval.query.hnf.reduces
  refine post_bind (post_true _) fun _ _ => ?_
  refine post_bind (post_spec (copied_spec x width hx (by omega))) fun y hy => ?_
  have hlen := hB.length_eq
  unfold eval.query.hnf.reduces_loop0
  refine post_loop (fun p => p.2.1 = true → ∃ zm, RowRep p.1.val zm ∧ zm.length = width.val ∧
    reducesBits width.val (B.drop p.2.2.val) zm ≤ m)
    (fun _ => ⟨_, hy, copied_length _ _, by simpa using hm⟩) ?_
  rintro ⟨Y, d, k⟩ hd
  dsimp only at hd ⊢
  unfold eval.query.hnf.reduces_loop0.body
  dsimp only
  split
  swap
  · exact post_bind (post_true _) fun _ _ => post_ok.mpr trivial
  rename_i hdt
  subst hdt
  obtain ⟨zm, hz, hzl, hb⟩ := hd rfl
  split
  swap
  · exact post_bind (post_true _) fun _ _ => post_ok.mpr trivial
  rename_i hlt
  have hlt' : k.val < B.length := by
    have : k.val < basis.val.length := by scalar_tac
    omega
  have hP : PivotRep (basis.val[k.val]'(by omega)) B[k.val] :=
    (List.forall₂_iff_get.mp hB).2 k.val (by omega) hlt'
  rw [slice_index_ok (x := basis.val[k.val]'(by omega)) (List.getElem?_eq_getElem _), bind_ok]
  rw [List.drop_eq_getElem_cons hlt', reducesBits] at hb
  obtain ⟨hpc, hpr⟩ := hP
  obtain ⟨hPc, hP0, hPl⟩ := hBp _ (List.getElem_mem hlt')
  obtain ⟨x, hx, hxv⟩ := rowRep_get hz (i := B[k.val].column) (by omega)
  rw [← hpc] at hx
  rw [vec_index_ok hx, bind_ok]
  obtain ⟨w, hw, hwv⟩ := rowRep_get hpr (i := B[k.val].column) (by omega)
  rw [← hpc] at hw
  rw [vec_index_ok hw, bind_ok]
  have b1 : rowBits zm ≤ m := by omega
  have b2 : rowBits B[k.val].row ≤ m := by omega
  refine post_bind (post_and (post_spec (divide_spec hxv hwv hP0))
    (divide_size hxv hwv (entry_bits b1 _) (entry_bits b2 _))) ?_
  rintro r ⟨hdv, hs⟩
  refine post_branch (fun d h => ?_) (fun e h => ?_) <;> subst h
  swap
  · exact post_residual (post_ok.mpr (Full.mono hs (by omega)))
  refine post_bind (post_true _) fun b _ => ?_
  split
  swap
  · exact post_ok.mpr fun h => by cases h
  have hz' : RowRep (alloc.vec.Vec.deref Y).val zm := by simpa using hz
  have hp' : RowRep (alloc.vec.Vec.deref (basis.val[k.val]'(by omega)).row).val B[k.val].row := by simpa using hpr
  refine post_bind (post_and (post_spec (minus_multiple_spec _ d.quotient _ width hz' hdv.1 hp' (by omega)
    (by omega))) (minus_multiple_size hz' hdv.1 hp' (by omega) (by omega) b1
      (ediv_bits (entry_bits b1 _)) b2)) ?_
  rintro r ⟨hr, hs⟩
  refine post_branch (fun d h => ?_) (fun e h => ?_) <;> subst h
  swap
  · exact post_residual (post_ok.mpr hs)
  refine post_bind (HAdd_hAdd _ _) fun k1 hk1 => post_ok.mpr fun _ => ⟨_, hr, minusMultiple_length _ _ _ _, ?_⟩
  have hk1' : k1.val = k.val + 1 := by simpa using hk1
  dsimp only
  rw [hk1']
  omega

theorem member_size {vectors : Slice (alloc.vec.Vec eval.query.hnf.Integer)}
    {x : Slice eval.query.hnf.Integer} {V : List (List Int)} {xm : List Int}
    (hV : RowsRep vectors.val V) (hx : RowRep x.val xm) (hVl : ∀ r ∈ V, r.length = xm.length) :
    Post (eval.query.hnf.member vectors x) fun r => OnErr r (Full (2 * memberBits V xm)) := by
  unfold eval.query.hnf.member
  dsimp only
  have hw : (Slice.len x).val = xm.length := by simp [rowRep_length hx]
  have b1 : columnsBits (Slice.len x).val 0 [] V ≤ memberBits V xm := by
    rw [hw]; exact le_max_left _ _
  have b2 : reducesBits (Slice.len x).val (hnf xm.length V) (copied (Slice.len x).val xm) ≤ memberBits V xm := by
    rw [hw]; exact le_max_right _ _
  have hVl' : ∀ r ∈ V, r.length = (Slice.len x).val := by rw [hw]; exact hVl
  refine post_bind (post_and (post_spec (hnf_spec vectors (Slice.len x) hV hVl')) (hnf_size hV hVl' b1)) ?_
  rintro r ⟨hv, hs⟩
  refine post_branch (fun d h => ?_) (fun e h => ?_) <;> subst h
  swap
  · exact post_residual_end hs
  obtain ⟨hvP, hvl⟩ := hv
  rw [hw] at hvP hvl
  obtain ⟨-, hp⟩ := hnf_echelon xm.length V
  exact reduces_size (by simpa using hvP) (by
    rw [hw]
    exact fun P hP => ⟨(hp P hP).1, ne_of_gt (hp P hP).2.1, hvl P hP⟩) hx hw.symm b2

/-! ## `nameable_units` -/

/-- The numbers of `Program.unitWork` are finitely many. -/
theorem unitWork_le {P : Program} {A : Annotations} {d l : Nat} {D : Definition} {m : MemberDecl} {dim : Dimension}
    (hD : P.definitions[d]? = some D) (hm : D.member l = some m) (hdim : amountDim m.ty = some dim) :
    (nameableUnits P A d l).length + 2 * memberBits (unitVectors P A d l dim) (unitTarget P A d l dim) ≤
      P.unitWork A := by
  refine le_csSup (Set.Finite.bddAbove ?_) ⟨d, l, D, m, dim, hD, hm, hdim, rfl⟩
  refine Set.Finite.subset (s := ⋃ d ∈ Finset.range P.definitions.length, ⋃ D ∈ P.definitions,
    ⋃ m ∈ D.members, {n | ∃ dim, amountDim m.ty = some dim ∧ n = (nameableUnits P A d m.label).length +
      2 * memberBits (unitVectors P A d m.label dim) (unitTarget P A d m.label dim)}) ?_ ?_
  · refine Set.Finite.biUnion (Finset.finite_toSet _) fun d _ => Set.Finite.biUnion (List.finite_toSet _)
      fun D _ => Set.Finite.biUnion (List.finite_toSet _) fun m _ => ?_
    refine Set.Subsingleton.finite ?_
    rintro a ⟨x, hx, rfl⟩ b ⟨y, hy, rfl⟩
    cases hx.symm.trans hy
    rfl
  · rintro n ⟨d, l, D, m, dim, hD, hm, hdim, rfl⟩
    have hl : m.label = l := by
      unfold Definition.member at hm
      simpa using List.find?_some hm
    subst hl
    simp only [Set.mem_iUnion]
    exact ⟨d, by simpa using (List.getElem?_eq_some_iff.mp hD).1, D, List.mem_of_getElem? hD, m,
      List.mem_of_find?_eq_some hm, dim, hdim, rfl⟩

/-- **`nameable_units`**: what it gives and what it needs. -/
theorem nameable_units_size {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (V : VEnv ctx P A) (d l : Usize) :
    Post (eval.query.graph.nameable_units ctx d l) fun r =>
      OnErr r (Full (P.unitWork A)) ∧ ∀ v, r = .Ok v → v.val.length ≤ P.unitWork A := by
  unfold eval.query.graph.nameable_units
  refine post_bind (post_spec (given_member V.prog V.tables d l)) fun o hov => ?_
  cases o with
  | none => exact post_fail
  | some rm =>
  have hm : ∃ D m, P.definitions[d.val]? = some D ∧ D.member l.val = some m ∧
      DimOptRep (rTyDim rm.ty) (amountDim m.ty) := by
    cases hD : P.definitions[d.val]? with
    | none => rw [hD] at hov; exact absurd hov (by simp)
    | some D =>
      rw [hD] at hov
      dsimp only at hov
      cases hmm : D.member l.val with
      | none => rw [hmm] at hov; simp at hov
      | some m =>
        rw [hmm] at hov
        obtain ⟨rm', e, hmrep⟩ := hov
        cases e
        exact ⟨D, m, rfl, hmm, amount_dimension_rep hmrep.2.1⟩
  obtain ⟨D, mm, hD, hmm, hdr⟩ := hm
  dsimp only
  rw [amount_dimension_eq, bind_ok]
  cases hro : rTyDim rm.ty with
  | none => exact post_ok.mpr ⟨trivial, fun v h => by cases h; simp [alloc.vec.Vec.new]⟩
  | some dimv =>
  rw [hro] at hdr
  cases hdm : amountDim mm.ty with
  | none => rw [hdm] at hdr; exact hdr.elim
  | some Dm =>
  rw [hdm] at hdr
  have hle := unitWork_le (A := A) hD hmm hdm
  dsimp only
  refine post_bind (post_spec (unit_vectors_spec V d l ⟨D, mm, hD, hmm⟩
    (alloc.vec.Vec.deref dimv) (by rw [Proofs.deref_val]; exact hdr))) ?_
  rintro u ⟨hu1, hu2, hu3⟩
  refine post_bind (member_size (V := unitVectors P A d.val l.val Dm) (xm := unitTarget P A d.val l.val Dm)
    (by rw [Proofs.deref_val]; exact hu2) (by rw [Proofs.deref_val]; exact hu3)
    (unitVectors_width P A d.val l.val Dm)) fun r hs => ?_
  refine post_branch (fun b h => ?_) (fun e h => ?_) <;> subst h
  swap
  · exact post_residual_end ⟨Full.mono hs (by omega), fun _ h => by cases h⟩
  have hlen : u.units.val.length = (nameableUnits P A d.val l.val).length := by rw [← hu1, List.length_map]
  dsimp only
  split
  · exact post_ok.mpr ⟨trivial, fun v h => by cases h; omega⟩
  · exact post_ok.mpr ⟨trivial, fun v h => by cases h; simp [alloc.vec.Vec.new]⟩

end Lemma.Size
