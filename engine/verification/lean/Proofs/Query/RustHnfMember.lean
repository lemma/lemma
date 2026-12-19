module
public import Proofs.Query.RustHnf

/-! The Hermite normal form of `engine/src/core/eval/query/hnf.rs`:
`hnf` refines the Lean `hnf` of `Specification/Ir/Hnf.lean` (its copy of the vectors, then the
column loop of `RustHnf.lean`), `reduces` refines the Lean `reduces` on the copied row, and `member`
refines the Lean `member` (`member_spec`), so it decides the integer span (`member_iff_span`, from
`Hnf.member_iff`) and gives the shaped amounts of `Ctx.Consults` through `Hnf.nameable_iff`. Each
gives that value or stops for the indices, when the integers it meets have no room (`IndexOr`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryHnf

open Lemma.Ir.Hnf Lemma.Link.HeapSpec

/-! ## `hnf` -/

/-- The loop of `hnf` that copies the vectors, each of the width. -/
theorem hnf_copy_loop_spec (vectors : Slice (alloc.vec.Vec eval.query.hnf.Integer)) (width : Usize)
    {V : List (List Int)} (hV : RowsRep vectors.val V) (hVl : ∀ r ∈ V, r.length = width.val)
    (rest : alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer)) (i : Usize)
    (hi : i.val ≤ V.length) (h : RowsRep rest.val (V.take i.val)) :
    eval.query.hnf.hnf_loop0 vectors width rest i ⦃ r => RowsRep r.val V ⦄ := by
  unfold eval.query.hnf.hnf_loop0
  have hlen := hV.length_eq
  apply loop.spec_decr_nat
    (measure := fun p : alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer) × Usize =>
      V.length - p.2.val)
    (inv := fun p => p.2.val ≤ V.length ∧ RowsRep p.1.val (V.take p.2.val))
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    dsimp only at hj ho ⊢
    unfold eval.query.hnf.hnf_loop0.body
    dsimp only
    split_ifs with hlt
    · have hlt' : j.val < V.length := by
        have : j.val < vectors.val.length := by scalar_tac
        omega
      have hv : RowRep (vectors.val[j.val]'(by omega)).val V[j.val] :=
        (List.forall₂_iff_get.mp hV).2 j.val (by omega) hlt'
      rw [slice_index_ok (x := vectors.val[j.val]'(by omega)) (List.getElem?_eq_getElem _),
        bind_ok]
      rw [check_width_spec _ width (by
        rw [deref_val, rowRep_length hv]; exact hVl _ (List.getElem_mem _)), bind_ok,
        row_clone_eq, bind_ok]
      have hol : o.val.length < Usize.max := by
        have h1 := ho.length_eq
        rw [List.length_take] at h1
        have := vectors.property
        scalar_tac
      obtain ⟨o1, ho1, ho1v⟩ := push_ok o _ hol
      rw [ho1, bind_ok]
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      rw [hj1, bind_ok, spec_ok]
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
      simp only
      rw [ho1v, hj1', List.take_add_one, List.getElem?_eq_getElem hlt']
      exact List.rel_append ho (List.Forall₂.cons hv List.Forall₂.nil)
    · rw [spec_ok]
      have hj' : j.val = V.length := by
        have : vectors.val.length ≤ j.val := by scalar_tac
        omega
      rw [hj', List.take_length] at ho
      exact ho
  · exact ⟨hi, h⟩

/-- `hnf`: the Lean `hnf`, rows of the width, or it stops for the indices. The vectors must have
the width (the Rust panics otherwise). -/
theorem hnf_spec (vectors : Slice (alloc.vec.Vec eval.query.hnf.Integer)) (width : Usize)
    {V : List (List Int)} (hV : RowsRep vectors.val V) (hVl : ∀ r ∈ V, r.length = width.val) :
    eval.query.hnf.hnf vectors width ⦃ r => IndexOr (fun v =>
      List.Forall₂ PivotRep v.val (hnf width.val V) ∧
        ∀ P ∈ hnf width.val V, P.row.length = width.val) r ⦄ := by
  unfold eval.query.hnf.hnf
  dsimp only
  obtain ⟨rest, hr, hrv⟩ := spec_imp_exists (hnf_copy_loop_spec vectors width hV hVl
    (alloc.vec.Vec.with_capacity _ (Slice.len vectors)) 0#usize (by simp) (by simp [RowsRep, alloc.vec.Vec.with_capacity]))
  rw [hr, bind_ok]
  have h0 : (0#usize : Usize).val = 0 := by simp
  have := columns_loop_spec width rest (alloc.vec.Vec.new eval.query.hnf.Pivot) 0#usize
    (R := V) (D := []) (by simp) hrv (by simp [alloc.vec.Vec.new]) hVl (by simp) (by simp)
  rw [h0] at this
  exact this

/-! ## `reduces` -/

theorem reduces_drop {n : Nat} {B : List Pivot} {i : Nat} (hi : i < B.length) (y : List Int) :
    reduces n (B.drop i) y =
      if entry y B[i].column % entry B[i].row B[i].column = 0 then
        reduces n (B.drop (i + 1))
          (minusMultiple n y (entry y B[i].column / entry B[i].row B[i].column) B[i].row)
      else false := by
  rw [List.drop_eq_getElem_cons hi]
  rfl


/-- The loop of `reduces` after the pivots, when the vector still divides: whether the row is
zero. -/
theorem reduces_zero_loop_spec (width : Usize) (y : alloc.vec.Vec eval.query.hnf.Integer)
    {ym : List Int} (hy : RowRep y.val ym) (hyl : ym.length = width.val) :
    eval.query.hnf.reduces_loop0_loop0 width y true 0#usize ⦃ r =>
      r = true ↔ ∀ k < width.val, entry ym k = 0 ⦄ := by
  unfold eval.query.hnf.reduces_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun p : Bool × Usize => width.val - p.2.val)
    (inv := fun p => p.2.val ≤ width.val ∧ (p.1 = true ↔ ∀ k < p.2.val, entry ym k = 0))
  · rintro ⟨d, j⟩ ⟨hj, hd⟩
    dsimp only at hj hd ⊢
    unfold eval.query.hnf.reduces_loop0_loop0.body
    cases d with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff]
      intro h
      have := hd.mpr (fun k hk => h k (by omega))
      exact Bool.false_ne_true this
    | true =>
      simp only [↓reduceIte]
      split_ifs with hlt
      · have hlt' : j.val < width.val := hlt
        obtain ⟨x, hx, hxv⟩ := rowRep_get hy (i := j.val) (by omega)
        rw [vec_index_ok hx, bind_ok]
        obtain ⟨b, hb, hbv⟩ := spec_imp_exists (is_zero_spec hxv)
        rw [hb, bind_ok]
        obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
        rw [hj1, bind_ok, spec_ok]
        have hj1' : j1.val = j.val + 1 := by simpa using hj1v
        refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
        simp only
        rw [hbv, hj1']
        have hall := hd.mp rfl
        constructor
        · intro h k hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
          · exact hall k hk
          · rw [hk]; exact h
        · intro h
          exact h j.val (by omega)
      · rw [spec_ok]
        have hj' : j.val = width.val := by scalar_tac
        rw [hj'] at hd
        simpa using hd.mp rfl
  · exact ⟨by simp, by simp⟩

/-- The loop of `reduces` after the pivots, when the vector does not divide: false. -/
theorem reduces_false_loop_spec (width : Usize) (y : alloc.vec.Vec eval.query.hnf.Integer) :
    eval.query.hnf.reduces_loop0_loop1 width y false 0#usize ⦃ r => r = false ⦄ := by
  unfold eval.query.hnf.reduces_loop0_loop1
  apply loop.spec_decr_nat (measure := fun _ : Bool × Usize => 0) (inv := fun p => p.1 = false)
  · rintro ⟨d, j⟩ hd
    dsimp only at hd
    subst hd
    unfold eval.query.hnf.reduces_loop0_loop1.body
    simp
  · rfl

theorem reduces_nil_iff (n : Nat) (y : List Int) :
    reduces n [] y = true ↔ ∀ k < n, entry y k = 0 := by
  simp [reduces]

/-- The loop of `reduces`: in column order, the entry at each pivot is divided by the pivot, and
the vector less that multiple of the row goes on while the remainder is zero; then whether the row
is zero. The Lean `reduces` of the pivots left and the row, or it stops for the indices. -/
theorem reduces_loop0_spec (basis : Slice eval.query.hnf.Pivot) (width : Usize) {B : List Pivot}
    (hB : List.Forall₂ PivotRep basis.val B)
    (hBp : ∀ P ∈ B, P.column < width.val ∧ entry P.row P.column ≠ 0 ∧
      P.row.length = width.val)
    (R : Bool) (y : alloc.vec.Vec eval.query.hnf.Integer) (i : Usize) {ym : List Int}
    (hi : i.val ≤ B.length) (hy : RowRep y.val ym) (hyl : ym.length = width.val)
    (hR : reduces width.val (B.drop i.val) ym = R) :
    eval.query.hnf.reduces_loop0 basis width y true i ⦃ r => IndexOr (fun b => b = R) r ⦄ := by
  unfold eval.query.hnf.reduces_loop0
  have hlen := hB.length_eq
  apply loop.spec_decr_nat
    (measure := fun p : alloc.vec.Vec eval.query.hnf.Integer × Bool × Usize =>
      B.length - p.2.2.val + (if p.2.1 = true then 1 else 0))
    (inv := fun p => p.2.2.val ≤ B.length ∧
      (p.2.1 = true → ∃ zm, RowRep p.1.val zm ∧ zm.length = width.val ∧
        reduces width.val (B.drop p.2.2.val) zm = R) ∧
      (p.2.1 = false → R = false))
  · rintro ⟨Y, d, k⟩ ⟨hk, hd, hdf⟩
    dsimp only at hk hd hdf ⊢
    unfold eval.query.hnf.reduces_loop0.body
    cases d with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine spec_bind (reduces_false_loop_spec width Y) ?_
      rintro b rfl
      rw [spec_ok]
      exact (hdf rfl).symm
    | true =>
      obtain ⟨zm, hz, hzl, hzR⟩ := hd rfl
      simp only [↓reduceIte]
      split_ifs with hlt
      · have hlt' : k.val < B.length := by
          have : k.val < basis.val.length := by scalar_tac
          omega
        have hP : PivotRep (basis.val[k.val]'(by omega)) B[k.val] :=
          (List.forall₂_iff_get.mp hB).2 k.val (by omega) hlt'
        rw [slice_index_ok (x := basis.val[k.val]'(by omega)) (List.getElem?_eq_getElem _),
          bind_ok]
        rw [reduces_drop hlt'] at hzR
        set p := basis.val[k.val]'(by omega)
        set P := B[k.val]
        obtain ⟨hpc, hpr⟩ := hP
        obtain ⟨hPc, hP0, hPl⟩ := hBp P (List.getElem_mem _)
        obtain ⟨x, hx, hxv⟩ := rowRep_get hz (i := P.column) (by omega)
        rw [← hpc] at hx
        rw [vec_index_ok hx, bind_ok]
        obtain ⟨w, hw, hwv⟩ := rowRep_get hpr (i := P.column) (by omega)
        rw [← hpc] at hw
        rw [vec_index_ok hw, bind_ok]
        refine spec_bind (divide_spec hxv hwv hP0) ?_
        rintro (dv | s) hdv
        swap
        · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, res_err, spec_ok]
          exact hdv
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨hdq, hdr⟩ := hdv
        obtain ⟨b, hb, hbv⟩ := spec_imp_exists (is_zero_spec hdr)
        rw [hb, bind_ok]
        by_cases hbz : b = true
        · have hm := hbv.mp hbz
          rw [ite_eq_left_of_eq_true _ _ (eq_true hm)] at hzR
          simp only [hbz, ↓reduceIte]
          refine spec_bind (minus_multiple_spec (alloc.vec.Vec.deref Y)
            dv.quotient (alloc.vec.Vec.deref p.row) width (ra := zm) (rb := P.row)
            (by simpa using hz) hdq (by simpa using hpr) (by omega) (by omega)) ?_
          rintro (y1 | s) hy1v
          swap
          · simp only [bind_ok, res_err, spec_ok]
            exact hy1v
          simp only [bind_ok]
          obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
          rw [hk1, bind_ok, spec_ok]
          have hk1' : k1.val = k.val + 1 := by simpa using hk1v
          refine ⟨⟨by simp only; omega, fun _ => ⟨_, hy1v, minusMultiple_length _ _ _ _, ?_⟩,
            fun h => by simp at h⟩, ?_⟩
          · simp only
            rw [hk1']
            exact hzR
          · simp only [↓reduceIte]
            omega
        · have hm : ¬ entry zm P.column % entry P.row P.column = 0 :=
            fun h => hbz (hbv.mpr h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hm)] at hzR
          simp only [hbz, Bool.false_eq_true, ↓reduceIte, spec_ok]
          refine ⟨⟨hk, fun h => by simp at h, fun _ => hzR.symm⟩, ?_⟩
          omega
      · have hk' : k.val = B.length := by
          have : basis.val.length ≤ k.val := by scalar_tac
          omega
        rw [hk', List.drop_length] at hzR
        refine spec_bind (reduces_zero_loop_spec width Y hz hzl) ?_
        intro b hb
        rw [spec_ok]
        show b = R
        rw [← hzR]
        apply Bool.eq_iff_iff.mpr
        rw [hb, reduces_nil_iff]
  · exact ⟨hi, fun _ => ⟨ym, hy, hyl, hR⟩, fun h => by simp at h⟩

/-- The pivots of a Hermite normal form that `reduces` may take: each before the width, not zero
at its column, and of the width. -/
def BasisOk (n : Nat) (B : List Pivot) : Prop :=
  ∀ P ∈ B, P.column < n ∧ entry P.row P.column ≠ 0 ∧ P.row.length = n

/-- `reduces`: the Lean `reduces` of the basis and the copied vector, or it stops for the indices.
The vector must have the width (the Rust panics otherwise). -/
theorem reduces_spec (basis : Slice eval.query.hnf.Pivot) (x : Slice eval.query.hnf.Integer)
    (width : Usize) {B : List Pivot} {xm : List Int} (hB : List.Forall₂ PivotRep basis.val B)
    (hBp : BasisOk width.val B) (hx : RowRep x.val xm) (hxl : xm.length = width.val) :
    eval.query.hnf.reduces basis x width ⦃ r =>
      IndexOr (fun b => b = reduces width.val B (copied width.val xm)) r ⦄ := by
  unfold eval.query.hnf.reduces
  rw [check_width_spec x width (by rw [rowRep_length hx, hxl]), bind_ok]
  obtain ⟨y, hy, hyv⟩ := spec_imp_exists (copied_spec x width hx (by omega))
  rw [hy, bind_ok]
  have h0 : (0#usize : Usize).val = 0 := by simp
  exact reduces_loop0_spec basis width hB hBp
    (reduces width.val B (copied width.val xm)) y 0#usize (ym := copied width.val xm)
    (by simp) hyv (copied_length _ _) (by rw [h0, List.drop_zero])

/-! ## `member` -/

/-- `member`: the Lean `member`, or it stops for the indices. The vectors must have the width of
the vector (the Rust panics otherwise). -/
theorem member_spec (vectors : Slice (alloc.vec.Vec eval.query.hnf.Integer))
    (x : Slice eval.query.hnf.Integer) {V : List (List Int)} {xm : List Int}
    (hV : RowsRep vectors.val V) (hx : RowRep x.val xm) (hVl : ∀ r ∈ V, r.length = xm.length) :
    eval.query.hnf.member vectors x ⦃ r => IndexOr (fun b => b = member V xm) r ⦄ := by
  unfold eval.query.hnf.member
  dsimp only
  have hw : (Slice.len x).val = xm.length := by simp [rowRep_length hx]
  refine spec_bind (hnf_spec vectors (Slice.len x) hV (by rw [hw]; exact hVl)) ?_
  rintro (v | s) hv
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, res_err, spec_ok]
    exact hv
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hvP, hvl⟩ := hv
  rw [hw] at hvP hvl
  obtain ⟨hpw, hp⟩ := hnf_echelon xm.length V
  have hBp : BasisOk (Slice.len x).val (hnf xm.length V) := by
    rw [hw]
    intro P hP
    exact ⟨(hp P hP).1, ne_of_gt (hp P hP).2.1, hvl P hP⟩
  have := reduces_spec (alloc.vec.Vec.deref v) x (Slice.len x) (B := hnf xm.length V)
    (by simpa using hvP) hBp hx (by rw [hw])
  rw [hw] at this
  exact this

/-- `member` decides the integer span, or it stops for the indices. -/
theorem member_iff_span (vectors : Slice (alloc.vec.Vec eval.query.hnf.Integer))
    (x : Slice eval.query.hnf.Integer) {V : List (List Int)} {xm : List Int}
    (hV : RowsRep vectors.val V) (hx : RowRep x.val xm) (hVl : ∀ r ∈ V, r.length = xm.length) :
    eval.query.hnf.member vectors x ⦃ r => IndexOr (fun b => b = true ↔
      vec xm.length xm ∈
        Submodule.span ℤ (Set.range fun i : Fin V.length => vec xm.length V[i])) r ⦄ := by
  refine spec_mono (member_spec vectors x hV hx hVl) ?_
  rintro (b | s) hr
  · show _ ↔ _
    rw [show b = _ from hr]
    exact Lemma.Ir.Hnf.member_iff V xm
  · exact hr

end Lemma.Link.QueryHnf
