module
public import Proofs.Query.RustHnf

/-! The Hermite normal form of `engine/src/core/eval/query/hnf.rs`:
`hnf` refines the Lean `hnf` of `Specification/Ir/Hnf.lean` (its copy of the vectors, then the
column loop of `RustHnf.lean`), `reduces` refines the Lean `reduces` on the copied row, and `member`
refines the Lean `member` (`member_spec`), so it decides the integer span (`member_iff_span`, from
`Hnf.member_iff`) and gives the shaped amounts of `Ctx.Consults` through `Hnf.nameable_iff`.

The room is `MemberRoom`: every row that the Lean `member` meets has entries whose magnitudes have
at most `roomLimbs` limbs. It is a premise; planning bounds it (`Program.HnfRoom`). -/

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

/-- `hnf`: the Lean `hnf`, rows of the width. The vectors must have the width (the Rust panics
otherwise), and every row that the Lean `hnf` meets must be `Roomy`. -/
@[step]
theorem hnf_spec (vectors : Slice (alloc.vec.Vec eval.query.hnf.Integer)) (width : Usize)
    {V : List (List Int)} (hV : RowsRep vectors.val V) (hVl : ∀ r ∈ V, r.length = width.val)
    (hroom : RowsRoomy (hnfRows width.val V)) :
    eval.query.hnf.hnf vectors width ⦃ r =>
      List.Forall₂ PivotRep r.val (hnf width.val V) ∧
        ∀ P ∈ hnf width.val V, P.row.length = width.val ⦄ := by
  unfold eval.query.hnf.hnf
  dsimp only
  obtain ⟨rest, hr, hrv⟩ := spec_imp_exists (hnf_copy_loop_spec vectors width hV hVl
    (alloc.vec.Vec.with_capacity _ (Slice.len vectors)) 0#usize (by simp) (by simp [RowsRep, alloc.vec.Vec.with_capacity]))
  rw [hr, bind_ok]
  have h0 : (0#usize : Usize).val = 0 := by simp
  have := columns_loop_spec width rest (alloc.vec.Vec.new eval.query.hnf.Pivot) 0#usize
    (R := V) (D := []) (by simp) hrv (by simp [alloc.vec.Vec.new]) hVl (by simp) (by simp)
    (by rw [h0]; exact hroom)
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

theorem reducesRows_drop {n : Nat} {B : List Pivot} {i : Nat} (hi : i < B.length) (y : List Int) :
    reducesRows n (B.drop i) y = y :: B[i].row ::
      (if entry y B[i].column % entry B[i].row B[i].column = 0 then
        reducesRows n (B.drop (i + 1))
          (minusMultiple n y (entry y B[i].column / entry B[i].row B[i].column) B[i].row)
      else []) := by
  rw [List.drop_eq_getElem_cons hi]
  rfl

theorem reduces_nil_iff (n : Nat) (y : List Int) :
    reduces n [] y = true ↔ ∀ k < n, entry y k = 0 := by
  simp [reduces]

/-- What the first loop of `reduces` leaves: when the vector still divides, a row whose zeroness is
the answer `R`; otherwise the answer is `false`. -/
def ReducesLeft (n : Nat) (R : Bool) (r : alloc.vec.Vec eval.query.hnf.Integer × Bool) : Prop :=
  (r.2 = true → ∃ ym, RowRep r.1.val ym ∧ ym.length = n ∧ reduces n [] ym = R) ∧
    (r.2 = false → R = false)

/-- The first loop of `reduces`: in column order, the entry at each pivot is divided by the pivot,
and the vector less that multiple of the row goes on while the remainder is zero. -/
theorem reduces_loop0_spec (basis : Slice eval.query.hnf.Pivot) (width : Usize) {B : List Pivot}
    (hB : List.Forall₂ PivotRep basis.val B)
    (hBp : ∀ P ∈ B, P.column < width.val ∧ entry P.row P.column ≠ 0 ∧
      P.row.length = width.val)
    (R : Bool) (y : alloc.vec.Vec eval.query.hnf.Integer) (i : Usize) {ym : List Int}
    (hi : i.val ≤ B.length) (hy : RowRep y.val ym) (hyl : ym.length = width.val)
    (hR : reduces width.val (B.drop i.val) ym = R)
    (hroom : RowsRoomy (reducesRows width.val (B.drop i.val) ym)) :
    eval.query.hnf.reduces_loop0 basis width y true i ⦃ r => ReducesLeft width.val R r ⦄ := by
  unfold eval.query.hnf.reduces_loop0
  have hlen := hB.length_eq
  apply loop.spec_decr_nat
    (measure := fun p : alloc.vec.Vec eval.query.hnf.Integer × Bool × Usize =>
      B.length - p.2.2.val + (if p.2.1 = true then 1 else 0))
    (inv := fun p => p.2.2.val ≤ B.length ∧
      (p.2.1 = true → ∃ zm, RowRep p.1.val zm ∧ zm.length = width.val ∧
        reduces width.val (B.drop p.2.2.val) zm = R ∧
        RowsRoomy (reducesRows width.val (B.drop p.2.2.val) zm)) ∧
      (p.2.1 = false → R = false))
  · rintro ⟨Y, d, k⟩ ⟨hk, hd, hdf⟩
    dsimp only at hk hd hdf ⊢
    unfold eval.query.hnf.reduces_loop0.body
    cases d with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨fun h => (Bool.false_ne_true h).elim, fun _ => hdf rfl⟩
    | true =>
      obtain ⟨zm, hz, hzl, hzR, hzr⟩ := hd rfl
      simp only [↓reduceIte]
      split_ifs with hlt
      · have hlt' : k.val < B.length := by
          have : k.val < basis.val.length := by scalar_tac
          omega
        have hP : PivotRep (basis.val[k.val]'(by omega)) B[k.val] :=
          (List.forall₂_iff_get.mp hB).2 k.val (by omega) hlt'
        rw [slice_index_ok (x := basis.val[k.val]'(by omega)) (List.getElem?_eq_getElem _),
          bind_ok]
        rw [reducesRows_drop hlt'] at hzr
        rw [reduces_drop hlt'] at hzR
        set p := basis.val[k.val]'(by omega)
        set P := B[k.val]
        obtain ⟨hpc, hpr⟩ := hP
        obtain ⟨hPc, hP0, hPl⟩ := hBp P (List.getElem_mem _)
        have hyr : ∀ z ∈ zm, Roomy z := hzr zm (by simp)
        have hpr' : ∀ z ∈ P.row, Roomy z := hzr P.row (by simp)
        obtain ⟨x, hx, hxv⟩ := rowRep_get hz (i := P.column) (by omega)
        rw [← hpc] at hx
        rw [vec_index_ok hx, bind_ok]
        obtain ⟨w, hw, hwv⟩ := rowRep_get hpr (i := P.column) (by omega)
        rw [← hpc] at hw
        rw [vec_index_ok hw, bind_ok]
        have hxr : Roomy (entry zm P.column) := by
          rw [entry_eq (by omega)]; exact hyr _ (List.getElem_mem _)
        have hxl := hxv.length_room hxr
        have hl := roomLimbs_lt
        obtain ⟨dv, hdv, hdq, hdr⟩ := spec_imp_exists (divide_spec hxv hwv hP0 (by omega))
        rw [hdv, bind_ok]
        obtain ⟨b, hb, hbv⟩ := spec_imp_exists (is_zero_spec hdr)
        rw [hb, bind_ok]
        by_cases hbz : b = true
        · have hm := hbv.mp hbz
          rw [ite_eq_left_of_eq_true _ _ (eq_true hm)] at hzR hzr
          simp only [hbz, ↓reduceIte]
          obtain ⟨y1, hy1, hy1v⟩ := spec_imp_exists (minus_multiple_spec (alloc.vec.Vec.deref Y)
            dv.quotient (alloc.vec.Vec.deref p.row) width (ra := zm) (rb := P.row)
            (by simpa using hz) hdq (by simpa using hpr) (by omega) (by omega) hyr
            (roomy_ediv hxr) hpr')
          rw [hy1, bind_ok]
          obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
          rw [hk1, bind_ok, spec_ok]
          have hk1' : k1.val = k.val + 1 := by simpa using hk1v
          refine ⟨⟨by simp only; omega, fun _ => ⟨_, hy1v, minusMultiple_length _ _ _ _, ?_, ?_⟩,
            fun h => by simp at h⟩, ?_⟩
          · simp only
            rw [hk1']
            exact hzR
          · simp only
            rw [hk1']
            exact fun r h => hzr r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
          · simp only [↓reduceIte]
            omega
        · have hm : ¬ entry zm P.column % entry P.row P.column = 0 :=
            fun h => hbz (hbv.mpr h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hm)] at hzR
          simp only [hbz, Bool.false_eq_true, ↓reduceIte, spec_ok]
          refine ⟨⟨hk, fun h => by simp at h, fun _ => hzR.symm⟩, ?_⟩
          omega
      · rw [spec_ok]
        have hk' : k.val = B.length := by
          have : basis.val.length ≤ k.val := by scalar_tac
          omega
        rw [hk', List.drop_length] at hzR
        exact ⟨fun _ => ⟨zm, hz, hzl, hzR⟩, fun h => by simp at h⟩
  · exact ⟨hi, fun _ => ⟨ym, hy, hyl, hR, hroom⟩, fun h => by simp at h⟩

/-- The second loop of `reduces`: whether the row is zero, when the vector still divides. -/
theorem reduces_loop1_spec (width : Usize) (y : alloc.vec.Vec eval.query.hnf.Integer)
    {ym : List Int} (hy : RowRep y.val ym) (hyl : ym.length = width.val) :
    eval.query.hnf.reduces_loop1 width y true 0#usize ⦃ r =>
      r = true ↔ ∀ k < width.val, entry ym k = 0 ⦄ := by
  unfold eval.query.hnf.reduces_loop1
  apply loop.spec_decr_nat
    (measure := fun p : Bool × Usize => width.val - p.2.val)
    (inv := fun p => p.2.val ≤ width.val ∧ (p.1 = true ↔ ∀ k < p.2.val, entry ym k = 0))
  · rintro ⟨d, j⟩ ⟨hj, hd⟩
    dsimp only at hj hd ⊢
    unfold eval.query.hnf.reduces_loop1.body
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

/-- The second loop of `reduces` when the vector does not divide: false. -/
theorem reduces_loop1_false (width : Usize) (y : alloc.vec.Vec eval.query.hnf.Integer) :
    eval.query.hnf.reduces_loop1 width y false 0#usize ⦃ r => r = false ⦄ := by
  unfold eval.query.hnf.reduces_loop1
  apply loop.spec_decr_nat (measure := fun _ : Bool × Usize => 0) (inv := fun p => p.1 = false)
  · rintro ⟨d, j⟩ hd
    dsimp only at hd
    subst hd
    unfold eval.query.hnf.reduces_loop1.body
    simp
  · rfl

/-- The pivots of a Hermite normal form that `reduces` may take: each before the width, not zero
at its column, and of the width. -/
def BasisOk (n : Nat) (B : List Pivot) : Prop :=
  ∀ P ∈ B, P.column < n ∧ entry P.row P.column ≠ 0 ∧ P.row.length = n

/-- `reduces`: the Lean `reduces` of the basis and the copied vector. The vector must have the
width (the Rust panics otherwise), and every row that the Lean `reduces` meets must be `Roomy`. -/
@[step]
theorem reduces_spec (basis : Slice eval.query.hnf.Pivot) (x : Slice eval.query.hnf.Integer)
    (width : Usize) {B : List Pivot} {xm : List Int} (hB : List.Forall₂ PivotRep basis.val B)
    (hBp : BasisOk width.val B) (hx : RowRep x.val xm) (hxl : xm.length = width.val)
    (hroom : RowsRoomy (reducesRows width.val B (copied width.val xm))) :
    eval.query.hnf.reduces basis x width ⦃ r => r = reduces width.val B (copied width.val xm) ⦄ := by
  unfold eval.query.hnf.reduces
  rw [check_width_spec x width (by rw [rowRep_length hx, hxl]), bind_ok]
  obtain ⟨y, hy, hyv⟩ := spec_imp_exists (copied_spec x width hx (by omega))
  rw [hy, bind_ok]
  have h0 : (0#usize : Usize).val = 0 := by simp
  obtain ⟨⟨y1, d⟩, hl, hlv⟩ := spec_imp_exists (reduces_loop0_spec basis width hB hBp
    (reduces width.val B (copied width.val xm)) y 0#usize (ym := copied width.val xm)
    (by simp) hyv (copied_length _ _) (by rw [h0, List.drop_zero])
    (by rw [h0, List.drop_zero]; exact hroom))
  rw [hl, bind_ok]
  obtain ⟨hT, hF⟩ := hlv
  cases d with
  | true =>
    obtain ⟨ym, hym, hyml, hymR⟩ := hT rfl
    refine spec_mono (reduces_loop1_spec width y1 hym hyml) ?_
    intro r hr
    rw [← hymR]
    apply Bool.eq_iff_iff.mpr
    rw [hr, reduces_nil_iff]
  | false =>
    refine spec_mono (reduces_loop1_false width y1) ?_
    intro r hr
    rw [hr, hF rfl]

/-! ## `member` -/

/-- `member`: the Lean `member`. The vectors must have the width of the vector (the Rust panics
otherwise), and `MemberRoom` bounds the limbs of the magnitudes. -/
@[step]
theorem member_spec (vectors : Slice (alloc.vec.Vec eval.query.hnf.Integer))
    (x : Slice eval.query.hnf.Integer) {V : List (List Int)} {xm : List Int}
    (hV : RowsRep vectors.val V) (hx : RowRep x.val xm) (hVl : ∀ r ∈ V, r.length = xm.length)
    (hroom : MemberRoom V xm) :
    eval.query.hnf.member vectors x ⦃ r => r = member V xm ⦄ := by
  unfold eval.query.hnf.member
  dsimp only
  have hw : (Slice.len x).val = xm.length := by simp [rowRep_length hx]
  obtain ⟨v, hv, hvP, hvl⟩ := spec_imp_exists (hnf_spec vectors (Slice.len x) hV
    (by rw [hw]; exact hVl) (by rw [hw]; exact hroom.1))
  rw [hv, bind_ok]
  rw [hw] at hvP hvl
  obtain ⟨hpw, hp⟩ := hnf_echelon xm.length V
  have hBp : BasisOk (Slice.len x).val (hnf xm.length V) := by
    rw [hw]
    intro P hP
    exact ⟨(hp P hP).1, ne_of_gt (hp P hP).2.1, hvl P hP⟩
  have := reduces_spec (alloc.vec.Vec.deref v) x (Slice.len x) (B := hnf xm.length V)
    (by simpa using hvP) hBp hx (by rw [hw]) (by rw [hw]; exact hroom.2)
  rw [hw] at this
  exact this

/-- `member` decides the integer span. -/
theorem member_iff_span (vectors : Slice (alloc.vec.Vec eval.query.hnf.Integer))
    (x : Slice eval.query.hnf.Integer) {V : List (List Int)} {xm : List Int}
    (hV : RowsRep vectors.val V) (hx : RowRep x.val xm) (hVl : ∀ r ∈ V, r.length = xm.length)
    (hroom : MemberRoom V xm) :
    eval.query.hnf.member vectors x ⦃ r => r = true ↔
      vec xm.length xm ∈
        Submodule.span ℤ (Set.range fun i : Fin V.length => vec xm.length V[i]) ⦄ := by
  refine spec_mono (member_spec vectors x hV hx hVl hroom) ?_
  intro r hr
  rw [hr]
  exact Lemma.Ir.Hnf.member_iff V xm

end Lemma.Link.QueryHnf
