module
public import Proofs.Query.RustHnf

/-! The Hermite normal form of `engine/src/core/eval/query/hnf.rs`:
`hnf` refines the Lean `hnf` of `Specification/Ir/Hnf.lean` (its copy of the vectors, then the
column loop of `RustHnf.lean`), `reduces` refines the Lean `reduces` on the copied row, and `member`
refines the Lean `member` (`member_spec`), so it decides the integer span (`Hnf.member_iff`) and gives the shaped amounts of `Ctx.Consults` through `Hnf.nameable_iff`. Each
gives that value or stops for the indices, when the integers it meets have no room (`IndexOr`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryHnf

open plan.occurrences.Direct.Insts Lemma.Ir.Hnf Lemma.Link.HeapSpec

/-! ## `hnf` -/

/-- The loop of `hnf` that copies the vectors, each of the width. -/
theorem hnf_copy_loop_spec (vectors : Slice (alloc.vec.Vec eval.query.hnf.Integer)) (width : Usize)
    {V : List (List Int)} (hV : RowsRep vectors.val V) (hVl : ∀ r ∈ V, r.length = width.val)
    (rest : alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer)) (i : Usize)
    (hi : i.val ≤ V.length) (h : RowsRep rest.val (V.take i.val)) :
    eval.query.hnf.copy_matrix_loop (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () vectors width rest i ⦃ r => ∃ out, r.1 = .Ok out ∧ RowsRep out.val V ⦄ := by
  unfold eval.query.hnf.copy_matrix_loop
  have hlen := hV.length_eq
  apply loop.spec_decr_nat
    (measure := fun p : plan.occurrences.Direct × alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer) × Usize =>
      V.length - p.2.2.val)
    (inv := fun p => p.2.2.val ≤ V.length ∧ RowsRep p.2.1.val (V.take p.2.2.val))
  · rintro ⟨⟨⟩, o, j⟩ ⟨hj, ho⟩
    dsimp only at hj ho ⊢
    unfold eval.query.hnf.copy_matrix_loop.body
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
        rw [deref_val, rowRep_length hv]; exact hVl _ (List.getElem_mem _)), bind_ok]
      have len := hVl _ (List.getElem_mem hlt')
      obtain ⟨⟨r,⟨⟩⟩,call,row,eq,hrow⟩ := spec_imp_exists (copied_spec
        (alloc.vec.Vec.deref (vectors.val[j.val]'(by omega))) width (ra := V[j.val])
        (by simpa using hv) len.ge)
      dsimp only at eq
      subst r
      rw [copied_eq len] at hrow
      simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      have hol : o.val.length < Usize.max := by
        have h1 := ho.length_eq
        rw [List.length_take] at h1
        have := vectors.property
        scalar_tac
      obtain ⟨o1, ho1, ho1v⟩ := Lemma.Link.gv_push_ok o row hol
      rw [ho1, bind_ok]
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      rw [hj1, bind_ok, spec_ok]
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
      simp only
      rw [ho1v, hj1', List.take_add_one, List.getElem?_eq_getElem hlt']
      exact List.rel_append ho (List.Forall₂.cons hrow List.Forall₂.nil)
    · rw [spec_ok]
      have hj' : j.val = V.length := by
        have : vectors.val.length ≤ j.val := by scalar_tac
        omega
      rw [hj', List.take_length] at ho
      exact ⟨o,rfl,ho⟩
  · exact ⟨hi, h⟩

/-- `hnf`: the Lean `hnf`, rows of the width, or it stops for the indices. The vectors must have
the width (the Rust panics otherwise). -/
theorem try_hnf_spec (vectors : Slice (alloc.vec.Vec eval.query.hnf.Integer)) (width : Usize)
    {V : List (List Int)} (hV : RowsRep vectors.val V) (hVl : ∀ r ∈ V, r.length = width.val) :
    eval.query.hnf.try_hnf (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () vectors width ⦃ r => IndexOr (fun v =>
      List.Forall₂ PivotRep v.val (hnf width.val V) ∧
        ∀ P ∈ hnf width.val V, P.row.length = width.val) r.1 ⦄ := by
  obtain ⟨⟨r,⟨⟩⟩,call,rest,eq,hrv⟩ := spec_imp_exists (hnf_copy_loop_spec vectors width hV hVl
    (alloc.vec.Vec.new _) 0#usize (by simp) (by simp [RowsRep, alloc.vec.Vec.new]))
  dsimp only at eq
  subst r
  simp only [eval.query.hnf.try_hnf,eval.query.hnf.copy_matrix,Lemma_irPlanPremisesTableBuffer, Lemma_irPlanPremisesTableBuffer.fresh, uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,call]
  have h0 : (0#usize : Usize).val = 0 := by simp
  have := columns_loop_spec width rest (alloc.vec.Vec.new eval.query.hnf.Pivot) 0#usize
    (R := V) (D := []) (by simp) hrv (by simp [alloc.vec.Vec.new]) hVl (by simp) (by simp)
  rw [h0] at this
  exact this

theorem hnf_spec (vectors : Slice (alloc.vec.Vec eval.query.hnf.Integer)) (width : Usize)
    {V : List (List Int)} (hV : RowsRep vectors.val V) (hVl : ∀ r ∈ V, r.length = width.val) :
    eval.query.hnf.hnf vectors width ⦃ r => IndexOr (fun v =>
      List.Forall₂ PivotRep v.val (hnf width.val V) ∧
        ∀ P ∈ hnf width.val V, P.row.length = width.val) r ⦄ := by
  obtain ⟨⟨r,⟨⟩⟩,call,post⟩ := spec_imp_exists (try_hnf_spec vectors width hV hVl)
  simpa [eval.query.hnf.hnf,call,uncurry,bind_ok,spec_ok] using post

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
    eval.query.hnf.is_zero_row (alloc.vec.Vec.deref y) width ⦃ r =>
      r = true ↔ ∀ k < width.val, entry ym k = 0 ⦄ := by
  unfold eval.query.hnf.is_zero_row eval.query.hnf.is_zero_row_loop
  apply loop.spec_decr_nat
    (measure := fun p : Bool × Usize => width.val - p.2.val)
    (inv := fun p => p.2.val ≤ width.val ∧ (p.1 = true ↔ ∀ k < p.2.val, entry ym k = 0))
  · rintro ⟨d, j⟩ ⟨hj, hd⟩
    dsimp only at hj hd ⊢
    unfold eval.query.hnf.is_zero_row_loop.body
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
        rw [slice_index_ok (by simpa using hx : (alloc.vec.Vec.deref y).val[j.val]? = some x), bind_ok]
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

theorem reduces_nil_iff (n : Nat) (y : List Int) :
    reduces n [] y = true ↔ ∀ k < n, entry y k = 0 := by
  simp [reduces]

theorem reduce_target_spec {Y : alloc.vec.Vec eval.query.hnf.Integer}
    {p : eval.query.hnf.Pivot} {P : Pivot} {zm : List Int} {width : Usize}
    (hP : PivotRep p P) (hPc : P.column < width.val) (hP0 : entry P.row P.column ≠ 0)
    (hPl : P.row.length = width.val) (hz : RowRep Y.val zm) (hzl : zm.length = width.val) :
    eval.query.hnf.reduce_target (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () Y p width ⦃ r => IndexOr (fun v =>
      (v.2 = true ↔ entry zm P.column % entry P.row P.column = 0) ∧
      (v.2 = true → RowRep v.1.val (minusMultiple width.val zm
        (entry zm P.column / entry P.row P.column) P.row))) r.1 ⦄ := by
  unfold eval.query.hnf.reduce_target
  obtain ⟨hpc, hpr⟩ := hP
  obtain ⟨x, hx, hxv⟩ := rowRep_get hz (i := P.column) (by omega)
  rw [← hpc] at hx
  rw [vec_index_ok hx, bind_ok]
  obtain ⟨w, hw, hwv⟩ := rowRep_get hpr (i := P.column) (by omega)
  rw [← hpc] at hw
  rw [vec_index_ok hw, bind_ok]
  refine spec_bind (try_divide_spec hxv hwv hP0) ?_
  rintro ⟨dv | s,⟨⟩⟩ hdv
  swap
  · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
    exact hdv
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hdq, hdr⟩ := hdv
  obtain ⟨b, hb, hbv⟩ := spec_imp_exists (is_zero_spec hdr)
  rw [hb, bind_ok]
  by_cases hbz : b = true
  · have hm := hbv.mp hbz
    simp only [hbz, ↓reduceIte]
    refine spec_bind (minus_multiple_spec (alloc.vec.Vec.deref Y)
      dv.quotient (alloc.vec.Vec.deref p.row) width (ra := zm) (rb := P.row)
      (by simpa using hz) hdq (by simpa using hpr) (by omega) (by omega)) ?_
    rintro ⟨y1 | s,⟨⟩⟩ hy1v
    swap
    · simp only [uncurry,bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
      exact hy1v
    simp only [uncurry,bind_ok]
    rw [spec_ok]
    exact ⟨iff_of_true rfl hm,fun _ => hy1v⟩
  · simp only [hbz,Bool.false_eq_true,↓reduceIte,spec_ok]
    exact ⟨iff_of_false Bool.false_ne_true (fun h => hbz (hbv.mpr h)),fun h => by contradiction⟩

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
    eval.query.hnf.try_reduces_loop (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () basis width y true i ⦃ r => IndexOr (fun b => b = R) r.1 ⦄ := by
  unfold eval.query.hnf.try_reduces_loop
  have hlen := hB.length_eq
  apply loop.spec_decr_nat
    (measure := fun q : plan.occurrences.Direct × alloc.vec.Vec eval.query.hnf.Integer × Bool × Usize =>
      let p := q.2; B.length - p.2.2.val + (if p.2.1 = true then 1 else 0))
    (inv := fun q => let p := q.2; p.2.2.val ≤ B.length ∧
      (p.2.1 = true → ∃ zm, RowRep p.1.val zm ∧ zm.length = width.val ∧
        reduces width.val (B.drop p.2.2.val) zm = R) ∧
      (p.2.1 = false → R = false))
  · rintro ⟨⟨⟩, Y, d, k⟩ ⟨hk, hd, hdf⟩
    dsimp only at hk hd hdf ⊢
    unfold eval.query.hnf.try_reduces_loop.body
    cases d with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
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
        obtain ⟨hPc,hP0,hPl⟩ := hBp P (List.getElem_mem _)
        refine spec_bind (reduce_target_spec hP hPc hP0 hPl hz hzl) ?_
        rintro ⟨⟨next,b⟩ | stop,⟨⟩⟩ post
        swap
        · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
            Lemma.Link.WorldId.from_err,spec_ok]
          exact post
        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
        obtain ⟨divides,rep⟩ := post
        obtain ⟨k1,hk1,hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
        rw [hk1,bind_ok,spec_ok]
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        cases b with
        | true =>
          rw [ite_eq_left (divides.mp rfl)] at hzR
          refine ⟨⟨by simp only; omega, fun _ => ⟨_, rep rfl, minusMultiple_length _ _ _ _, ?_⟩,
            fun h => by simp at h⟩, ?_⟩
          · simp only
            rw [hk1']
            exact hzR
          · simp only [↓reduceIte]
            omega
        | false =>
          rw [ite_eq_right (fun h => Bool.false_ne_true (divides.mpr h))] at hzR
          refine ⟨⟨by simp only; omega, fun h => by simp at h,fun _ => hzR.symm⟩,?_⟩
          simp only [Bool.false_eq_true,↓reduceIte]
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
theorem try_reduces_spec (basis : Slice eval.query.hnf.Pivot) (x : Slice eval.query.hnf.Integer)
    (width : Usize) {B : List Pivot} {xm : List Int} (hB : List.Forall₂ PivotRep basis.val B)
    (hBp : BasisOk width.val B) (hx : RowRep x.val xm) (hxl : xm.length = width.val) :
    eval.query.hnf.try_reduces (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () basis x width ⦃ r =>
      IndexOr (fun b => b = reduces width.val B (copied width.val xm)) r.1 ⦄ := by
  unfold eval.query.hnf.try_reduces
  rw [check_width_spec x width (by rw [rowRep_length hx, hxl]), bind_ok]
  obtain ⟨⟨r,⟨⟩⟩,hy,y,eq,hyv⟩ := spec_imp_exists (copied_spec x width hx (by omega))
  dsimp only at eq
  subst r
  simp only [hy,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  have h0 : (0#usize : Usize).val = 0 := by simp
  exact reduces_loop0_spec basis width hB hBp
    (reduces width.val B (copied width.val xm)) y 0#usize (ym := copied width.val xm)
    (by simp) hyv (copied_length _ _) (by rw [h0, List.drop_zero])

theorem reduces_spec (basis : Slice eval.query.hnf.Pivot) (x : Slice eval.query.hnf.Integer)
    (width : Usize) {B : List Pivot} {xm : List Int} (hB : List.Forall₂ PivotRep basis.val B)
    (hBp : BasisOk width.val B) (hx : RowRep x.val xm) (hxl : xm.length = width.val) :
    eval.query.hnf.reduces basis x width ⦃ r =>
      IndexOr (fun b => b = reduces width.val B (copied width.val xm)) r ⦄ := by
  obtain ⟨⟨r,⟨⟩⟩,call,post⟩ := spec_imp_exists (try_reduces_spec basis x width hB hBp hx hxl)
  simpa [eval.query.hnf.reduces,call,uncurry,bind_ok,spec_ok] using post

/-! ## `member` -/

/-- `member`: the Lean `member`, or it stops for the indices. The vectors must have the width of
the vector (the Rust panics otherwise). -/
theorem try_member_spec (vectors : Slice (alloc.vec.Vec eval.query.hnf.Integer))
    (x : Slice eval.query.hnf.Integer) {V : List (List Int)} {xm : List Int}
    (hV : RowsRep vectors.val V) (hx : RowRep x.val xm) (hVl : ∀ r ∈ V, r.length = xm.length) :
    eval.query.hnf.try_member (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () vectors x ⦃ r => IndexOr (fun b => b = member V xm) r.1 ⦄ := by
  unfold eval.query.hnf.try_member
  dsimp only
  have hw : (Slice.len x).val = xm.length := by simp [rowRep_length hx]
  refine spec_bind (try_hnf_spec vectors (Slice.len x) hV (by rw [hw]; exact hVl)) ?_
  rintro ⟨v | s,⟨⟩⟩ hv
  swap
  · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
    exact hv
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hvP, hvl⟩ := hv
  rw [hw] at hvP hvl
  obtain ⟨hpw, hp⟩ := hnf_echelon xm.length V
  have hBp : BasisOk (Slice.len x).val (hnf xm.length V) := by
    rw [hw]
    intro P hP
    exact ⟨(hp P hP).1, ne_of_gt (hp P hP).2.1, hvl P hP⟩
  have := try_reduces_spec (alloc.vec.Vec.deref v) x (Slice.len x) (B := hnf xm.length V)
    (by simpa using hvP) hBp hx (by rw [hw])
  rw [hw] at this
  exact this

theorem member_spec (vectors : Slice (alloc.vec.Vec eval.query.hnf.Integer))
    (x : Slice eval.query.hnf.Integer) {V : List (List Int)} {xm : List Int}
    (hV : RowsRep vectors.val V) (hx : RowRep x.val xm) (hVl : ∀ r ∈ V, r.length = xm.length) :
    eval.query.hnf.member vectors x ⦃ r => IndexOr (fun b => b = member V xm) r ⦄ := by
  obtain ⟨⟨r,⟨⟩⟩,call,post⟩ := spec_imp_exists (try_member_spec vectors x hV hx hVl)
  simpa [eval.query.hnf.member,call,uncurry,bind_ok,spec_ok] using post

end Lemma.Link.QueryHnf
