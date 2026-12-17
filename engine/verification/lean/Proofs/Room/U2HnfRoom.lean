module
public import Proofs.Room.U1Roomy

/-! `eval::query::hnf::member_room` decides `Hnf.MemberRoom` (`member_room_spec`): `hnf_room` decides
`RowsRoomy` of the rows of the Lean `hnf` (`hnfRows`) and, when they are, gives the pivots of the
Lean `hnf`; `reduces_room` decides `RowsRoomy` of the rows of the Lean `reduces` (`reducesRows`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.RoomUnit

open Lemma.Ir.Hnf Lemma.Link.HeapSpec Lemma.Link.QueryHnf

/-- The first row of the pair of `euclid` is one of its rows. -/
theorem euclid_fst_mem (n col : Nat) :
    ∀ (k : Nat) (a b : List Int), (entry b col).natAbs = k →
      (euclid n col a b).1 ∈ euclidRows n col a b := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a b hk
    by_cases h : entry b col = 0
    · rw [euclid_zero h, euclidRows_zero h]; simp
    · rw [euclid_step h, euclidRows_step h]
      exact List.mem_cons_of_mem _ (ih _ (hk ▸ natAbs_remainder_lt n col a b h) _ _ rfl)

@[step]
theorem usize_add_spec' (c : Usize) (h : c.val + 1 ≤ Usize.max) :
    (c + 1#usize) ⦃ r => r.val = c.val + 1 ⦄ := by
  obtain ⟨z, hz, hv⟩ := usize_add_ok (x := c) (y := 1#usize) (by simpa using h)
  rw [hz, spec_ok]
  simpa using hv

theorem gatherRows_nil (n col : Nat) (acc : List Int) : gatherRows n col acc [] = [acc] := rfl

/-- The gathering loop of `hnf_room` at a column: whether every row of the Lean gathering loop
(`gatherRows`) is `Roomy`, and when it is, the pair of the Lean `gather`. -/
theorem gather_room_spec (width : Usize)
    (rest : alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer)) (column : Usize)
    {R : List (List Int)} (hR : QueryHnf.RowsRep rest.val R) (hRl : ∀ r ∈ R, r.length = width.val)
    (hc : column.val < width.val) (acc : alloc.vec.Vec eval.query.hnf.Integer)
    (others : alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer)) (j : Usize)
    {xa : List Int} {xo : List (List Int)} (hj : j.val ≤ R.length) (hA : RowRep acc.val xa)
    (hO : QueryHnf.RowsRep others.val xo) (hxa : xa.length = width.val)
    (hxo : ∀ r ∈ xo, r.length = width.val) (hra : RowRoomy xa)
    (hoth : others.val.length + R.length ≤ Usize.max) :
    eval.query.hnf.hnf_room_loop1_loop0 width rest true column acc others j ⦃ r =>
      (r.1 = true ↔ RowsRoomy (gatherRows width.val column.val xa (R.drop j.val))) ∧
      (r.1 = true →
        RowRep r.2.1.val (gather width.val column.val xa xo (R.drop j.val)).1 ∧
        QueryHnf.RowsRep r.2.2.val (gather width.val column.val xa xo (R.drop j.val)).2 ∧
        (gather width.val column.val xa xo (R.drop j.val)).1.length = width.val ∧
        ∀ r ∈ (gather width.val column.val xa xo (R.drop j.val)).2, r.length = width.val) ⦄ := by
  unfold eval.query.hnf.hnf_room_loop1_loop0
  have hlen := hR.length_eq
  set G := gather width.val column.val xa xo (R.drop j.val)
  set L := RowsRoomy (gatherRows width.val column.val xa (R.drop j.val))
  apply loop.spec_decr_nat
    (measure := fun p : Bool × alloc.vec.Vec eval.query.hnf.Integer ×
      alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer) × Usize =>
      R.length - p.2.2.2.val + (if p.1 then 1 else 0))
    (inv := fun p => p.2.2.2.val ≤ R.length ∧ j.val ≤ p.2.2.2.val ∧
      p.2.2.1.val.length + j.val = others.val.length + p.2.2.2.val ∧
      (p.1 = false → ¬ L) ∧
      (p.1 = true → ∃ ya yo, RowRep p.2.1.val ya ∧ QueryHnf.RowsRep p.2.2.1.val yo ∧
        ya.length = width.val ∧ (∀ r ∈ yo, r.length = width.val) ∧
        gather width.val column.val ya yo (R.drop p.2.2.2.val) = G ∧ RowRoomy ya ∧
        (L ↔ RowsRoomy (gatherRows width.val column.val ya (R.drop p.2.2.2.val)))))
  · rintro ⟨ok, A, O, k⟩ ⟨hk, hjk, hOl, hF, hT⟩
    dsimp only at hk hjk hOl hF hT ⊢
    unfold eval.query.hnf.hnf_room_loop1_loop0.body
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨iff_of_false (by simp) (hF rfl), fun h => absurd h (by simp)⟩
    | true =>
      obtain ⟨ya, yo, hA', hO', hya, hyo, hG, hyr, hiff⟩ := hT rfl
      simp only [↓reduceIte]
      split_ifs with hlt
      · have hlt' : k.val < R.length := by
          have : k.val < rest.val.length := by scalar_tac
          omega
        have hv : RowRep (rest.val[k.val]'(by omega)).val R[k.val] :=
          (List.forall₂_iff_get.mp hR).2 k.val (by omega) hlt'
        rw [vec_index_ok (x := rest.val[k.val]'(by omega)) (List.getElem?_eq_getElem _), bind_ok,
          row_clone_eq, bind_ok]
        have hRk := hRl _ (List.getElem_mem hlt')
        step with euclid_room_spec A (rest.val[k.val]'(by omega)) column width hA' hv hya hRk hc
          as ⟨e1, e2, w, hw, hwr⟩
        have hel := euclid_length (col := column.val) hya hRk
        have hol : O.val.length < Usize.max := by omega
        obtain ⟨o1, ho1, ho1v⟩ := push_ok O e2 hol
        rw [ho1, bind_ok]
        obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
        rw [hk1, bind_ok, spec_ok]
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        have hsplit := gatherRows_drop (n := width.val) (col := column.val) hlt' ya
        dsimp only
        refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
        · show o1.val.length + j.val = others.val.length + k1.val
          rw [ho1v, List.length_append, List.length_singleton]
          omega
        · intro hwf hL
          have h1 := hiff.mp hL
          rw [hsplit, rowsRoomy_append] at h1
          exact absurd (hw.mpr h1.1) (by rw [hwf]; exact Bool.false_ne_true)
        · intro hwt
          obtain ⟨hr1, hr2⟩ := hwr hwt
          have hroomE := hw.mp hwt
          refine ⟨_, yo ++ [(euclid width.val column.val ya R[k.val]).2], hr1, ?_, hel.1, ?_, ?_,
            ?_, ?_⟩
          · rw [ho1v]
            exact List.rel_append hO' (List.Forall₂.cons hr2 List.Forall₂.nil)
          · intro r hr'
            rcases List.mem_append.mp hr' with h | h
            · exact hyo r h
            · rw [List.mem_singleton.mp h]; exact hel.2
          · rw [hk1', ← hG, gather_drop hlt']
          · exact hroomE _ (euclid_fst_mem _ _ _ _ _ rfl)
          · rw [hk1', hiff, hsplit, rowsRoomy_append]
            exact ⟨fun h => h.2, fun h => ⟨hroomE, h⟩⟩
        · show R.length - k1.val + (if w = true then 1 else 0) < R.length - k.val + 1
          split <;> omega
      · rw [spec_ok]
        have hk' : k.val = R.length := by
          have : rest.val.length ≤ k.val := by scalar_tac
          omega
        rw [hk', List.drop_length] at hG hiff
        refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, fun _ => ?_⟩
        · rw [hiff, gatherRows_nil, rowsRoomy_cons]
          exact ⟨hyr, rowsRoomy_nil⟩
        · rw [← hG]
          exact ⟨hA', hO', hya, hyo⟩
  · exact ⟨hj, le_rfl, rfl, fun h => by simp at h, fun _ => ⟨xa, xo, hA, hO, hxa, hxo, rfl, hra,
      Iff.rfl⟩⟩

theorem columnsRows_stop {n col : Nat} {done : List Pivot} {rest : List (List Int)}
    (h : ¬ col < n) : columnsRows n col done rest = [] := by
  rw [columnsRows, ite_eq_right h]

theorem zeros_roomy (n : Nat) : RowRoomy (zeros n) := by
  intro z hz
  simp only [zeros, List.mem_map, List.mem_range] at hz
  obtain ⟨_, _, rfl⟩ := hz
  unfold Roomy
  positivity

/-- The column loop of `hnf_room`: whether every row of the Lean column loop (`columnsRows`) is
`Roomy`, and when it is, the pivots of the Lean `columns`. -/
theorem columns_room_spec (width : Usize)
    (rest : alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer))
    (done : alloc.vec.Vec eval.query.hnf.Pivot) (start : Usize) {R : List (List Int)}
    {D : List Pivot} (hc : start.val ≤ width.val) (hR : QueryHnf.RowsRep rest.val R)
    (hD : List.Forall₂ PivotRep done.val D) (hRl : ∀ r ∈ R, r.length = width.val)
    (hDl : ∀ P ∈ D, P.row.length = width.val) (hDc : D.length ≤ start.val) :
    eval.query.hnf.hnf_room_loop1 width rest done true start ⦃ r =>
      (r.2 = true ↔ RowsRoomy (columnsRows width.val start.val D R)) ∧
      (r.2 = true → List.Forall₂ PivotRep r.1.val (columns width.val start.val D R) ∧
        ∀ P ∈ columns width.val start.val D R, P.row.length = width.val) ⦄ := by
  unfold eval.query.hnf.hnf_room_loop1
  set H := columns width.val start.val D R
  set L := RowsRoomy (columnsRows width.val start.val D R)
  apply loop.spec_decr_nat
    (measure := fun p : alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer) ×
      alloc.vec.Vec eval.query.hnf.Pivot × Bool × Usize =>
      width.val - p.2.2.2.val + (if p.2.2.1 then 1 else 0))
    (inv := fun p => p.2.2.2.val ≤ width.val ∧ (p.2.2.1 = false → ¬ L) ∧
      (p.2.2.1 = true → ∃ R' D', QueryHnf.RowsRep p.1.val R' ∧
        List.Forall₂ PivotRep p.2.1.val D' ∧ (∀ r ∈ R', r.length = width.val) ∧
        (∀ P ∈ D', P.row.length = width.val) ∧ D'.length ≤ p.2.2.2.val ∧
        columns width.val p.2.2.2.val D' R' = H ∧
        (L ↔ RowsRoomy (columnsRows width.val p.2.2.2.val D' R'))))
  · rintro ⟨RR, DD, ok, c⟩ ⟨hcw, hF, hT⟩
    dsimp only at hcw hF hT ⊢
    unfold eval.query.hnf.hnf_room_loop1.body
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨iff_of_false (by simp) (hF rfl), fun h => absurd h (by simp)⟩
    | true =>
      obtain ⟨R', D', hR', hD', hRl', hDl', hDc', hH, hiff⟩ := hT rfl
      simp only [↓reduceIte]
      split_ifs with hlt
      · have hlt' : c.val < width.val := hlt
        have hsplit := columnsRows_succ (done := D') (rest := R') hlt'
        set g := gather width.val c.val (zeros width.val) [] R' with hg
        have hgl := gather_length width.val c.val R' (zeros width.val) [] (zeros_length _)
          (by simp) hRl'
        have hcsucc : columns width.val (c.val + 1) (column width.val c.val D' R').1
            (column width.val c.val D' R').2 = H := by
          rw [← hH, columns_succ _ _ _ _ hlt']
        step with QueryHnf.zeros_spec width as ⟨acc, hacc⟩
        have h00 : (0#usize : Usize).val = 0 := by simp
        have hRRl : RR.val.length ≤ Usize.max := RR.property
        step with gather_room_spec width RR c
          hR' hRl' hlt' acc (alloc.vec.Vec.with_capacity (alloc.vec.Vec eval.query.hnf.Integer) RR.len) 0#usize
          (xa := zeros width.val) (xo := []) (by simp) hacc (by simp [QueryHnf.RowsRep, alloc.vec.Vec.with_capacity])
          (zeros_length _) (by simp) (zeros_roomy _)
          (by simp [alloc.vec.Vec.with_capacity]; rw [← hR'.length_eq]; exact hRRl)
          as ⟨ok2, acc1, others, hgv, hgt⟩
        simp only [List.drop_zero] at hgv hgt
        cases ok2 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          step with usize_add_spec' c as ⟨c1, hc1'⟩
          refine ⟨by omega, fun _ hL => ?_, fun h => by simp at h, ?_⟩
          · have h1 := hiff.mp hL
            rw [hsplit, rowsRoomy_append] at h1
            unfold columnRows at h1
            rw [rowsRoomy_append] at h1
            exact absurd (hgv.mpr h1.1.1) (by simp)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            omega
        | true =>
          obtain ⟨ha1, ho1, -, -⟩ := hgt rfl
          have hgroom : RowsRoomy (gatherRows width.val c.val (zeros width.val) R') := hgv.mp rfl
          simp only [↓reduceIte]
          obtain ⟨y, hy, hyv⟩ := rowRep_get ha1 (i := c.val) (by rw [hgl.1]; exact hlt')
          rw [show alloc.vec.Vec.index_usize acc1 c = ok y by simp [alloc.vec.Vec.index_usize, hy], bind_ok]
          obtain ⟨b, hb, hbv⟩ := spec_imp_exists (is_zero_spec hyv)
          rw [hb, bind_ok]
          by_cases hbz : b = true
          · have hz := hbv.mp hbz
            simp only [hbz, ↓reduceIte, bind_ok]
            step with usize_add_spec' c as ⟨c1, hc1'⟩
            have hcol := column_zero (done := D') hz
            refine ⟨by omega, fun h => by simp at h, fun _ => ⟨g.2, D', ho1, hD', hgl.2, hDl',
              by omega, ?_, ?_⟩, ?_⟩
            · rw [hc1', ← hcsucc, hcol]
            · rw [hc1', hiff, hsplit, rowsRoomy_append, hcol]
              unfold columnRows
              rw [← hg, ite_eq_left_of_eq_true _ _ (eq_true hz), List.append_nil]
              exact ⟨fun h => h.2, fun h => ⟨hgroom, h⟩⟩
            · simp only [↓reduceIte]
              omega
          · have hnz : entry g.1 c.val ≠ 0 := fun h => hbz (hbv.mpr h)
            simp only [hbz, Bool.false_eq_true, ↓reduceIte]
            have hcol := column_pivot (done := D') hnz
            have hcr : columnRows width.val c.val D' R' = gatherRows width.val c.val
                (zeros width.val) R' ++ pivotRow width.val c.val g.1 :: D'.map Pivot.row := by
              unfold columnRows
              rw [← hg, ite_eq_right_of_eq_false _ _ (eq_false hnz)]
            obtain ⟨b1, hb1, hb1v⟩ := spec_imp_exists (is_negative_spec hyv)
            rw [hb1, bind_ok]
            obtain ⟨row, hrow, hrowv⟩ : ∃ row : alloc.vec.Vec eval.query.hnf.Integer,
                (if b1 = true then eval.query.hnf.negated (alloc.vec.Vec.deref acc1) width
                  else ok acc1) = ok row ∧ RowRep row.val (pivotRow width.val c.val g.1) := by
              by_cases hb1z : b1 = true
              · have hneg := hb1v.mp hb1z
                simp only [hb1z, ↓reduceIte]
                obtain ⟨row, hrow, hrowv⟩ := spec_imp_exists (negated_spec
                  (alloc.vec.Vec.deref acc1) width (ra := g.1) (by simpa using ha1)
                  (by rw [hgl.1]))
                refine ⟨row, hrow, ?_⟩
                rw [pivotRow, ite_eq_left_of_eq_true _ _ (eq_true hneg)]
                exact hrowv
              · have hneg : ¬ entry g.1 c.val < 0 := fun h => hb1z (hb1v.mpr h)
                simp only [hb1z, Bool.false_eq_true, ↓reduceIte]
                refine ⟨acc1, rfl, ?_⟩
                rw [pivotRow, ite_eq_right_of_eq_false _ _ (eq_false hneg)]
                exact ha1
            rw [hrow, bind_ok]
            obtain ⟨b2, hb2, hb2v⟩ := spec_imp_exists
              (roomy_spec (alloc.vec.Vec.deref row) (r := pivotRow width.val c.val g.1)
                (by simpa using hrowv))
            rw [hb2, bind_ok]
            obtain ⟨ok4, hok4, hok4v⟩ : ∃ ok4 : Bool,
                (if b2 = true then eval.query.hnf.pivots_roomy (alloc.vec.Vec.deref DD)
                  else ok false) = ok ok4 ∧
                (ok4 = true ↔ RowRoomy (pivotRow width.val c.val g.1) ∧
                  RowsRoomy (D'.map Pivot.row)) := by
              by_cases h2 : b2 = true
              · simp only [h2, ↓reduceIte]
                obtain ⟨b3, hb3, hb3v⟩ := spec_imp_exists
                  (pivots_roomy_spec (alloc.vec.Vec.deref DD) (D := D') (by simpa using hD'))
                exact ⟨b3, hb3, by rw [hb3v]; exact ⟨fun h => ⟨hb2v.mp h2, h⟩, fun h => h.2⟩⟩
              · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                refine ⟨false, rfl, ?_⟩
                simp only [Bool.false_eq_true, false_iff]
                exact fun h => h2 (hb2v.mpr h.1)
            rw [hok4, bind_ok]
            have hcrr : RowsRoomy (columnRows width.val c.val D' R') ↔ ok4 = true := by
              rw [hok4v, hcr, rowsRoomy_append, rowsRoomy_cons]
              exact ⟨fun h => h.2, fun h => ⟨hgroom, h⟩⟩
            cases ok4 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
              step with usize_add_spec' c as ⟨c1, hc1'⟩
              refine ⟨by omega, fun _ hL => ?_, fun h => by simp at h, ?_⟩
              · have h1 := hiff.mp hL
                rw [hsplit, rowsRoomy_append] at h1
                exact absurd (hcrr.mp h1.1) (by simp)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                omega
            | true =>
              obtain ⟨hpr, hDr⟩ := hok4v.mp rfl
              simp only [↓reduceIte]
              have hprl : (pivotRow width.val c.val g.1).length = width.val := by
                unfold pivotRow; split
                · exact negated_length _ _
                · exact hgl.1
              have hpr0 : entry (pivotRow width.val c.val g.1) c.val ≠ 0 := by
                unfold pivotRow; split
                · rw [Lemma.Ir.Hnf.negated, entry_map_range]
                  simp [hlt', hnz]
                · exact hnz
              have hDr' : ∀ P ∈ D', ∀ z ∈ P.row, Roomy z :=
                fun P hP => hDr P.row (List.mem_map_of_mem hP)
              obtain ⟨d3, hd3, hd3v⟩ := spec_imp_exists (reduced_above_spec
                (alloc.vec.Vec.deref DD) (alloc.vec.Vec.deref row) c width (D := D')
                (by simpa using hD') (by simpa using hrowv) hprl hDl' hlt' hpr0 hpr hDr')
              rw [hd3, bind_ok]
              have hd3l : d3.val.length < Usize.max := by
                have := hd3v.length_eq
                simp only [reducedAbove, List.length_map] at this
                have : (2 : Nat) ^ 32 - 1 ≤ Usize.max := by scalar_tac
                have : width.val ≤ Usize.max := by scalar_tac
                omega
              obtain ⟨d4, hd4, hd4v⟩ := push_ok d3
                ({ column := c, row := row } : eval.query.hnf.Pivot) hd3l
              rw [hd4, bind_ok]
              step with usize_add_spec' c as ⟨c1, hc1'⟩
              refine ⟨by omega, fun h => by simp at h, fun _ => ⟨g.2,
                reducedAbove width.val c.val D' (pivotRow width.val c.val g.1) ++
                [{ column := c.val, row := pivotRow width.val c.val g.1 }], ho1, ?_, hgl.2, ?_,
                ?_, ?_, ?_⟩, ?_⟩
              · rw [hd4v]
                exact List.rel_append hd3v (List.Forall₂.cons ⟨rfl, hrowv⟩ List.Forall₂.nil)
              · intro P hP
                rcases List.mem_append.mp hP with h | h
                · simp only [reducedAbove, List.mem_map] at h
                  obtain ⟨Q, -, rfl⟩ := h
                  exact minusMultiple_length _ _ _ _
                · rw [List.mem_singleton.mp h]; exact hprl
              · simp only [reducedAbove, List.length_append, List.length_map,
                  List.length_singleton]
                omega
              · rw [hc1', ← hcsucc, hcol]
              · rw [hc1', hiff, hsplit, rowsRoomy_append, hcol]
                exact ⟨fun h => h.2, fun h => ⟨hcrr.mpr rfl, h⟩⟩
              · simp only [↓reduceIte]
                omega
      · rw [spec_ok]
        have hcw' : ¬ c.val < width.val := by scalar_tac
        rw [columns_stop _ _ _ _ hcw'] at hH
        rw [columnsRows_stop hcw'] at hiff
        refine ⟨⟨fun _ => hiff.mpr rowsRoomy_nil, fun _ => rfl⟩, fun _ => ?_⟩
        rw [← hH]
        exact ⟨hD', hDl'⟩
  · exact ⟨hc, fun h => by simp at h, fun _ => ⟨R, D, hR, hD, hRl, hDl, hDc, rfl, Iff.rfl⟩⟩

/-- The loop of `hnf_room` that copies the vectors, each of the width. -/
theorem hnf_room_copy_spec (vectors : Slice (alloc.vec.Vec eval.query.hnf.Integer))
    (width : Usize) {V : List (List Int)} (hV : QueryHnf.RowsRep vectors.val V)
    (hVl : ∀ r ∈ V, r.length = width.val)
    (rest : alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer)) (i : Usize)
    (hi : i.val ≤ V.length) (h : QueryHnf.RowsRep rest.val (V.take i.val)) :
    eval.query.hnf.hnf_room_loop0 vectors width rest i ⦃ r => QueryHnf.RowsRep r.val V ⦄ := by
  unfold eval.query.hnf.hnf_room_loop0
  have hlen := hV.length_eq
  apply loop.spec_decr_nat
    (measure := fun p : alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer) × Usize =>
      V.length - p.2.val)
    (inv := fun p => p.2.val ≤ V.length ∧ QueryHnf.RowsRep p.1.val (V.take p.2.val))
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    dsimp only at hj ho ⊢
    unfold eval.query.hnf.hnf_room_loop0.body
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

/-- `hnf_room`: whether every row of the Lean `hnf` is `Roomy`, and when it is, its pivots. -/
theorem hnf_room_spec (vectors : Slice (alloc.vec.Vec eval.query.hnf.Integer)) (width : Usize)
    {V : List (List Int)} (hV : QueryHnf.RowsRep vectors.val V) (hVl : ∀ r ∈ V, r.length = width.val) :
    eval.query.hnf.hnf_room vectors width ⦃ r =>
      (r.2 = true ↔ RowsRoomy (hnfRows width.val V)) ∧
      (r.2 = true → List.Forall₂ PivotRep r.1.val (hnf width.val V) ∧
        ∀ P ∈ hnf width.val V, P.row.length = width.val) ⦄ := by
  unfold eval.query.hnf.hnf_room
  dsimp only
  obtain ⟨rest, hr, hrv⟩ := spec_imp_exists (hnf_room_copy_spec vectors width hV hVl
    (alloc.vec.Vec.with_capacity _ vectors.len) 0#usize (by simp) (by simp [QueryHnf.RowsRep, alloc.vec.Vec.with_capacity]))
  rw [hr, bind_ok]
  have h0 : (0#usize : Usize).val = 0 := by simp
  have := columns_room_spec width rest (alloc.vec.Vec.new eval.query.hnf.Pivot) 0#usize
    (R := V) (D := []) (by simp) hrv (by simp [alloc.vec.Vec.new]) hVl (by simp) (by simp)
  rw [h0] at this
  exact this

/-! ## `reduces_room` -/

/-- The loop of `reduces_room`: in column order, while the rows are `Roomy` and the vector divides,
the vector less the multiple of each pivot. -/
theorem reduces_room_loop_spec (basis : Slice eval.query.hnf.Pivot) (width : Usize)
    {B : List Pivot} (hB : List.Forall₂ PivotRep basis.val B) (hBp : BasisOk width.val B)
    (y : alloc.vec.Vec eval.query.hnf.Integer) {ym : List Int} (hy : RowRep y.val ym)
    (hyl : ym.length = width.val) :
    eval.query.hnf.reduces_room_loop basis width y true true 0#usize ⦃ r =>
      (r.2.1 = false → ¬ RowsRoomy (reducesRows width.val B ym)) ∧
      (r.2.1 = true → r.2.2 = false → RowsRoomy (reducesRows width.val B ym)) ∧
      (r.2.1 = true → r.2.2 = true → ∃ zm, RowRep r.1.val zm ∧
        (RowsRoomy (reducesRows width.val B ym) ↔ RowRoomy zm)) ⦄ := by
  unfold eval.query.hnf.reduces_room_loop
  have hlen := hB.length_eq
  set L := RowsRoomy (reducesRows width.val B ym)
  apply loop.spec_decr_nat
    (measure := fun p : alloc.vec.Vec eval.query.hnf.Integer × Bool × Bool × Usize =>
      B.length - p.2.2.2.val + (if p.2.1 then 1 else 0) + (if p.2.2.1 then 1 else 0))
    (inv := fun p => p.2.2.2.val ≤ B.length ∧ (p.2.1 = false → ¬ L) ∧
      (p.2.1 = true → p.2.2.1 = false → L) ∧
      (p.2.1 = true → p.2.2.1 = true → ∃ zm, RowRep p.1.val zm ∧ zm.length = width.val ∧
        (L ↔ RowsRoomy (reducesRows width.val (B.drop p.2.2.2.val) zm))))
  · rintro ⟨Y, ok, dv, k⟩ ⟨hk, hF, hD, hT⟩
    dsimp only at hk hF hD hT ⊢
    unfold eval.query.hnf.reduces_room_loop.body
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [spec_ok]
      exact ⟨fun _ => hF rfl, fun h => by simp at h, fun h => by simp at h⟩
    | true =>
      cases dv with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [spec_ok]
        exact ⟨fun h => by simp at h, fun _ _ => hD rfl rfl, fun _ h => by simp at h⟩
      | true =>
        obtain ⟨zm, hz, hzl, hiff⟩ := hT rfl rfl
        simp only [↓reduceIte]
        split_ifs with hlt
        · have hlt' : k.val < B.length := by
            have : k.val < basis.val.length := by scalar_tac
            omega
          have hP : PivotRep (basis.val[k.val]'(by omega)) B[k.val] :=
            (List.forall₂_iff_get.mp hB).2 k.val (by omega) hlt'
          rw [reducesRows_drop hlt'] at hiff
          set p := basis.val[k.val]'(by omega)
          set P := B[k.val]
          obtain ⟨hpc, hpr⟩ := hP
          obtain ⟨hPc, hP0, hPl⟩ := hBp P (List.getElem_mem _)
          obtain ⟨b, hb, hbv⟩ := spec_imp_exists
            (roomy_spec (alloc.vec.Vec.deref Y) (r := zm) (by simpa using hz))
          rw [hb, bind_ok]
          obtain ⟨ok2, hok2, hok2v⟩ : ∃ ok2 : Bool,
              (if b = true then do
                  let p ← Slice.index_usize basis k
                  eval.query.hnf.roomy (alloc.vec.Vec.deref p.row)
                else ok false) = ok ok2 ∧ (ok2 = true ↔ RowRoomy zm ∧ RowRoomy P.row) := by
            by_cases h1 : b = true
            · simp only [h1, ↓reduceIte]
              rw [slice_index_ok (x := p) (List.getElem?_eq_getElem _), bind_ok]
              obtain ⟨b3, hb3, hb3v⟩ := spec_imp_exists
                (roomy_spec (alloc.vec.Vec.deref p.row) (r := P.row) (by simpa using hpr))
              exact ⟨b3, hb3, by rw [hb3v]; exact ⟨fun h => ⟨hbv.mp h1, h⟩, fun h => h.2⟩⟩
            · simp only [h1, Bool.false_eq_true, ↓reduceIte]
              refine ⟨false, rfl, ?_⟩
              simp only [Bool.false_eq_true, false_iff]
              exact fun h => h1 (hbv.mpr h.1)
          rw [hok2, bind_ok]
          cases ok2 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [spec_ok]
            refine ⟨⟨hk, fun _ hL => ?_, fun h => by simp at h, fun h => by simp at h⟩, ?_⟩
            · have h1 := hiff.mp hL
              rw [rowsRoomy_cons, rowsRoomy_cons] at h1
              exact absurd (hok2v.mpr ⟨h1.1, h1.2.1⟩) (by simp)
            · simp
          | true =>
            obtain ⟨hyr, hpr'⟩ := hok2v.mp rfl
            simp only [↓reduceIte]
            rw [slice_index_ok (x := p) (List.getElem?_eq_getElem _), bind_ok]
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
            obtain ⟨d, hd, hdq, hdr⟩ := spec_imp_exists (divide_spec hxv hwv hP0 (by omega))
            rw [hd, bind_ok]
            obtain ⟨b1, hb1, hb1v⟩ := spec_imp_exists (is_zero_spec hdr)
            rw [hb1, bind_ok]
            by_cases hbz : b1 = true
            · have hm' := hb1v.mp hbz
              rw [ite_eq_left_of_eq_true _ _ (eq_true hm')] at hiff
              simp only [hbz, ↓reduceIte]
              obtain ⟨y1, hy1, hy1v⟩ := spec_imp_exists (minus_multiple_spec
                (alloc.vec.Vec.deref Y) d.quotient (alloc.vec.Vec.deref p.row) width (ra := zm)
                (rb := P.row) (by simpa using hz) hdq (by simpa using hpr) (by omega) (by omega)
                hyr (roomy_ediv hxr) hpr')
              rw [hy1, bind_ok]
              obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize)
                (by simp; scalar_tac)
              rw [hk1, bind_ok, spec_ok]
              have hk1' : k1.val = k.val + 1 := by simpa using hk1v
              dsimp only
              refine ⟨⟨by omega, fun h => by simp at h, fun _ h => by simp at h,
                fun _ _ => ⟨_, hy1v, minusMultiple_length _ _ _ _, ?_⟩⟩, ?_⟩
              · rw [hk1', hiff, rowsRoomy_cons, rowsRoomy_cons]
                exact ⟨fun h => h.2.2, fun h => ⟨hyr, hpr', h⟩⟩
              · show B.length - k1.val + 1 + 1 < B.length - k.val + 1 + 1
                omega
            · have hm : ¬ entry zm P.column % entry P.row P.column = 0 :=
                fun h => hbz (hb1v.mpr h)
              rw [ite_eq_right_of_eq_false _ _ (eq_false hm)] at hiff
              simp only [hbz, Bool.false_eq_true, ↓reduceIte]
              rw [spec_ok]
              refine ⟨⟨hk, fun h => by simp at h, fun _ _ => ?_, fun _ h => by simp at h⟩, ?_⟩
              · rw [hiff, rowsRoomy_cons, rowsRoomy_cons]
                exact ⟨hyr, hpr', rowsRoomy_nil⟩
              · show B.length - k.val + 1 + 0 < B.length - k.val + 1 + 1
                omega
        · rw [spec_ok]
          have hk' : k.val = B.length := by
            have : basis.val.length ≤ k.val := by scalar_tac
            omega
          rw [hk', List.drop_length] at hiff
          refine ⟨fun h => by simp at h, fun _ h => by simp at h, fun _ _ => ⟨zm, hz, ?_⟩⟩
          rw [hiff]
          simp only [reducesRows, rowsRoomy_cons, rowsRoomy_nil, and_true]
  · refine ⟨by simp, fun h => by simp at h, fun _ h => by simp at h, fun _ _ => ⟨ym, hy, hyl, ?_⟩⟩
    have h0 : (0#usize : Usize).val = 0 := by simp
    rw [h0, List.drop_zero]

/-- `reduces_room`: whether every row of the Lean `reduces` is `Roomy`. -/
theorem reduces_room_spec (basis : Slice eval.query.hnf.Pivot) (x : Slice eval.query.hnf.Integer)
    (width : Usize) {B : List Pivot} {xm : List Int} (hB : List.Forall₂ PivotRep basis.val B)
    (hBp : BasisOk width.val B) (hx : RowRep x.val xm) (hxl : xm.length = width.val) :
    eval.query.hnf.reduces_room basis x width ⦃ r =>
      (r = true ↔ RowsRoomy (reducesRows width.val B (copied width.val xm))) ⦄ := by
  unfold eval.query.hnf.reduces_room
  rw [check_width_spec x width (by rw [rowRep_length hx, hxl]), bind_ok]
  obtain ⟨y, hy, hyv⟩ := spec_imp_exists (copied_spec x width hx (by omega))
  rw [hy, bind_ok]
  step with reduces_room_loop_spec basis width hB hBp y hyv (copied_length _ _)
    as ⟨y1, ok1, dv, hF, hD, hT⟩
  cases ok1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    exact ⟨fun h => by simp at h, fun h => absurd h (hF rfl)⟩
  | true =>
    cases dv with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨fun _ => hD rfl rfl, fun _ => trivial⟩
    | true =>
      obtain ⟨zm, hz, hiff⟩ := hT rfl rfl
      simp only [↓reduceIte]
      refine spec_mono (roomy_spec (alloc.vec.Vec.deref y1) (r := zm) (by simpa using hz)) ?_
      intro r hr
      rw [hr, hiff]

/-! ## `member_room` -/

/-- **`member_room` decides `MemberRoom`**: every row that the Lean `member` meets is `Roomy`.
The vectors must have the width of the vector (the Rust panics otherwise). -/
theorem member_room_spec (vectors : Slice (alloc.vec.Vec eval.query.hnf.Integer))
    (x : Slice eval.query.hnf.Integer) {V : List (List Int)} {xm : List Int}
    (hV : QueryHnf.RowsRep vectors.val V) (hx : RowRep x.val xm) (hVl : ∀ r ∈ V, r.length = xm.length) :
    eval.query.hnf.member_room vectors x ⦃ r => (r = true ↔ MemberRoom V xm) ⦄ := by
  unfold eval.query.hnf.member_room
  dsimp only
  have hw : (Slice.len x).val = xm.length := by simp [rowRep_length hx]
  step with hnf_room_spec vectors (Slice.len x) hV (by rw [hw]; exact hVl)
    as ⟨basis, ok1, hvF, hvT⟩
  rw [hw] at hvF hvT
  cases ok1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff]
    exact fun h => absurd (hvF.mpr h.1) (by simp)
  | true =>
    obtain ⟨hvP, hvl⟩ := hvT rfl
    simp only [↓reduceIte]
    obtain ⟨hpw, hp⟩ := hnf_echelon xm.length V
    have hBp : BasisOk (Slice.len x).val (hnf xm.length V) := by
      rw [hw]
      intro P hP
      exact ⟨(hp P hP).1, ne_of_gt (hp P hP).2.1, hvl P hP⟩
    have := reduces_room_spec (alloc.vec.Vec.deref basis) x (Slice.len x) (B := hnf xm.length V)
      (by simpa using hvP) hBp hx (by rw [hw])
    rw [hw] at this
    refine spec_mono this ?_
    intro r hr
    rw [hr]
    unfold MemberRoom
    exact ⟨fun h => ⟨hvF.mp rfl, h⟩, fun h => h.2⟩

end Lemma.Link.RoomUnit
