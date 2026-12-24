module
public import Proofs.Reasons.TypingSizeLoops
public import Proofs.Plan.PremisesSizeOk

/-! The rows of the tables of a definition that have a measure and a name, as the cursor in
`engine/src/core/plan/typing_reasons.rs` visits them: the index of the table and of the row. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

/-- The rows of the table `tb`, at the index `t`, with the name `u`, among the first `R`. -/
noncomputable def tableRowsTo (tb : Table) (t u R : Nat) : List (Nat × Nat) :=
  (List.range R).filterMap fun r =>
    match tb.rows[r]? with
    | some rw => if rw.name = u then some (t, r) else none
    | none => none

/-- The rows of the tables of the definition with the measure `m` and the name `u`, among those of the
first `T` tables. -/
noncomputable def rowPairsTo (D : Definition) (m u T : Nat) : List (Nat × Nat) :=
  (List.range T).flatMap fun t =>
    match D.tables[t]? with
    | some tb => if tb.measure = m then tableRowsTo tb t u tb.rows.length else []
    | none => []

noncomputable def rowPairsIn (D : Definition) (m u : Nat) : List (Nat × Nat) :=
  rowPairsTo D m u D.tables.length

theorem mem_rowPairsIn (D : Definition) (m u t r : Nat) :
    (t, r) ∈ rowPairsIn D m u ↔ ∃ tb rw, D.tables[t]? = some tb ∧ tb.measure = m ∧
      tb.rows[r]? = some rw ∧ rw.name = u := by
  unfold rowPairsIn rowPairsTo tableRowsTo
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨t', ht', h⟩
    cases htb : D.tables[t']? with
    | none => rw [htb] at h; simp at h
    | some tb =>
      rw [htb] at h
      by_cases hm : tb.measure = m
      · simp only [hm, ↓reduceIte, List.mem_filterMap, List.mem_range] at h
        obtain ⟨r', hr', hx⟩ := h
        cases hrw : tb.rows[r']? with
        | none => rw [hrw] at hx; simp at hx
        | some rw =>
          rw [hrw] at hx
          by_cases hn : rw.name = u
          · simp only [hn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hx
            obtain ⟨rfl, rfl⟩ := hx
            exact ⟨tb, rw, htb, hm, hrw, hn⟩
          · simp [hn] at hx
      · simp [hm] at h
  · rintro ⟨tb, rw, htb, hm, hrw, hn⟩
    have hlt := (List.getElem?_eq_some_iff.mp htb).1
    refine ⟨t, hlt, ?_⟩
    rw [htb]
    simp only [hm, ↓reduceIte, List.mem_filterMap, List.mem_range]
    exact ⟨r, (List.getElem?_eq_some_iff.mp hrw).1, by simp [hrw, hn]⟩

/-- The rows of the spot are table by table, and in one table row by row. -/
theorem rowPairsIn_sorted (D : Definition) (m u : Nat) :
    (rowPairsIn D m u).Pairwise fun p q => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  have table : ∀ {tb : Table} {t R : Nat} {p : Nat × Nat}, p ∈ tableRowsTo tb t u R → p.1 = t := by
    intro tb t R p h
    obtain ⟨r, -, h⟩ := List.mem_filterMap.mp h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  unfold rowPairsIn rowPairsTo
  refine List.pairwise_flatMap.mpr ⟨fun t _ => ?_, List.pairwise_lt_range.imp fun lt x hx y hy => ?_⟩
  · split
    · split
      · refine List.pairwise_filterMap.mpr (List.pairwise_lt_range.imp fun lt b hb b' hb' => ?_)
        split at hb <;> split at hb'
        · split at hb <;> split at hb'
          · cases hb; cases hb'; exact .inr ⟨rfl, lt⟩
          all_goals simp_all
        all_goals simp_all
      · exact .nil
    · exact .nil
  · split at hx <;> split at hy
    · split at hx <;> split at hy
      · exact .inl (by rw [table hx, table hy]; exact lt)
      all_goals simp_all
    all_goals simp_all

theorem tableRowsTo_succ (tb : Table) (t u R : Nat) :
    tableRowsTo tb t u (R + 1) = tableRowsTo tb t u R ++
      (match tb.rows[R]? with
        | some rw => if rw.name = u then [(t, R)] else []
        | none => []) := by
  unfold tableRowsTo
  rw [List.range_succ, List.filterMap_append]
  congr 1
  cases hrw : tb.rows[R]? with
  | none => simp [hrw]
  | some rw => by_cases h : rw.name = u <;> simp [hrw, h]

theorem rowPairsTo_succ (D : Definition) (m u T : Nat) :
    rowPairsTo D m u (T + 1) = rowPairsTo D m u T ++
      (match D.tables[T]? with
        | some tb => if tb.measure = m then tableRowsTo tb T u tb.rows.length else []
        | none => []) := by
  unfold rowPairsTo
  rw [List.range_succ, List.flatMap_append]
  simp

/-- Pairs visited before the cursor, including only matches of this unit. -/
noncomputable def scannedRows (D : Definition) (m u t r : Nat) : List (Nat × Nat) :=
  rowPairsTo D m u t ++
    match D.tables[t]? with
    | some tb => if tb.measure = m then tableRowsTo tb t u r else []
    | none => []

def RowCursorAt (D : Definition) (m u : Nat) (cursor : Usize × Usize) (k : Nat) : Prop :=
  cursor.1.val ≤ D.tables.length ∧
  (∀ tb, D.tables[cursor.1.val]? = some tb → cursor.2.val ≤ tb.rows.length) ∧
  (scannedRows D m u cursor.1.val cursor.2.val).length = k

theorem RowCursorAt.start (D : Definition) (m u : Nat) :
    RowCursorAt D m u (0#usize,0#usize) 0 := by
  refine ⟨by simp,by simp,?_⟩
  simp [scannedRows,rowPairsTo,tableRowsTo]
  split <;> simp

theorem scannedRows_prefix {D : Definition} {m u t r : Nat} {tb : Table}
    (ht : D.tables[t]? = some tb) (hr : r ≤ tb.rows.length) :
    (scannedRows D m u t r).IsPrefix (rowPairsIn D m u) := by
  have ht' : t+1 ≤ D.tables.length := (List.getElem?_eq_some_iff.mp ht).1
  have earlier : (rowPairsTo D m u (t+1)).IsPrefix (rowPairsIn D m u) := by
    unfold rowPairsIn
    generalize D.tables.length = n at ht' ⊢
    induction n, ht' using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ n _ ih =>
      rw [rowPairsTo_succ D m u n]
      exact ih.trans (List.prefix_append _ _)
  apply List.IsPrefix.trans _ earlier
  rw [rowPairsTo_succ,scannedRows,ht]
  simp only
  split
  · generalize tb.rows.length = n at hr ⊢
    induction n, hr using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ n _ ih =>
      rw [tableRowsTo_succ,← List.append_assoc]
      exact ih.trans (List.prefix_append _ _)
  · exact List.prefix_refl _

/-- Only the mathematical description stores a list of the matches. -/
theorem row_indices {rp : ir.program.Program} {rd : ir.program.Definition} {D : Definition}
    (hdr : DefRep rp.exprs.nodes.val rd D) (m u : Nat)
    (small : (rowPairsIn D m u).length < Usize.max) :
    ∃ rows : Slice (Usize × Usize), rows.val.map (fun p => (p.1.val,p.2.val)) = rowPairsIn D m u := by
  have bound : ∀ p ∈ rowPairsIn D m u, p.1 ≤ Usize.max ∧ p.2 ≤ Usize.max := by
    rintro ⟨t,r⟩ mem
    obtain ⟨tb,rw,ht,_,hr,_⟩ := (mem_rowPairsIn D m u t r).mp mem
    obtain ⟨rt,hrt,htr⟩ := PremTable_of_rep hdr ht
    obtain ⟨rr,hrr,_⟩ := PremRow_of_rep htr hr
    exact ⟨le_trans (List.getElem?_eq_some_iff.mp hrt).1.le rd.tables.property,
      le_trans (List.getElem?_eq_some_iff.mp hrr).1.le rt.rows.property⟩
  let indices := (rowPairsIn D m u).attach.map fun p =>
    (Usize.ofNatCore p.val.1 (by have := (bound p.val p.property).1; scalar_tac),
     Usize.ofNatCore p.val.2 (by have := (bound p.val p.property).2; scalar_tac))
  exact ⟨Slice.from indices (by simpa [indices] using small.le),by
    simp [indices,List.map_map,Function.comp_def]
    simpa using List.attach_map_val (l := rowPairsIn D m u) (f := id)⟩

abbrev RowCursor := Usize × Usize

noncomputable def rowIndex (D : Definition) (m u : Nat) (cursor : RowCursor) : Nat :=
  (scannedRows D m u cursor.1.val cursor.2.val).length

theorem RowCursorAt.after {D : Definition} {m u k : Nat} {t r r' : Usize}
    (atRow : RowCursorAt D m u (t,r) k) {tb : Table} {rw : UnitRow}
    (ht : D.tables[t.val]? = some tb) (hm : tb.measure = m)
    (hr : tb.rows[r.val]? = some rw) (inc : r'.val = r.val + 1) :
    RowCursorAt D m u (t,r') (if rw.name = u then k + 1 else k) ∧
      (rw.name = u → (rowPairsIn D m u)[k]? = some (t.val,r.val)) := by
  have length : (scannedRows D m u t.val r.val).length = k := atRow.2.2
  have sufficesRoom : r'.val ≤ tb.rows.length := inc.symm ▸ (List.getElem?_eq_some_iff.mp hr).1
  have step : scannedRows D m u t.val r'.val = scannedRows D m u t.val r.val ++
      (if rw.name = u then [(t.val,r.val)] else []) := by
    simp [scannedRows,ht,hm,inc,tableRowsTo_succ,hr,List.append_assoc]
  refine ⟨⟨atRow.1,?_,?_⟩,?_⟩
  · intro other same
    rw [ht,Option.some.injEq] at same
    subst other
    exact sufficesRoom
  · simp only [step,List.length_append,length]
    split <;> simp
  · intro matched
    obtain ⟨suffix,whole⟩ := scannedRows_prefix (m := m) (u := u) ht sufficesRoom
    rw [← whole,step,ite_eq_left matched,List.append_assoc,List.getElem?_append_right (by omega)]
    simp [length]

theorem RowCursorAt.next_table {D : Definition} {m u k : Nat} {t r t' : Usize}
    (atRow : RowCursorAt D m u (t,r) k) {tb : Table} (ht : D.tables[t.val]? = some tb)
    (done : tb.measure = m → r.val = tb.rows.length) (inc : t'.val = t.val + 1) :
    RowCursorAt D m u (t',0#usize) k := by
  refine ⟨by rw [inc]; exact (List.getElem?_eq_some_iff.mp ht).1,by simp,?_⟩
  have length : (scannedRows D m u t.val r.val).length = k := atRow.2.2
  have start : scannedRows D m u t'.val 0 = rowPairsTo D m u (t.val+1) := by
    rw [scannedRows,inc]
    split <;> simp [tableRowsTo]
  rw [show (0#usize).val = 0 by rfl,start,rowPairsTo_succ,ht]
  rw [scannedRows,ht] at length
  by_cases same : tb.measure = m
  · simpa [same,done same] using length
  · simpa [same] using length

end Lemma.Link
