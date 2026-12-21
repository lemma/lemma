module
public import Proofs.Reasons.TypingSizeRows
import Proofs.Steps.CursorBase

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open plan.typing_reasons

/-- A match is exactly the next pair of indices. Its successor is in the
same table, one row beyond this match. The end certifies exhaustion. -/
def RowResult (D : Definition) (m u k : Nat) : Option RowCursor → Prop
  | none => k = (rowPairsIn D m u).length
  | some (t,r) =>
    (rowPairsIn D m u)[k]? = some (t.val,r.val) ∧
    ∃ r', r + 1#usize = ok r' ∧ RowCursorAt D m u (t,r') (k+1)

theorem RowResult.next {D : Definition} {m u k : Nat} {result : Option RowCursor}
    (post : RowResult D m u k result) {rows : Slice RowCursor}
    (pairs : rows.val.map (fun p => (p.1.val,p.2.val)) = rowPairsIn D m u)
    {t r : Usize} (matchAt : rows.val[k]? = some (t,r)) :
    result = some (t,r) ∧ ∃ r', r + 1#usize = ok r' ∧ RowCursorAt D m u (t,r') (k+1) := by
  cases result with
  | none =>
    rw [RowResult,← pairs,List.length_map] at post
    have := (List.getElem?_eq_some_iff.mp matchAt).1
    omega
  | some pair =>
    rcases pair with ⟨i,j⟩
    obtain ⟨found,inc⟩ := post
    rw [← pairs,List.getElem?_map,matchAt] at found
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at found
    obtain ⟨rfl,rfl⟩ := And.intro (UScalar.eq_of_val_eq found.1) (UScalar.eq_of_val_eq found.2)
    exact ⟨rfl,inc⟩

theorem RowResult.finished {D : Definition} {m u k : Nat} {result : Option RowCursor}
    (post : RowResult D m u k result) {rows : Slice RowCursor}
    (pairs : rows.val.map (fun p => (p.1.val,p.2.val)) = rowPairsIn D m u)
    (endAt : k = rows.val.length) : result = none := by
  cases result with
  | none => rfl
  | some pair =>
    rcases pair with ⟨i,j⟩
    have found := post.1
    simp [← pairs,endAt] at found

def RowsRead (rp : ir.program.Program) (d : Usize) (key : RowCursor)
    (D : Definition) (m u : Nat) : Prop :=
  ∀ c k, RowCursorAt D m u c k →
    ∃ value, next_row rp d key c = ok value ∧ RowResult D m u k value

private theorem next_scan {rp : ir.program.Program} {d m u : Usize}
    {rd : ir.program.Definition} {D : Definition}
    (hrd : rp.definitions.val[d.val]? = some rd) (hdr : DefRep rp.exprs.nodes.val rd D)
    (t r : Usize) (k : Nat) (valid : RowCursorAt D m.val u.val (t,r) k) :
    ∃ value, next_row rp d (m,u) (t,r) = ok value ∧ RowResult D m.val u.val k value := by
  have length := hdr.2.2.length_eq
  have ht : t.val ≤ D.tables.length := valid.1
  unfold next_row next_row_loop
  change ∃ value, loop (fun x : RowCursor => next_row_loop.body rp d (m,u) x.1 x.2) (t,r) = ok value ∧ RowResult D m.val u.val k value
  rw [Cursor.cursor_loop_eq]
  conv => enter [1,value,1,1,1]; simp only [next_row_loop.body,alloc.vec.Vec.index_slice_index,vec_idx d hrd,bind_ok,uncurry_apply_pair]
  by_cases more : t < rd.tables.len
  case neg =>
    have : ¬ t.val < rd.tables.val.length := fun h => more ((vec_len_lt _ _).mpr h)
    have endAt : t.val = D.tables.length := by omega
    refine ⟨none,by simp [more],?_⟩
    have pos : (scannedRows D m.val u.val t.val r.val).length = k := valid.2.2
    simpa [RowResult,scannedRows,endAt,rowPairsIn] using pos.symm
  have tableIn : t.val < D.tables.length := by
    have := (vec_len_lt _ _).mp more
    omega
  obtain ⟨tb,atTable⟩ : ∃ tb, D.tables[t.val]? = some tb := ⟨_,List.getElem?_eq_getElem tableIn⟩
  obtain ⟨rt,hrt,htr⟩ := PremTable_of_rep hdr atTable
  have hr : r.val ≤ tb.rows.length := valid.2.1 tb atTable
  have rowLength := htr.2.length_eq
  have measure : rt.measure = m ↔ tb.measure = m.val := by
    rw [← htr.1.1]
    exact ⟨fun h => by rw [h],UScalar.eq_of_val_eq⟩
  simp only [more,ite_true,vec_idx t hrt,bind_ok]
  by_cases visit : rt.measure = m ∧ r < rt.rows.len
  · have rowIn : r.val < tb.rows.length := by
      have := (vec_len_lt _ _).mp visit.2
      omega
    obtain ⟨rw,atRow⟩ : ∃ rw, tb.rows[r.val]? = some rw := ⟨_,List.getElem?_eq_getElem rowIn⟩
    obtain ⟨rr,hrr,hrrp⟩ := PremRow_of_rep htr atRow
    obtain ⟨j,inc,step⟩ := HeapSpec.usize_add_ok (x := r) (y := 1#usize) (by scalar_tac)
    obtain ⟨after,hit⟩ := valid.after atTable (measure.mp visit.1) atRow step
    have sameName : rr.name = u ↔ rw.name = u.val := by
      rw [← hrrp.1.1]
      exact ⟨fun h => by rw [h],UScalar.eq_of_val_eq⟩
    simp only [visit.1,visit.2,ite_true,vec_idx r hrr,bind_ok]
    by_cases found : rr.name = u
    · simp only [sameName.mp found,ite_true] at after
      exact ⟨some (t,r),by simp [found],hit (sameName.mp found),j,inc,after⟩
    · simp only [mt sameName.mpr found,ite_false] at after
      simp only [found,ite_false,inc,bind_ok]
      exact next_scan hrd hdr t j k after
  · have done : tb.measure = m.val → r.val = tb.rows.length := by
      intro same
      have h : ¬ r.val < rt.rows.val.length := fun h =>
        visit ⟨measure.mpr same,(vec_len_lt _ _).mpr h⟩
      omega
    obtain ⟨j,inc,step⟩ := HeapSpec.usize_add_ok (x := t) (y := 1#usize) (by scalar_tac)
    have after := valid.next_table atTable done step
    have resume := next_scan hrd hdr j 0#usize k after
    by_cases same : rt.measure = m
    · have h : ¬ r < rt.rows.len := fun h => visit ⟨same,h⟩
      simp only [same,h,ite_false,ite_true,inc,bind_ok]
      exact resume
    · simp only [same,ite_false,inc,bind_ok]
      exact resume
termination_by (Usize.max - t.val,Usize.max - r.val)
decreasing_by all_goals simp_wf; first | omega | scalar_tac

theorem next_row_spec {rp : ir.program.Program} {d m u : Usize} {ml ul : Nat}
    {rd : ir.program.Definition} {D : Definition}
    (hrd : rp.definitions.val[d.val]? = some rd) (hdr : DefRep rp.exprs.nodes.val rd D)
    (hm : m.val = ml) (hu : u.val = ul) : RowsRead rp d (m,u) D ml ul := by
  subst ml ul
  rintro ⟨t,r⟩ k valid
  exact next_scan hrd hdr t r k valid

end Lemma.Link
