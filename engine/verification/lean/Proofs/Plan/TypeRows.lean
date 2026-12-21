module
public import Specification.Link.TypeRows
public import Proofs.Table.Loops
public import Proofs.Plan.TypingMachineBase

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link
open TableSpec

variable {index : eval.table.KeyTable} {nodes rows : Nat}

theorem TypeRows.room_of_missing (h : TypeRows index nodes rows) (x : Usize)
    (inside : x.val < nodes) (miss : keyGet index x.val 0 0 = none) : rows < nodes := by
  have fresh : ∀ e ∈ index.entries.val, e.key ≠ (x,0#usize,0#usize) := by
    intro e mem eq
    exact keyGet_some_of_entry (key := (x,0#usize,0#usize)) ⟨e,mem,eq⟩ miss
  let keys := (List.range nodes).map fun n => (n,0,0)
  have covers : ∀ a b c, keyGet index a b c ≠ none → (a,b,c) ∈ keys := by
    intro a b c hit
    obtain ⟨lt,rfl,rfl⟩ := h.domain a b c hit
    exact List.mem_map.mpr ⟨a,List.mem_range.mpr lt,rfl⟩
  have room := entries_lt_of_keys (F := keyGet index) ⟨h.valid,fun _ _ _ => rfl⟩ covers
    (k := (x,0#usize,0#usize)) (List.mem_map.mpr ⟨x.val,List.mem_range.mpr inside,rfl⟩) fresh
  simp only [keys,List.length_map,List.length_range] at room
  exact h.count ▸ room

/-- A missing expression in the program leaves space for another physical row,
including on a machine where the node count equals the largest index. -/
theorem TypeRows.insert (h : TypeRows index nodes rows) (x i : Usize)
    (bound : nodes ≤ Usize.max) (inside : x.val < nodes) (next : i.val = rows)
    (miss : keyGet index x.val 0 0 = none) :
    rows < Usize.max ∧
    (eval.table.KeyTable.insert index (x, 0#usize, 0#usize) i ⦃ r =>
      TypeRows r.2 nodes (rows + 1) ∧ keyGet r.2 x.val 0 0 = some rows ∧
      ∀ y, y ≠ x.val → keyGet r.2 y 0 0 = keyGet index y 0 0 ⦄) := by
  have fresh : ∀ e ∈ index.entries.val, e.key ≠ (x,0#usize,0#usize) := by
    intro e mem eq
    exact keyGet_some_of_entry (key := (x,0#usize,0#usize)) ⟨e,mem,eq⟩ miss
  have room := h.room_of_missing x inside miss
  have count := h.count
  refine ⟨by omega,spec_mono (insert_spec' index _ i h.valid (fun _ => by omega)) ?_⟩
  rintro ⟨added,t⟩ ⟨ins,wf⟩
  have get := keyGet_inserted ins
  have atX : keyGet t x.val 0 0 = some rows := by
    simpa [miss,next] using get x.val 0 0
  have other : ∀ y, y ≠ x.val → keyGet t y 0 0 = keyGet index y 0 0 := by
    intro y ne
    simpa [Ne.symm ne] using get y 0 0
  refine ⟨⟨wf,?_,?_,?_,?_⟩,atX,other⟩
  · rcases ins with ⟨_,_,eq⟩ | ⟨_,⟨e,mem,eq⟩,_⟩
    · simp [eq,count]
    · exact (fresh e mem eq).elim
  · intro y b c hit
    by_cases test : x.val = y ∧ b = 0 ∧ c = 0
    · obtain ⟨rfl,rfl,rfl⟩ := test
      exact ⟨inside,rfl,rfl⟩
    · apply h.domain
      intro absent
      apply hit
      simpa [absent,test] using get y b c
  · intro y j found
    by_cases eq : y = x.val
    · rw [eq,atX,Option.some.injEq] at found
      omega
    · rw [other y eq] at found
      exact Nat.lt_succ_of_lt (h.bounded _ _ found)
  · intro a b j ha hb
    by_cases aeq : a = x.val <;> by_cases beq : b = x.val
    · exact aeq.trans beq.symm
    · rw [aeq,atX,Option.some.injEq] at ha
      rw [other b beq] at hb
      have := h.bounded _ _ hb
      omega
    · rw [beq,atX,Option.some.injEq] at hb
      rw [other a aeq] at ha
      have := h.bounded _ _ ha
      omega
    · rw [other a aeq] at ha
      rw [other b beq] at hb
      exact h.separate _ _ _ ha hb

abbrev TypeRow := alloc.vec.Vec (Usize × Option ir.syntax.Ty)

def memoAt (m : plan.typing.TypeMemo) (x : Nat) : Option TypeRow :=
  (keyGet m.index x 0 0).bind fun slot => m.rows.val[slot]?

open plan.typing plan.occurrences

/-- Only the completed row is published. Previous rows keep their indices. -/
theorem memo_row (m : TypeMemo) (x : Usize) (row : TypeRow)
    (h : TypeRows m.index nodes m.rows.val.length)
    (bound : nodes ≤ Usize.max) (inside : x.val < nodes)
    (miss : keyGet m.index x.val 0 0 = none) :
    ∃ out, Direct.Insts.Lemma_irPlanTypingInferenceBuffer.publish () m x row = ok (.Ok (),(),out) ∧
      TypeRows out.index nodes out.rows.val.length ∧ memoAt out x.val = some row ∧
      ∀ y, y ≠ x.val → memoAt out y = memoAt m y := by
  obtain ⟨room,insert⟩ := h.insert x m.rows.len bound inside (by simp) miss
  obtain ⟨⟨added,t⟩,ins,wf,hit,other⟩ := spec_imp_exists insert
  obtain ⟨v,push,eq⟩ := Spec'.push m.rows row room
  refine ⟨⟨t,v⟩,?_,?_,?_,?_⟩
  · simp only [Direct.Insts.Lemma_irPlanTypingInferenceBuffer.publish,ins,Std.bind_ok,uncurry,push]
  · simpa [eq] using wf
  · simp [memoAt,hit,eq]
  · intro y ne
    simp only [memoAt,other y ne,eq]
    cases find : keyGet m.index y 0 0 with
    | none => rfl
    | some i => exact List.getElem?_append_left (h.bounded _ _ find)

theorem memo_record (m : plan.typing.TypeMemo) (x : Usize) (entry : Usize × Option ir.syntax.Ty)
    (h : TypeRows m.index nodes m.rows.val.length)
    (bound : nodes ≤ Usize.max) (inside : x.val < nodes)
    (room : ∀ row, memoAt m x.val = some row → row.val.length < Usize.max) :
    ∃ m', ∃ old row : TypeRow, plan.typing.TypeMemo.try_record Direct.Insts.Lemma_irPlanTypingInferenceBuffer
          (Direct.Insts.Lemma_irPlanTypingSlot (Usize × Option ir.syntax.Ty)) m x entry () = ok (.Ok (),m',()) ∧
      TypeRows m'.index nodes m'.rows.val.length ∧
      memoAt m' x.val = some row ∧ row.val = old.val ++ [entry] ∧
      (memoAt m x.val = some old ∨ old.val = []) ∧
      ∀ y, y ≠ x.val → memoAt m' y = memoAt m y := by
  obtain ⟨o, lookup, key⟩ := spec_imp_exists (get_spec m.index (x,0#usize,0#usize) h.valid)
  change o.map (·.val) = keyGet m.index x.val 0 0 at key
  cases o with
  | none =>
    let empty : TypeRow := alloc.vec.Vec.new _
    obtain ⟨row,push,eq⟩ := Spec'.push empty entry (by simp [empty,alloc.vec.Vec.new]; scalar_tac)
    obtain ⟨out,run,wf,hit,other⟩ := memo_row m x row h bound inside key.symm
    refine ⟨out,empty,row,?_,wf,hit,eq,.inr rfl,other⟩
    simp only [plan.typing.TypeMemo.try_record,lookup,Std.bind_ok,
      Direct.Insts.Lemma_irPlanTypingSlot.store,← show empty = alloc.vec.Vec.new _ from rfl,
      push,uncurry,core.result.Result.Insts.CoreOpsTry.branch,run]
  | some slot =>
    have hit : keyGet m.index x.val 0 0 = some slot.val := key.symm
    have lt := h.bounded _ _ hit
    let old := m.rows.val[slot.val]
    have found : m.rows.val[slot.val]? = some old := List.getElem?_eq_getElem lt
    have prev : memoAt m x.val = some old := by simp [memoAt,hit,found]
    have space := room old prev
    obtain ⟨⟨v,back⟩,get,hv,hback⟩ := spec_imp_exists
      (alloc.vec.Vec.index_mut_usize_spec m.rows slot lt)
    have heq : v = old := by
      rw [List.getElem?_eq_getElem lt] at found
      exact hv.trans (Option.some.inj found)
    clear hv
    subst v
    obtain ⟨row,push,eq⟩ := Spec'.push old entry space
    have set : (back row).val = m.rows.val.set slot.val row := by
      rw [hback,Aeneas.Std.alloc.vec.Vec.set_val_eq]
    refine ⟨{m with rows := back row},old,row,?_,?_,?_,eq,.inl prev,?_⟩
    · simp only [plan.typing.TypeMemo.try_record,lookup,Std.bind_ok,
        alloc.vec.Vec.index_mut_slice_index,uncurry,get,push,
        plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store]
    · simpa [set] using h
    · simp [memoAt,hit,set,List.getElem?_set_self lt]
    · intro y ne
      simp only [memoAt,set]
      cases find : keyGet m.index y 0 0 with
      | none => rfl
      | some i =>
        have diff : slot.val ≠ i := by
          intro same
          subst i
          exact ne (h.separate _ _ _ find hit)
        exact List.getElem?_set_ne diff

end Lemma.Link
