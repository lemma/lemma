module
public import Proofs.Machine.BytesFreeCandidate
public import Proofs.Query.RustDecide

/-! A Top lookup builds a separate filtered vector for each place it
actually tests. Unequal arities and a failed place stop before another copy. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.query.decide Lemma.eval.query.table Lemma.Link.QueryDecide

namespace Lemma.Machine.GlobalBytes

abbrev filterBody (h : eval.heap.Heap) (rs : Slice Rep) (keys parts : Slice Usize)
    (z : Bool × Usize) := lookup_row_loop0.body h rs keys parts z.1 z.2

def FilteredAt (h : eval.heap.Heap) (rs : Slice Rep) (keys parts : Slice Usize)
    (z : Bool × Usize) (out : ControlFlow (Bool × Usize) Bool) :=
  match out with
  | .done b => b = z.1 ∧ (z.1 = false ∨ rs.val.length ≤ z.2.val)
  | .cont (b,j) => z.1 = true ∧ keys.val.length = parts.val.length ∧
    ∃ v r, lookup_row_loop0_loop0 keys parts z.2 (alloc.vec.Vec.new _) 0#usize = ok v ∧
      v.val = selIds z.2 (keys.val.zip parts.val) ∧ v.val.length ≤ parts.val.length ∧
      PushRoom v.val.length idBytes ∧ rs.val[z.2.val]? = some r ∧
      place_matches h r v.deref = ok b ∧ PlaceMatchPath h r v.deref b ∧ j.val = z.2.val + 1

def FilteredKeys (h : eval.heap.Heap) (rs : Slice Rep) (keys parts : Slice Usize) (b : Bool) :=
  MatchReads h ∧ History (filterBody h rs keys parts) (FilteredAt h rs keys parts)
    (decide (keys.len = parts.len),0#usize) b

theorem filteredKeys {nodes h rs keys parts b} (wf : WfHeap nodes h) (small : CellsSmall h)
    (cap : (parts : Slice Usize).val.length ≤ 2^51)
    (call : lookup_row h rs keys parts = ok b) : FilteredKeys h rs keys parts b := by
  refine ⟨matchReads wf small,?_⟩
  refine (historyOfCall (fun z : Bool × Usize => z.1 = true → keys.val.length = parts.val.length)
    (fun _ => True) (work := FilteredAt h rs keys parts) (s := (decide (keys.len = parts.len),0#usize))
    (body := filterBody h rs keys parts) call ?_ ?_).1
  · intro eq
    have same := of_decide_eq_true eq
    scalar_tac
  rintro ⟨go,g⟩ inv out body
  dsimp only [filterBody,lookup_row_loop0.body] at body
  cases go with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at body
    cases Result.ok_injective body
    exact ⟨⟨rfl,.inl rfl⟩,True.intro⟩
  | true =>
    have same := inv rfl
    simp only [↓reduceIte] at body
    split at body
    · obtain ⟨v,run,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨r,idx,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨hit,test,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      have eq := spec_at (lookup_row_inner_spec keys parts same g (alloc.vec.Vec.new _)
        0#usize (by simp) (by simp [selIds])) run
      have len : v.val.length ≤ parts.val.length := by
        rw [eq,selIds]
        exact (List.length_filterMap_le ..).trans (by simp)
      exact ⟨⟨rfl,same,v,r,run,eq,len,pushRoom (keyed_vec_fits (by omega) (by decide)) (by decide),
        QueryCanon.slice_index_eq_ok idx,test,placeMatchPath (matchReads wf small) test,
        by simpa using (usize_add_eq_ok.mp inc).2⟩,fun _ => same⟩
    · cases Result.ok_injective body
      exact ⟨⟨rfl,.inr (by dsimp only; scalar_tac)⟩,True.intro⟩

end Lemma.Machine.GlobalBytes
