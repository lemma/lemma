module
public import Generated.Funs
public import Proofs.Memo.Index
public import Proofs.CommonRust

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.InspectionMarks

open eval.query.inspection

variable {memo : eval.outcome.Memo} {marks : Slice Bool} {p : eval.outcome.Place}
    {e : eval.outcome.Entry} {i : Nat}

theorem locate (agrees : MemoIndexAgrees memo) (unique : (memo.entries.val.map (·.place)).Nodup)
    (entry : memo.entries.val[i]? = some e) (place : e.place = p) :
    ∃ j : Usize, eval.outcome.Memo.index_of memo p = ok (some j) ∧ j.val = i := by
  obtain ⟨o, ho, hx⟩ := s1_spec_exists (MemoSpec.index_of_exact memo p agrees unique)
  have same := (hx i).mpr ⟨e,entry,place⟩
  cases o with
  | none => cases same
  | some j => exact ⟨j,ho,Option.some.inj same⟩

theorem mark_spec (agrees : MemoIndexAgrees memo) (unique : (memo.entries.val.map (·.place)).Nodup)
    (entry : memo.entries.val[i]? = some e) (place : e.place = p) (index : i < marks.val.length) :
    mark memo marks p ⦃ next => next.val = marks.val.set i true ⦄ := by
  obtain ⟨j,found,rfl⟩ := locate agrees unique entry place
  unfold mark
  simp only [found,bind_ok]
  step with Slice.update_spec marks j true (by simpa using index) as ⟨next,h⟩
  simp [h,Slice.set_val_eq]

def AtIndex (memo : eval.outcome.Memo) (frame : Usize) (parts : List Usize) (i : Nat) : Prop :=
  ∃ x ∈ parts, ∃ e, memo.entries.val[i]? = some e ∧ e.place = ⟨frame,x⟩

theorem operands_spec (agrees : MemoIndexAgrees memo) (unique : (memo.entries.val.map (·.place)).Nodup)
    (frame : Usize) (parts : Slice Usize)
    (earlier : ∀ x ∈ parts.val, ∃ i < marks.val.length, ∃ e, memo.entries.val[i]? = some e ∧
      e.place = ⟨frame,x⟩) :
    operands memo marks frame parts ⦃ next => next.val.length = marks.val.length ∧
      ∀ j, next.val[j]? = some true ↔ marks.val[j]? = some true ∨ AtIndex memo frame parts.val j ⦄ := by
  unfold operands operands_loop operands_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : Slice Bool × Usize) => parts.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ parts.val.length ∧ q.1.val.length = marks.val.length ∧
      ∀ j, q.1.val[j]? = some true ↔ marks.val[j]? = some true ∨
        AtIndex memo frame (parts.val.take q.2.val) j)
  · rintro ⟨L,k⟩ ⟨limit,len,inv⟩
    dsimp only at limit len inv ⊢
    by_cases next : k.val < parts.val.length
    · have lt := (slice_len_lt parts k).mpr next
      simp only [lt, ↓reduceIte]
      step with Slice.index_usize_spec parts k (by scalar_tac) as ⟨x,hx⟩
      have atK : parts.val[k.val]? = some x := by rw [List.getElem?_eq_getElem next,hx]
      obtain ⟨i,hi,e,atI,eq⟩ := earlier x (List.mem_of_getElem? atK)
      have inL : i < L.val.length := by rwa [len]
      step with mark_spec agrees unique atI eq inL as ⟨L',updated⟩
      step as ⟨k',succ⟩
      refine ⟨by omega,by simp [updated,len],fun j => ?_,by omega⟩
      have atX : AtIndex memo frame (parts.val.take k'.val) j ↔
          AtIndex memo frame (parts.val.take k.val) j ∨ j = i := by
        rw [succ,List.take_add_one,atK]
        simp only [Option.toList_some,AtIndex,List.mem_append,List.mem_singleton]
        constructor
        · rintro ⟨y,h | rfl,f,hf,hy⟩
          · exact .inl ⟨y,h,f,hf,hy⟩
          · obtain ⟨a,ha,va⟩ := locate agrees unique atI eq
            obtain ⟨b,hb,vb⟩ := locate agrees unique hf hy
            rw [ha] at hb
            simp only [ok.injEq,Option.some.injEq] at hb
            subst b
            exact .inr (vb.symm.trans va)
        · rintro (⟨y,h,rest⟩ | rfl)
          · exact ⟨y,.inl h,rest⟩
          · exact ⟨x,.inr rfl,e,atI,eq⟩
      rw [atX,updated,List.getElem?_set]
      by_cases same : j = i
      · simp [same,inL]
      · simp [same,Ne.symm same,inv j]
    · have stop : ¬ k < Slice.len parts := mt (slice_len_lt parts k).mp next
      simp only [stop, ↓reduceIte,spec_ok]
      have eq : k.val = parts.val.length := by omega
      rw [eq,List.take_length] at inv
      exact ⟨len,inv⟩
  · simp [AtIndex]

end Lemma.Link.InspectionMarks
