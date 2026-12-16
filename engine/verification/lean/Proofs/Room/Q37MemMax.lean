module
public import Proofs.Room.Q36Glob

/-! `plan::room` (`query_room`), the most reads and families of the record of a member
(`mem_max`, `Room.memMax`): the greatest entry of the rows that the first walk gives. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

theorem le_foldr_max {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem foldr_max_le {l : List Nat} {c : Nat} (h : ∀ x ∈ l, x ≤ c) : l.foldr max 0 ≤ c := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldr_cons]
    exact max_le (h y (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem cl_foldr_max (l : List Nat) : cl (l.foldr max 0) = (l.map cl).foldr max 0 := by
  induction l with
  | nil => simp [cl_zero]
  | cons y l ih => simp only [List.foldr_cons, List.map_cons, ← ih, cl_max]

theorem rfind_mem {v : List (Usize × U128)} {l : Nat} {y : U128} (h : rfind v l = some y) :
    ∃ x ∈ v, x.1.val = l ∧ x.2 = y := by
  unfold rfind at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨x, List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx, rfl⟩

/-- The greatest entry of a row is the greatest value of the labels of the members. -/
theorem rowMax_eq (row : List (Usize × U128)) (D : Definition) (V : Nat → Nat)
    (hval : ∀ l, ((rfind row l).getD 0#u128).val = cl (V l)) (hin : RowIn D row) :
    (row.map (·.2.val)).foldr max 0 = cl ((D.members.map fun m => V m.label).foldr max 0) := by
  apply le_antisymm
  · apply foldr_max_le
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1, m, hm, hml⟩ := hin y hy
    have := hval y.1.val
    rw [h1, Option.getD_some] at this
    rw [this]
    apply cl_mono
    apply le_foldr_max
    rw [← hml]
    exact List.mem_map.mpr ⟨m, hm, rfl⟩
  · rw [cl_foldr_max]
    apply foldr_max_le
    intro x hx
    simp only [List.map_map, List.mem_map, Function.comp] at hx
    obtain ⟨m, -, rfl⟩ := hx
    rw [← hval m.label]
    cases hr : rfind row m.label with
    | none => simp
    | some y =>
      obtain ⟨z, hz, -, rfl⟩ := rfind_mem hr
      exact le_foldr_max (List.mem_map.mpr ⟨z, hz, rfl⟩)

/-- The inner loop of `mem_max`: the greatest entry of the row `d`. -/
theorem mem_max_row_spec (mem : alloc.vec.Vec (alloc.vec.Vec (Usize × U128))) (d : Usize)
    (row : alloc.vec.Vec (Usize × U128)) (hv : mem.val[d.val]? = some row) (m0 : U128) :
    plan.room.query_room_with_loop0_loop0 mem m0 d 0#usize ⦃ r =>
      r.val = max m0.val ((row.val.map (·.2.val)).foldr max 0) ⦄ := by
  unfold plan.room.query_room_with_loop0_loop0
  apply loop.spec_decr_nat (measure := fun (q : U128 × Usize) => row.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ row.val.length ∧
      q.1.val = max m0.val (((row.val.take q.2.val).map (·.2.val)).foldr max 0))
  · rintro ⟨mm, i⟩ ⟨hi, hmm⟩
    dsimp only at hi hmm ⊢
    unfold plan.room.query_room_with_loop0_loop0.body
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hv]
    simp only [bind_ok]
    by_cases hil : i < alloc.vec.Vec.len row
    · have hil' : i.val < row.val.length := by
        have := alloc.vec.Vec.len_val row; scalar_tac
      simp only [hil, ↓reduceIte]
      step as ⟨k, b, hkb0⟩
      step with max_spec mm b as ⟨mm1, hmm1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hmm1, hmm, hi1, List.take_succ_eq_append_getElem hil', List.map_append,
        List.map_singleton, foldr_max_append, ← hkb0]
      dsimp only
      omega
    · have hil' : ¬ i.val < row.val.length := by
        have := alloc.vec.Vec.len_val row; scalar_tac
      simp only [hil, ↓reduceIte, spec_ok]
      have hie : i.val = row.val.length := by omega
      rw [hmm, hie, List.take_length]
  · refine ⟨by simp, by simp⟩

theorem foldr_max_init (a : List Nat) (c : Nat) : a.foldr max c = max (a.foldr max 0) c := by
  induction a with
  | nil => simp
  | cons y a ih => simp only [List.foldr_cons, ih]; omega

theorem foldr_max_flatMap {α : Type} (l : List α) (f : α → List Nat) :
    (l.flatMap f).foldr max 0 = (l.map fun x => (f x).foldr max 0).foldr max 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.foldr_append, foldr_max_init, ih]
    simp only [List.map_cons, List.foldr_cons]

/-- The greatest value of the labels of the members of `d`. -/
def rowV (P : Program) (V : Nat → Nat → Nat) (d : Nat) : Nat :=
  (P.definitions[d]?).elim 0 fun D => (D.members.map fun m => V d m.label).foldr max 0

theorem memMax_range (P : Program) (V : Nat → Nat → Nat) :
    ((P.definitions.zipIdx).flatMap fun p => p.1.members.map fun m => V p.2 m.label).foldr max 0 =
      ((List.range P.definitions.length).map (rowV P V)).foldr max 0 := by
  rw [foldr_max_flatMap]
  rw [zipIdx_map_range P.definitions (fun D q => (D.members.map fun m => V q m.label).foldr max 0) 0]
  rfl

/-- `mem_max`: the greatest entry of the rows. -/
theorem mem_max_spec (P : Program) (mem : alloc.vec.Vec (alloc.vec.Vec (Usize × U128))) (n : Usize)
    (hn : n.val = P.definitions.length) (hlen : mem.val.length = P.definitions.length)
    (V : Nat → Nat → Nat) (hval : ∀ dd l, (mgetU mem.val dd l).val = cl (V dd l))
    (hin : ∀ dd D, P.definitions[dd]? = some D → RowIn D (trow mem.val dd)) :
    plan.room.query_room_with_loop0 n mem 0#u128 0#usize ⦃ r =>
      r.val = cl (((P.definitions.zipIdx).flatMap fun p =>
        p.1.members.map fun m => V p.2 m.label).foldr max 0) ⦄ := by
  have hrow : ∀ d (hd : d < P.definitions.length),
      (((mem.val[d]'(by omega)).val.map (·.2.val)).foldr max 0) = cl (rowV P V d) := by
    intro d hd
    have hD : P.definitions[d]? = some P.definitions[d] := List.getElem?_eq_getElem hd
    have ht : trow mem.val d = (mem.val[d]'(by omega)).val := by
      unfold trow; rw [List.getElem?_eq_getElem (by omega)]; rfl
    unfold rowV
    rw [hD, ← ht]
    exact rowMax_eq _ _ (V d) (fun l => hval d l) (hin d _ hD)
  rw [memMax_range, cl_foldr_max, List.map_map]
  unfold plan.room.query_room_with_loop0
  apply loop.spec_decr_nat (measure := fun (q : U128 × Usize) => P.definitions.length - q.2.val)
    (inv := fun q => q.2.val ≤ P.definitions.length ∧
      q.1.val = ((List.range q.2.val).map (cl ∘ rowV P V)).foldr max 0)
  · rintro ⟨mm, d⟩ ⟨hd, hmm⟩
    dsimp only at hd hmm ⊢
    unfold plan.room.query_room_with_loop0.body
    by_cases hdn : d < n
    · have hdn' : d.val < P.definitions.length := by scalar_tac
      simp only [hdn, ↓reduceIte]
      step with mem_max_row_spec mem d _ (List.getElem?_eq_getElem (by omega)) mm as ⟨mm1, hmm1⟩
      step as ⟨d1, hd1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hmm1, hmm, hrow d.val hdn', hd1, foldr_max_range_succ]
      rfl
    · have hdn' : ¬ d.val < P.definitions.length := by scalar_tac
      simp only [hdn, ↓reduceIte, spec_ok]
      have hde : d.val = P.definitions.length := by omega
      rw [hmm, hde]
  · refine ⟨by simp, by simp⟩

end Lemma.Link.RoomQ
