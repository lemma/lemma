module
public import Proofs.Room.Q23All

/-! `plan::room` (`query_room`), `most_keys`, `empty_table`, `new_folds` and `argument_counts`: the
arguments that the walk of every root with no frames folds, with the members read from a table. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) (A : Annotations) (N : Nat)

theorem foldr_max_snoc (xs : List Nat) (y : Nat) :
    (xs ++ [y]).foldr max 0 = max (xs.foldr max 0) y := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.foldr_cons, ih]; omega

theorem foldr_max_le (xs : List Nat) (B : Nat) (h : ∀ x ∈ xs, x ≤ B) : xs.foldr max 0 ≤ B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    have := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    omega

/-- `most_keys`: the most key labels of a definition (`Room.κ`). -/
theorem most_keys_spec (rp : ir.program.Program) (hP : ProgramRep rp P) (h64 : Platform64) :
    plan.room.most_keys rp ⦃ r => r.val = cl (κ P) ⦄ := by
  have hdl : rp.definitions.val.length = P.definitions.length := hP.1.length_eq
  have hg := get_of_forall₂ hP.1
  have hkey : ∀ i (h1 : i < rp.definitions.val.length) (h2 : i < P.definitions.length),
      rp.definitions.val[i].key.val.length = P.definitions[i].key.length :=
    fun i h1 h2 => (hg i h1 h2).2.1.length_eq
  unfold plan.room.most_keys plan.room.most_keys_loop
  apply loop.spec_decr_nat
    (measure := fun (q : U128 × Usize) => P.definitions.length - q.2.val)
    (inv := fun q => q.2.val ≤ P.definitions.length ∧
      q.1.val = ((P.definitions.take q.2.val).map (·.key.length)).foldr max 0)
  · rintro ⟨keys, d⟩ ⟨hd, hk⟩
    dsimp only at hd hk ⊢
    unfold plan.room.most_keys_loop.body
    by_cases hlt : d < alloc.vec.Vec.len rp.definitions
    · have hlt' : d.val < P.definitions.length := by
        have := (vec_len_lt _ d).mp hlt; omega
      simp only [hlt, ↓reduceIte]
      simp only [alloc.vec.Vec.index_slice_index]
      obtain ⟨rd, hrd, hdr⟩ := PremForall₂_getElem? hP.1 d.val P.definitions[d.val]
        (List.getElem?_eq_getElem hlt')
      rw [vec_idx d hrd]
      simp only [bind_ok]
      step as ⟨i2, hi2⟩
      step with max_spec keys i2 as ⟨k1, hk1⟩
      have hd1 : d.val + 1 ≤ Usize.max := by have := rp.definitions.property; scalar_tac
      step as ⟨d2, hd2⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hd2, hk1, hk, List.take_add_one, List.getElem?_eq_getElem hlt']
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, foldr_max_snoc]
      congr 1
      rw [hi2]
      have h1 : rd.key.val.length = P.definitions[d.val].key.length := hdr.2.1.length_eq
      have h2 := rd.key.property
      have h3 := pl2_usize_max_64 h64
      have h4 : rd.key.length = rd.key.val.length := rfl
      simp only [alloc.vec.Vec.len_val, UScalar.cast_val_eq, UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact h1
    · have hge : d.val = P.definitions.length := by
        have : ¬ d.val < rp.definitions.val.length := fun h => hlt ((vec_len_lt _ d).mpr h)
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      rw [hk, hge, List.take_length]
      symm
      apply cl_of_le
      apply foldr_max_le
      intro x hx
      obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hD
      rw [← hkey i (by omega) hi]
      have := rp.definitions.val[i].key.property
      have := pl2_usize_max_64 h64
      unfold planCap
      omega
  · exact ⟨by simp, by simp⟩

/-- `empty_table`: `n` rows with no entry. -/
theorem empty_table_spec (n : Usize) :
    plan.room.empty_table n ⦃ r => r.val = List.replicate n.val (alloc.vec.Vec.new _) ⦄ := by
  unfold plan.room.empty_table plan.room.empty_table_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.room.Cnt)) × Usize) =>
      n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val = List.replicate q.2.val (alloc.vec.Vec.new _))
  · rintro ⟨out, i⟩ ⟨hi, ho⟩
    dsimp only at hi ho ⊢
    unfold plan.room.empty_table_loop.body
    by_cases hin : i < n
    · have hin' : i.val < n.val := by scalar_tac
      simp only [hin, ↓reduceIte]
      have hl : out.val.length < Usize.max := by rw [ho]; simp; scalar_tac
      step with alloc.vec.Vec.push_spec out _ hl as ⟨o1, ho1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, ho, hi1, List.replicate_succ']
    · have : i.val = n.val := by scalar_tac
      simp only [hin, ↓reduceIte, spec_ok]
      rw [ho, this]
  · exact ⟨by simp, by simp [alloc.vec.Vec.new]⟩

theorem trow_replicate (n d : Nat) :
    trow (List.replicate n (alloc.vec.Vec.new (Usize × plan.room.Cnt))) d = [] := by
  unfold trow
  by_cases h : d < n
  · simp [h, alloc.vec.Vec.new]
  · simp [h]

/-- The record of no occurrence. -/
def FoldsN.zero : FoldsN := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fun _ _ => Cnt.zero, 0⟩

/-- `new_folds`: the record of no occurrence, `n` rows of arguments. -/
theorem new_folds_spec (n : Usize) : plan.room.new_folds n ⦃ r => FoldsRep r n.val FoldsN.zero ⦄ := by
  unfold plan.room.new_folds
  step with empty_table_spec n as ⟨v, hv⟩
  have hc : cl 0 = 0 := cl_zero
  refine ⟨by simp [FoldsN.zero, hc], by simp [FoldsN.zero, hc], by simp [FoldsN.zero, hc],
    by simp [FoldsN.zero, hc], by simp [FoldsN.zero, hc], by simp [FoldsN.zero, hc],
    by simp [FoldsN.zero, hc], by simp [FoldsN.zero, hc], by simp [FoldsN.zero, hc],
    by simp [FoldsN.zero, hc], by simp [FoldsN.zero, hc], by simp [FoldsN.zero, hc],
    by simp [FoldsN.zero, hc], by simp [FoldsN.zero, hc], ?_, by simp [hv], ?_,
    by simp [FoldsN.zero, hc]⟩
  · intro d l
    simp only [FoldsN.zero, tget, hv, trow_replicate]
    exact zeroC_rep
  · intro d
    simp [hv, trow_replicate]

end Lemma.Link.RoomQ
