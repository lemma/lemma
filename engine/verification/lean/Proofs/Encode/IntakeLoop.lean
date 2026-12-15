module
public import Proofs.Encode.IntakeTotal

/-! The loops of `intake`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

theorem weight_spec (v : eval.request.ReqVal) :
    eval.intake.weight v ⦃ r => r.val = rustWeight v ⦄ := by
  cases v <;> simp [eval.intake.weight, rustWeight, alloc.vec.Vec.len]

/-- The index of a request gives the first entry of the key of an entry, which is the entry itself
exactly when it is the first of its key. -/
theorem firstEntry_of_entry {rq : eval.request.Request}
    (hidx : ∀ k : Nat, firstEntry rq k = rq.entries.val.findIdx? (fun e => e.1.val == k))
    {i : Nat} {key w : Usize} (hei : rq.entries.val[i]? = some (key, w)) :
    ∃ j, firstEntry rq key.val = some j ∧ (j = i ↔ FirstEntry rq.entries.val i) := by
  rw [hidx]
  have hil : i < rq.entries.val.length := (List.getElem?_eq_some_iff.mp hei).1
  have hpi : (rq.entries.val[i].1.val == key.val) = true := by
    rw [List.getElem?_eq_getElem hil] at hei
    simp [Option.some.inj hei]
  cases h : rq.entries.val.findIdx? (fun e => e.1.val == key.val) with
  | none =>
    exact absurd hpi (by simpa using List.findIdx?_eq_none_iff.mp h _ (List.getElem_mem hil))
  | some j =>
    obtain ⟨hjl, hpj, hbefore⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    have hji : j ≤ i := by
      by_contra hlt
      exact absurd hpi (by simpa using hbefore i (by omega))
    refine ⟨j, rfl, ⟨?_, ?_⟩⟩
    · rintro rfl j' hj' e e' he he' heq
      rw [hei] at he'
      obtain rfl := Option.some.inj he'
      have hj'l : j' < rq.entries.val.length := (List.getElem?_eq_some_iff.mp he).1
      rw [List.getElem?_eq_getElem hj'l] at he
      have := hbefore j' hj'
      rw [Option.some.inj he] at this
      simp [heq] at this
    · intro hf
      by_contra hne
      have hj' : rq.entries.val[j]? = some rq.entries.val[j] := List.getElem?_eq_getElem hjl
      refine hf j (by omega) _ _ hj' hei ?_
      have : rq.entries.val[j].1.val = key.val := by simpa using hpj
      exact UScalar.eq_of_val_eq this

theorem cast_usize_u128' (x : Usize) : (UScalar.cast .U128 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  have h1 := x.hBounds
  have h2 : UScalarTy.Usize.numBits ≤ 64 := by
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  have h3 : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) h2
  have h4 : 2 ^ 64 < 2 ^ UScalarTy.U128.numBits := by simp [UScalarTy.numBits]
  omega

open Classical in
theorem sum_range_first_succ (ent : List (Usize × Usize)) (f : Nat → Nat) (i : Nat) :
    (∑ t ∈ (Finset.range (i + 1)).filter (FirstEntry ent), f t) =
      (∑ t ∈ (Finset.range i).filter (FirstEntry ent), f t) +
        (if FirstEntry ent i then f i else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : FirstEntry ent i
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_insert (by simp)]
    ring
  · simp [h]

end Lemma.Link.Encode
