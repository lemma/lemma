module
public import Proofs.Encode.IntakeTotal

/-! The first entry of a key, as the index of a request gives it. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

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

end Lemma.Link.Encode
