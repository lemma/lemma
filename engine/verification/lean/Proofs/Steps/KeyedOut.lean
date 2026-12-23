module
public import Proofs.Steps.KeyedReqs
public import Proofs.Steps.KeyedRaiseAll

/-! `keyed_rows` and `keyed_out` of `engine/src/core/eval/keyed.rs` against `keyedOut`. The raising of
violations uses the ordered sources of `KeyedRaiseAll`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists

namespace Lemma.Proofs

open Lemma.Ir

open Classical in
/-- What `keyedOut` does with the rows of a table. -/
noncomputable def KdRows (c : Ctx) (Φ : Frame) (index : Bool)
    (rows : List (Instance × List Value)) : Option Outcome :=
  if emptyParts rows ≠ [] ∨ (index ∧ ¬ Distinct rows) then
    c.raiseAll Φ ((emptyParts rows).map .keyContainsValue ++
      (if index then (conflictKeys rows).map .keysDistinct else []))
  else if Distinct rows then some (if index then .val (.keyed rows) else .val (.bool true))
  else some (.val (.bool false))

theorem kd_keyedOut_eq (c : Ctx) (Φ : Frame) (index : Bool) (vs : List Value) :
    keyedOut c Φ index vs = (c.prog.parseRows vs.length vs).bind (KdRows c Φ index) := rfl

open Classical in
/-- The requirements that `keyedOut` raises. -/
noncomputable def KdReqs (index : Bool) (rows : List (Instance × List Value)) : List Requirement :=
  (emptyParts rows).map .keyContainsValue ++
    (if index then (conflictKeys rows).map .keysDistinct else [])

theorem kd_rows_true (c : Ctx) (Φ : Frame) (rl : List (Instance × List Value))
    (hE : emptyParts rl = []) (hD : Distinct rl) :
    KdRows c Φ false rl = some (.val (.bool true)) := by
  unfold KdRows
  simp [hE, hD]

theorem kd_rows_false (c : Ctx) (Φ : Frame) (rl : List (Instance × List Value))
    (hE : emptyParts rl = []) (hD : ¬ Distinct rl) :
    KdRows c Φ false rl = some (.val (.bool false)) := by
  unfold KdRows
  simp [hE, hD]

theorem kd_rows_keyed (c : Ctx) (Φ : Frame) (rl : List (Instance × List Value))
    (hE : emptyParts rl = []) (hD : Distinct rl) :
    KdRows c Φ true rl = some (.val (.keyed rl)) := by
  unfold KdRows
  simp [hE, hD]

theorem kd_rows_raise (c : Ctx) (Φ : Frame) (index : Bool) (rl : List (Instance × List Value))
    (h : emptyParts rl ≠ [] ∨ (index = true ∧ ¬ Distinct rl)) :
    KdRows c Φ index rl = c.raiseAll Φ (KdReqs index rl) := by
  unfold KdRows KdReqs
  rw [ite_eq_left h]

theorem kd_key_le_flat {rl : List (Instance × List Value)} {r : Instance × List Value}
    (h : r ∈ rl) : r.2.length ≤ (rl.flatMap (·.2)).length := by
  rw [List.length_flatMap]
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => a.2.length) h)

/-- The requirements of the rows hold at most an eighth of the indices in values when the parts of the rows are. -/
theorem kd_reqs_small {index : Bool} {rl : List (Instance × List Value)}
    (h : (rl.flatMap (·.2)).length ≤ heapRoom) : ∀ q ∈ KdReqs index rl, HeapSpec.ReqSmall q := by
  intro q hq
  simp only [KdReqs, List.mem_append, List.mem_map] at hq
  rcases hq with ⟨v, -, rfl⟩ | hq
  · simp [HeapSpec.ReqSmall, HeapSpec.reqValueLens]
  · split at hq
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
      simp only [conflictKeys, List.mem_filterMap] at hk
      obtain ⟨a, ha, hak⟩ := hk
      split at hak
      · cases hak
        have hm : a.1 ∈ rl := List.fst_mem_of_mem_zipIdx ha
        simpa [HeapSpec.ReqSmall, HeapSpec.reqValueLens] using le_trans (kd_key_le_flat hm) h
      · cases hak
    · cases hq


theorem kd_flat_le_sum (rl : List (Instance × List Value)) :
    (rl.flatMap (·.2)).length ≤ (rl.map fun r => r.2.length + 1).sum := by
  induction rl with
  | nil => simp
  | cons r rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]; omega

end Lemma.Proofs
