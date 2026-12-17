module
public import Specification.Link.Objects
public import Proofs.F1.Support

@[expose] public section

namespace Lemma.Link

open Lemma.Ir RoomLedger

theorem operandObjs_length (v : Value) : (operandObjs v).length = F1.operandCells v := by
  cases v <;> try rfl
  rename_i x d
  cases x <;> rfl

theorem optionalOperand_length (v : Option Value) :
    (v.toList.flatMap operandObjs).length ≤ 7 := by
  cases v with
  | none => exact Nat.zero_le _
  | some v => simpa [operandObjs_length] using F1.operandCells_le v

open RoomCount (srcsOf)

/-- The violation of an outcome is among its objects. -/
theorem srcsOf_sub_outObjs (c : Ctx) (Φ : Frame) (o : Outcome) :
    ∀ x ∈ srcsOf (some o), x ∈ outObjs c Φ o := by
  intro x hx
  cases o with
  | val v => simp [srcsOf] at hx
  | violation S hS =>
    simp only [srcsOf, List.mem_singleton] at hx
    subst hx
    match S, hS with
    | [s], _ =>
      by_cases he : s.subject = c.subject Φ
      · obtain ⟨sb, sr⟩ := s
        simp only at he
        subst he
        simp [outObjs, raiseObjs]
      · simp [outObjs, he]
    | s :: t :: u, _ => simp [outObjs]

theorem outObjs_length (c : Ctx) (Φ : Frame) (o : Outcome) : (outObjs c Φ o).length ≤ 7 := by
  cases o with
  | val v => exact (operandObjs_length v).trans_le (F1.operandCells_le v)
  | violation ss ne =>
    cases ss with
    | nil => simp [outObjs]
    | cons s tail =>
      cases tail with
      | cons => simp [outObjs]
      | nil =>
        simp only [outObjs]
        split
        · simp only [raiseObjs, List.length_append]
          cases s.requirement <;> simp [reqInterns]
        · simp

theorem unit_search_budget {n b r reads leaves nodes : Nat} (pos : 0 < b)
    (read : reads ≤ r) (raw : n ≤ r) (leaf : leaves ≤ b) (tree : nodes ≤ (2 * n + 1) * b) :
    2 * (nodes * (0 + 5) + 2 * n + reads + (n + 7) * leaves + (16 + 9 * n) + 6) ≤
      Room.Cm * (b * (28 + 9 * n) + 15 * r) := by
  have objs := Nat.mul_le_mul_left (n + 7) leaf
  simp only [Room.Cm, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm n b,
    Nat.mul_left_comm b] at tree objs ⊢
  omega

end Lemma.Link
