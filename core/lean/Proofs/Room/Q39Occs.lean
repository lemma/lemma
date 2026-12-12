module
public import Proofs.Room.Q38Fields

/-! `plan::room` (`query_room`), the occurrences of the walk without regions are those of
`Room.allOcc` (`allOcc_tri`), so the greatest values of the folds are those of `Room.maxOcc`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) (A : Annotations) (N : Nat)

theorem zipIdx_flatMap_range {α β : Type} (defs : List α) (G : α → Nat → List β) :
    (defs.zipIdx).flatMap (fun p => G p.1 p.2) =
      (List.range defs.length).flatMap (fun q => (defs[q]?).elim [] (fun D => G D q)) := by
  rw [List.flatMap_def, List.flatMap_def,
    Lemma.Link.zipIdx_map_range defs G []]

/-- The occurrences of every root, as the walk without regions folds them. -/
theorem allOcc_tri (reg : Bool) (Fr : Nat → Nat) :
    (allOcc P A N).map (·.2) = (occW P A N reg Fr).map tri := by
  unfold allOcc
  rw [occW_eq, List.map_flatMap]
  simp only [List.map_flatMap, List.map_map, Function.comp_def, List.map_id']
  unfold occWG
  rw [List.map_flatMap]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [zipIdx_flatMap_range P.definitions
    (fun D q => (D.roots A q).flatMap fun r => occE P A N (rootEnv P A N q) r.1 r.2)]
  apply List.flatMap_congr
  intro d _
  unfold occDG
  cases P.definitions[d]? with
  | none => rfl
  | some D =>
    simp only [Option.elim]
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro x _
    rw [occO_tri]

/-- A greatest value over every occurrence is one over the occurrences of the walk. -/
theorem maxOcc_eq (reg : Bool) (Fr : Nat → Nat) (q : Env → Expr → Ann → Nat) :
    maxOcc P A N q = ((occW P A N reg Fr).map fun o => q o.W o.e o.a).foldr max 0 := by
  unfold maxOcc
  have h := congrArg (List.map fun t : Env × Expr × Ann => q t.1 t.2.1 t.2.2) (allOcc_tri P A N reg Fr)
  simp only [List.map_map, Function.comp_def] at h
  rw [h]
  rfl

end Lemma.Link.RoomQ
