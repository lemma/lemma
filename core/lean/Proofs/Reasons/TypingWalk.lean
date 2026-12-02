module
public import Proofs.Reasons.TypingWalkFinal

/-! `WalkTheory`: what the proof of the loop of `no_type_paths` takes of the Lean. -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link

theorem walkTheory (P : Program) : WalkTheory P where
  init := fun root => tbinv_init P root
  step := fun _ _ _ _ h hit => tbinv_step h hit
  room := fun _ _ _ _ h hit => tbinv_room h hit
  length := fun _ _ h => tbinv_length h
  ok := fun _ _ _ hr h x hx => tReach_ok hr (tbinv_sound h x hx)
  kids := fun it => kids_sorted P it
  final := fun _ _ hr hal h => walk_final hr hal h

end Lemma.Link
