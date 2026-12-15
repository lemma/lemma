module
public import Specification.Ir.Room

/-! The steps of a global walk within `Room.Gst`: with at most `Cm * framesOf q` canonical instances
of each definition `q`, each with at most `appsOf q + rowLists q * (N + 1)` children, the steps (one
per child of each canonical instance) are at most `Gst`. -/

@[expose] public section

namespace Lemma.Ir.Room

theorem sum_range_le (n : Nat) (f g : Nat → Nat) (h : ∀ q < n, f q ≤ g q) :
    ((List.range n).map f).sum ≤ ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
    have := ih (fun q hq => h q (by omega))
    have := h n (by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- The steps of a global walk within `Gst`, for the instances `cnt q` of each definition. -/
theorem steps_le_Gst (P : Program) (A : Annotations) (N : Nat) (cnt : Nat → Nat)
    (h : ∀ q < P.definitions.length, cnt q ≤ Cm * P.framesOf A N q) :
    ((List.range P.definitions.length).map fun q =>
      cnt q * (appsOf P A q + rowLists P q * (N + 1))).sum ≤ Gst P A N := by
  unfold Gst
  rw [← List.sum_map_mul_left]
  apply sum_range_le
  intro q hq
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (h q hq)

end Lemma.Ir.Room
