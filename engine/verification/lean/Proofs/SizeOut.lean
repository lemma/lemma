module
public import Specification.Ir.Meaning

@[expose] public section

namespace Lemma.Ir

theorem sizeOut_cases {c : Ctx} {Φ : Frame} {m u : Nat} {oe o : Outcome}
    (h : sizeOut c Φ m u oe = some o) :
    o = oe ∨ ∃ r, o = c.raise Φ r := by
  cases oe with
  | violation => cases h; exact .inl rfl
  | val v =>
    simp only [sizeOut] at h
    split at h
    · split at h
      · exact .inr ⟨_, (Option.some.inj h).symm⟩
      · exact .inl (Option.some.inj h).symm
    · contradiction

/-- A size that is a value is a number greater than zero, and the outcome of its row. -/
theorem sizeOut_val {c : Ctx} {Φ : Frame} {m u : Nat} {oe : Outcome} {v : Value}
    (h : sizeOut c Φ m u oe = some (.val v)) :
    ∃ q, numOf v = some q ∧ 0 < q ∧ oe = .val v := by
  cases oe with
  | violation S hS => simp [sizeOut] at h
  | val v0 =>
    simp only [sizeOut] at h
    split at h
    · rename_i q hq
      split at h
      · simp [Ctx.raise] at h
      · rename_i hp
        simp only [Option.some.injEq, Outcome.val.injEq] at h
        subst h
        exact ⟨q, hq, not_le.mp hp, rfl⟩
    · contradiction

end Lemma.Ir
