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
    obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
    cases hf : scaleFault m u v with
    | none => simp [hf] at he; exact .inl he.symm
    | some r => simp [hf] at he; exact .inr ⟨r, he.symm⟩

/-- A size that is a value is a positive number, and the outcome of its row. -/
theorem sizeOut_val {c : Ctx} {Φ : Frame} {m u : Nat} {oe : Outcome} {v : Value}
    (h : sizeOut c Φ m u oe = some (.val v)) :
    ∃ q, v.magnitude = some q ∧ 0 < q ∧ oe = .val v := by
  cases oe with
  | violation S hS => simp [sizeOut] at h
  | val v0 =>
    obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp h
    cases hf : scaleFault m u v0 with
    | some r => simp [hf, Ctx.raise] at he
    | none =>
      simp only [hf, Outcome.val.injEq] at he
      subst v
      refine ⟨q, hq, ?_, rfl⟩
      cases v0 <;> simp [Value.magnitude, Value.countMagnitude] at hq <;> subst q
      all_goals
        simp [scaleFault, numOf] at hf
        first | exact_mod_cast hf | (split_ifs at hf; simp_all)

end Lemma.Ir
