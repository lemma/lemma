module
public import Specification.Ir.Primitives

@[expose] public section

namespace Lemma.Ir

theorem symbolic_result {op : Op} {args : Option (List (Sc × Dimension))} {r : Res}
    (h : symbolic op args = some r) :
    (∃ b, r = .ok (.bool b)) ∨ r = .error .precisionNotEnough ∨
    (∃ a d step tail, args = some ((.radical a,d) :: tail) ∧ r = radicalStep op a d step) ∨
    ∃ x y d e, args = some [(x,d),(y,e)] ∧ r = algebraic op x y d e := by
  have cmp {x y : ℝ} (hc : compareReal op x y = some r) : ∃ b, r = .ok (.bool b) := by
    unfold compareReal at hc
    split at hc <;> cases hc <;> exact ⟨_,rfl⟩
  unfold symbolic at h
  split at h <;> (try unfold symbolicPair at h) <;> (try split_ifs at h) <;> first
    | exact .inl (cmp h)
    | (cases h; exact .inr (.inl rfl))
    | (cases h; exact .inr (.inr (.inl ⟨_,_,_,_,rfl,rfl⟩)))
    | (cases h; exact .inr (.inr (.inr ⟨_,_,_,_,rfl,rfl⟩)))
    | cases h

theorem algebraic_result (op : Op) (x y : Sc) (d e : Dimension) :
    algebraic op x y d e = .error .divisionByZero ∨
    algebraic op x y d e = .error .precisionNotEnough ∨
    ∃ a : Radical, a.within ∧ algebraic op x y d e = .ok (make a.simplify (resultDim op d e)) := by
  unfold algebraic
  dsimp only
  split_ifs
  · exact .inl rfl
  unfold reducedResult
  split
  · exact .inr (.inl rfl)
  split
  · exact .inr (.inr ⟨_,by assumption,rfl⟩)
  · exact .inr (.inl rfl)

theorem radicalStep_value {op : Op} {a : Radical} {d : Dimension} {step : ℚ} {v : Value}
    (h : radicalStep op a d step = .ok v) : ∃ q, Fits q ∧ v = make (.num q) d := by
  cases a with
  | pair => cases h
  | single =>
    simp only [radicalStep] at h
    split_ifs at h; cases h
    rename_i hr
    exact ⟨_,hr.2.2.2.2.2.2.2,rfl⟩

end Lemma.Ir
