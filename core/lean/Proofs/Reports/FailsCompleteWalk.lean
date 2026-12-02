module

public import Specification.Ir.Reports
public import Proofs.TypeSound.P_OccB

/-! `FailsComplete`: the walks. A premise that fails at the root of a finite expression fails
innermost at the end of a walk, because every step goes to a part that is smaller. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- A relation that fails at a node fails innermost at the end of a walk, when every step shrinks a
measure of the node. -/
theorem Walk.failsAt_exists {C N : Type} (step : C → N → Nat → C → N → Prop) (R : C → N → Prop)
    (μ : N → Nat) (hμ : ∀ c n i c' n', step c n i c' n' → μ n' < μ n) (c : C) (n : N)
    (h : ¬ R c n) : ∃ path, Walk.FailsAt step R c n path := by
  suffices key : ∀ k (c : C) (n : N), μ n = k → ¬ R c n → ∃ path, Walk.FailsAt step R c n path from
    key _ c n rfl h
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro c n hk h
  by_cases hall : ∀ i c' n', step c n i c' n' → R c' n'
  · exact ⟨[], h, c, n, ⟨rfl, rfl⟩, h, hall⟩
  · push Not at hall
    obtain ⟨i, c', n', hs, hn⟩ := hall
    obtain ⟨p, _, c'', n'', hw, hi⟩ := ih (μ n') (hk ▸ hμ _ _ _ _ _ hs) c' n' rfl hn
    exact ⟨i :: p, h, c'', n'', ⟨c', n', hs, hw⟩, hi⟩

theorem Walk.snoc {C N : Type} {step : C → N → Nat → C → N → Prop} :
    ∀ {ns : List Nat} {c : C} {n : N} {c' : C} {n' : N} {i : Nat} {c'' : C} {n'' : N},
      Walk step ns c n c' n' → step c' n' i c'' n'' → Walk step (ns ++ [i]) c n c'' n''
  | [], c, n, c', n', i, c'', n'', hw, hs => by
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨c'', n'', hs, rfl, rfl⟩
  | j :: ns, c, n, c', n', i, c'', n'', hw, hs => by
    obtain ⟨c₁, n₁, h1, h2⟩ := hw
    exact ⟨c₁, n₁, h1, Walk.snoc h2 hs⟩

theorem Expr.sizeOf_lt_of_getElem? {e p : Expr} {i : Nat} (h : e.parts[i]? = some p) :
    SizeOf.sizeOf p < SizeOf.sizeOf e :=
  Expr.sizeOf_lt_of_mem_parts (List.mem_of_getElem? h)

theorem Ann.sizeOf_lt_of_getElem? {a p : Ann} {i : Nat} (h : a.parts[i]? = some p) :
    SizeOf.sizeOf p < SizeOf.sizeOf a := by
  have hm := List.mem_of_getElem? h
  obtain ⟨r, l, n, t, ps⟩ := a
  have := List.sizeOf_lt_of_mem hm
  simp only [Ann.parts] at hm this
  simp only [Ann.node.sizeOf_spec]
  omega

theorem Expr.bodyOp_parts {e l b : Expr} (h : e.bodyOp? = some (l, b)) : e.parts = [l, b] := by
  cases e <;> simp_all [Expr.bodyOp?, Expr.parts]

end Lemma.Ir
