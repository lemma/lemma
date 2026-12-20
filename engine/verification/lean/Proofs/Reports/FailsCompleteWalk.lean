module

public import Specification.Ir.Reports
public import Proofs.TypeSound.P_OccB
public import Proofs.Common
public import Proofs.Reports.PrimaryWalk

/-! `FailsComplete`: the walks. A premise that fails at the root of a finite expression fails
innermost at the end of a walk, because every step goes to a part that is smaller. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem Walk.snoc {C N : Type} {step : C → N → Nat → C → N → Prop} :
    ∀ {ns : List Nat} {c : C} {n : N} {c' : C} {n' : N} {i : Nat} {c'' : C} {n'' : N},
      Walk step ns c n c' n' → step c' n' i c'' n'' → Walk step (ns ++ [i]) c n c'' n''
  | [], c, n, c', n', i, c'', n'', hw, hs => by
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨c'', n'', hs, rfl, rfl⟩
  | j :: ns, c, n, c', n', i, c'', n'', hw, hs => by
    obtain ⟨c₁, n₁, h1, h2⟩ := hw
    exact ⟨c₁, n₁, h1, Walk.snoc h2 hs⟩

end Lemma.Ir
