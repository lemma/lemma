module
public import Proofs.Query.SizeEnsure

/-! The previous widening allowance covers the new viability traversal.
A nontrivial visit may add a member frame or a batch of projected member
frames, then push their IDs. Finished duplicates need neither operation.
The stack is checked separately and also fits this bound. -/

@[expose] public section
namespace Lemma.Size

def visitAllowance (i : Nat) := 2 * i + 2

def viabilityAllowance (P i : Nat) := 1 + 3 * P * visitAllowance i

/-- The prior rule charged both branches of a projection and a larger
constant for the abstract step. State the two charges in their old form. -/
def previousRun (C : Caps) (e P N : Nat) :=
  keyedLen C.len C.insts C.keys N + overLen C.len N + 4 * N + C.insts + e + P + 5 +
    (C.len + N + C.insts) + 1

def previousStep (C : Caps) (e q t P N W K : Nat) :=
  let step := P + previousRun C e P N + 2 * C.insts + 2
  namedLen C q t P W K + step + (P + C.insts + 1) + givenRules C + ruleLen C +
    elementRules C (P + C.insts + 1 + ruleLen C) + 1 + 1 + P

def previousRounds (C : Caps) (e q t P N W K Q : Nat) :=
  3 * P * previousStep C e q t P N W K + P * metLen W K + Q * previousRun C e P N

theorem previousRounds_eq (C : Caps) (e q t P N W K Q : Nat) :
    previousRounds C e q t P N W K Q =
      roundAdds C e q t P N W K Q + 3 * P * (2 * C.insts + 3) + Q * 2 := by
  have run : previousRun C e P N = runLen C e P N + 2 := by
    unfold previousRun runLen astepLen
    omega
  have step : previousStep C e q t P N W K =
      stepAdds C e q t P N W K + (2 * C.insts + 3) := by
    unfold previousStep stepAdds advanceLen computeLen stepOfLen
    rw [run]
    dsimp only
    omega
  unfold previousRounds roundAdds
  rw [step,run,Nat.mul_add,Nat.mul_add Q]
  omega

theorem viability_fits (C : Caps) (e q t P N W K Q : Nat) (one : 1 ≤ P) :
    roundAdds C e q t P N W K Q + viabilityAllowance P C.insts ≤
      previousRounds C e q t P N W K Q := by
  rw [previousRounds_eq]
  unfold viabilityAllowance visitAllowance
  rw [show 2 * C.insts + 3 = 2 * C.insts + 2 + 1 from rfl, Nat.mul_add (3*P) (2 * C.insts + 2) 1, Nat.mul_one]
  omega

end Lemma.Size
