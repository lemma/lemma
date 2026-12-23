module
public import Specification.Ir.ConditionalQuery

@[expose] public section

namespace Lemma.Ir

namespace DecisionSchedule

/-- Process the guard at the target and then each shared guard. A
decision is local to its guard. There are no joint assignments. -/
def passes (target : Place) (guards : List Place) : List (Place × Bool) :=
  (target :: guards).flatMap fun g => [(g,false),(g,true)]

/-- A pattern survives one decision when that decision leaves at
least one viable witness. -/
def Witness (c : Ctx) (A : Annotations) (π g : Place) (b : Bool) (p : Key) : Prop :=
  ∃ k, Key.Matches p k ∧ ViableDemand c A π k ∧ ¬ SplitExclusion c A g (.decision b) k π

/-- Preserve first-encounter order while dropping patterns. The two
decisions use the same input paths for a guard. -/
def retain (test : Place → Bool → Key → Bool) (paths : List Key) (g : Place) : List Key :=
  paths.filter fun p => test g false p || test g true p

def needed (test : Place → Bool → Key → Bool) (paths : List Key) (π : Place)
    (guards : List Place) : List Key :=
  (π :: guards).foldl (retain test) paths

/-- Number of pattern visits in the two passes for each guard. -/
def visits (test : Place → Bool → Key → Bool) (paths : List Key) : List Place → Nat
  | [] => 0
  | g :: gs => 2 * paths.length + visits test (retain test paths g) gs

end DecisionSchedule
end Lemma.Ir
