module
public import Specification.Ir.VectorGrowth

@[expose] public section

namespace Lemma.Ir.Execution

/-- Preallocate one entry per root. Dependencies use the remaining capacity
before asking for more. The initial hash index always has sixteen slots. -/
def memoStart (roots entry word : Nat) : List Event :=
  freshEvents roots entry ++ freshEvents 16 word

/-- A new entry first needs space at the end of the dense vector. Above
half occupancy it also needs a replacement index before publication. -/
def memoWrite (capacity entry word used slots replacement : Nat) : List Event :=
  appendEvents capacity entry used ++
    if used + 1 > slots / 2 then freshEvents replacement word else []

end Lemma.Ir.Execution
