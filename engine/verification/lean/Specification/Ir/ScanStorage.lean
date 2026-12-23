module
public import Specification.Ir.SearchStorage
public import Specification.Ir.PlaceStorage
public import Specification.Ir.TypeStorage

@[expose] public section

namespace Lemma.Ir.Execution

/-- Discovery keeps separate indexes for pending places, instances and
ready values. Their ordered rows and the work stack start empty. -/
def scanStart (word : Nat) : List Event :=
  typeStart word ++ typeStart word ++ typeStart word

/-- A ready value is scheduled only on its first encounter. The stack
uses its previous high-water mark even after several pops. -/
def scanReady (index : List Event) (growth : SearchGrowth)
    (word high top : Nat) (added : Bool) : List Event :=
  index ++ if added then growth.pushes word high top 1 else []

theorem scanReady_spare (index : List Event) (growth : SearchGrowth)
    (word high top : Nat) (spare : top < high) :
    scanReady index growth word high top true = index := by
  simp [scanReady, SearchGrowth.pushes, Nat.sub_eq_zero_of_le spare, Growth.writes]

end Lemma.Ir.Execution
