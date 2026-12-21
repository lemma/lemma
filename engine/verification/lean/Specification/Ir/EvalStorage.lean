module
public import Specification.Ir.MemoStorage
public import Specification.Ir.ExpressionStorage

@[expose] public section

namespace Lemma.Ir.Execution

/-- The empty path has cell zero. Both the cell index and the separate
lookup index start with sixteen slots. -/
def heapStart (cell word : Nat) : List Event :=
  freshEvents 1 cell ++ freshEvents 16 word ++ freshEvents 16 word

/-- The ordered places of a root instance use one slot per member, even
when several of the members read the same expression. -/
def rootStorage (members stride : Nat) : List Event :=
  freshEvents members stride

/-- An instance with no arguments still stores the location of an empty
slice. A fresh chunk is needed exactly when there is no last chunk or the
last chunk already exceeds the normal chunk size. -/
def emptyArgumentStorage (g : Growth) (stride chunks : Nat) (last : Option Nat) : List Event :=
  if last.any (· ≤ 65536) then [] else g.push stride chunks

/-- Interning an existing cell does not touch any buffer. A new cell
checks its payload first, then its slot and the index if it doubles. -/
def cellStorage (payload : List Event) (g : Growth)
    (cell word used slots capacity replacement : Nat) (existing : Option Nat) : List Event :=
  if existing.isSome then [] else
    payload ++ (g.push cell used ++
      if used + 1 > slots / 2 then bufferEvents capacity word replacement else [])

/-- The first size reached by doubling the current index that can hold
the requested cells at half occupancy. Every heap starts with 16 slots. -/
def rootSlots (slots count : Nat) : Nat :=
  if 0 < slots ∧ slots / 2 < count then rootSlots (2 * slots) count else slots
termination_by 2 * count - slots
decreasing_by omega

/-- The input heap contains paths only. Admission gives distinct root
labels, so one instance, its argument chunk and one frame per member are
required. Provision space without changing the index until each insertion. -/
def rootHeapStorage (available headers capacity cell chunk word paths members slots : Nat) :
    List Event :=
  appendEvents available cell (paths + members) ++ appendEvents headers chunk 0 ++
    bufferEvents capacity word (rootSlots slots (paths + members + 1))

end Lemma.Ir.Execution
