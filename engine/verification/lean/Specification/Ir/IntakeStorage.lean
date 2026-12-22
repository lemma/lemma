module
public import Specification.Ir.ExpressionStorage

@[expose] public section

namespace Lemma.Ir.Execution


/-- On the way down, each new path gets one fact. Reserving the fact
first makes publishing its index safe. Creating the first index needs
sixteen empty slots. The dense entry and any replacement slots follow. -/
def pathFactEvents (available stride used word : Nat) (first : Bool)
    (insert : List Event) : List Event :=
  appendEvents available stride used ++
    ((if first then freshEvents 16 word else []) ++ insert)

/-- At each cache miss the ancestor stack and the two dense path
tables are bounded by heap IDs. The sparse slots grow only when needed.
The last operation may be a refused reservation. -/
inductive PathWrites (limit : Nat) : List Event → Prop where
  | empty : PathWrites limit []
  | push {capacity stride k} : stride ≤ 96 → k < limit →
      PathWrites limit (appendEvents capacity stride k)
  | start {word} : word ≤ 8 → PathWrites limit (freshEvents 16 word)
  | insert {g : Growth} {entry word used slots replacement} {present : Bool} :
      entry ≤ 32 → word ≤ 8 → used < limit → replacement ≤ 2 * slots →
      PathWrites limit (indexedEvents g entry word used slots replacement present)
  | append {xs ys} : PathWrites limit xs → PathWrites limit ys → PathWrites limit (xs ++ ys)

end Lemma.Ir.Execution
