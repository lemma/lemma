module
public import Specification.Ir.VectorGrowth

/-! The request walk holds IDs of values yet to be visited. Each ID on
the stack stands for one occurrence in the supplied tree, including
repeated references to a shared item. Popping leaves spare slots.
The following scan records each amount ID once per occurrence. Each
list item contributes at most two endpoints. The ordered IDs serve both
the path walk and the read bound. -/
@[expose] public section

namespace Lemma.Ir.Execution

/-- Prefixes include the request for a slot refused by the host. A push
that reuses a popped slot or spare capacity adds no allocation event. -/
inductive TreeWrites (limit : Nat) : List Event → Prop where
  | empty : TreeWrites limit []
  | push {capacity stride top : Nat} :
      stride ≤ 8 → top < limit →
      TreeWrites limit (bufferEvents capacity stride (top + 1))
  | append {xs ys} : TreeWrites limit xs → TreeWrites limit ys → TreeWrites limit (xs ++ ys)

theorem TreeWrites.record {limit k stride : Nat} {g : Growth}
    (size : stride ≤ 8) (few : k < limit) :
    TreeWrites limit (g.push stride k) :=
  .push (capacity := g.capacity k) size few

end Lemma.Ir.Execution
