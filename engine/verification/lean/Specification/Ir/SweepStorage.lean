module
public import Specification.Ir.PlaceStorage

@[expose] public section

namespace Lemma.Ir.Execution

/-- Member and unit expansion ask for a frame before inserting its place.
The frame may already exist even when the place is new. A refused frame
ends the trace before the corresponding index or ordered row is touched. -/
inductive SweepWrites (frame places : List Event → Prop) : List Event → Prop where
  | empty : SweepWrites frame places []
  | intern {xs ys} : SweepWrites frame places xs → frame ys → SweepWrites frame places (xs ++ ys)
  | insert {xs ys} : SweepWrites frame places xs → places ys → SweepWrites frame places (xs ++ ys)

end Lemma.Ir.Execution
