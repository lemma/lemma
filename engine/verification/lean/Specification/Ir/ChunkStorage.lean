module
public import Specification.Ir.VectorGrowth

/-! Storage of a contiguous range in a chunked array. -/
@[expose] public section

namespace Lemma.Ir.Execution

/-- An empty tail can take one oversized range. This includes the newly
reserved buffer immediately before its first write. -/
def fitsTail (length count : Nat) : Prop :=
  length = 0 ∨ length + count ≤ 65536

/-- A new chunk needs a header and space for its elements. When the
range fits in the last chunk, observe that chunk's own capacity. -/
def chunkEvents (headerCapacity capacity header stride chunks count : Nat)
    (tail : Option Nat) : List Event :=
  match tail with
  | none => appendEvents headerCapacity header chunks ++ freshEvents count stride
  | some used => bufferEvents capacity stride (used + count)

end Lemma.Ir.Execution
