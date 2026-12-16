module
public import Specification.Link.Functions
public import Specification.Ir.Address

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Bytes

namespace Lemma.Link.QuerySearch

def CellRanges (c : eval.heap.Cell) : Prop :=
  (∀ n ∈ idLens c, n * idBytes ≤ AddressWidth.w32.roomLimit) ∧
  (∀ n ∈ rowLens c, n * rowBytes ≤ AddressWidth.w32.roomLimit) ∧
  (∀ n ∈ dimLens c, n * dimBytes ≤ AddressWidth.w32.roomLimit)

def HeapRanges (h : eval.heap.Heap) : Prop :=
  ∀ c ∈ h.cells.val, CellRanges c

end Lemma.Link.QuerySearch
