module
public import Proofs.Steps.ListsDown
public import Proofs.CommonRust
public import Proofs.Heap.Parts

/-! a cell that no old cell equals can be added to a well formed heap. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir Lemma.Link.HeapSpec

section Extend

variable {h h' : eval.heap.Heap} (he : HeapExtends h h')

include he

end Extend

end Lemma.Link.Lists
