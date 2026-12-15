module
public import Proofs.Heap.Mono
public import Proofs.Heap.Nodes
public import Proofs.Heap.Same
public import Proofs.Heap.RepInj
public import Proofs.Heap.Parts
public import Proofs.Heap.Draft
public import Proofs.Heap.Complete
public import Proofs.Heap.Slots
public import Proofs.Heap.Index
public import Proofs.Heap.Copy
public import Proofs.Heap.Place
public import Proofs.Heap.Intern
public import Proofs.Heap.InternKeyed

/-! The heap: representations are monotone, the table of the program can be extended, a cell is
read as a draft (`view`), a cell that stands for what another does is the same draft, the index
finds the cell of a draft, `put` and `Heap::place` store a draft, and `Heap::intern` keeps the
heap well formed (`Proofs/Heap/*.lean`). -/
