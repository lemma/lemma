module
public import Proofs.Heap.Mono
public import Proofs.Heap.Nodes
public import Proofs.Heap.Same
public import Proofs.Heap.RepInj
public import Proofs.Heap.Complete
public import Proofs.Heap.Intern
public import Proofs.Heap.Parts

/-! The heap: representations are monotone, the table of the program can be extended, the cells are
compared by equality, a cell that stands for what another does is equal to it, and `Heap::intern`
keeps the heap well formed (`Proofs/Heap/*.lean`). -/
