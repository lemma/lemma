module
public import Proofs.Heap.NumericIndex
public import Specification.Link.Heap
public import Specification.Ir.NumericGraph

/-! The correspondence between stored operations and exact mathematical values. -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Lemma.Link.NumericStorage
open Ir.NumericGraph

abbrev Valid (g : eval.numeric.Graph) := Indexed eval.numeric.Node.key g.nodes.val g.index

inductive Represents (program : List ir.program.Node) (heap : eval.heap.Heap) :
    eval.numeric.Node → Node → Prop
  | leaf {id : Usize} {v k n} (stored : ValueRep program heap id.val v)
      (numeric : leaf v = some (k,n)) : Represents program heap (.Leaf id) n
  | unary (op : ir.syntax.Op) (i : Usize) :
      Represents program heap (.Unary op i) (.unary (opIr op) i.val)
  | binary (op : ir.syntax.Op) (i j : Usize) :
      Represents program heap (.Binary op i j) (.binary (opIr op) i.val j.val)
  | power (i id : Usize) {q : ℚ} (stored : ValueRep program heap id.val (.num q)) :
      Represents program heap (.Power i id) (.power i.val q)

structure Stores (program : List ir.program.Node) (heap : eval.heap.Heap)
    (s : eval.numeric.Graph) (g : Graph) (vs : List ℝ) : Prop where
  index : Valid s
  size : s.nodes.val.length = g.length
  atNode : ∀ (i : Nat) a, s.nodes.val[i]? = some a →
    ∃ n, g[i]? = some n ∧ Represents program heap a n
  meaning : Denotes g vs

end Lemma.Link.NumericStorage
