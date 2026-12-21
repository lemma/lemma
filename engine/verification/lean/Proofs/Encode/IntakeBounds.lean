module
public import Proofs.Encode.IntakeParts
public import Proofs.Encode.IntakeReach
public import Proofs.Table.AppsOrder

/-! The parts of a node outside the bodies of list operators: they are parts of the node. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

theorem partsOutside_sub (n : ir.program.Node) : ∀ j ∈ partsOutside n, j ∈ nodeParts n := by
  obtain ⟨tail,parts,_⟩ := outside_prefix n
  intro j hj
  rw [parts]
  exact List.mem_append_left _ hj

theorem partsBelow_of_wf {nodes : List ir.program.Node} (h : WfExprs nodes) :
    TableSpec.PartsBelow nodes :=
  fun i n hn j hj => h.1 i n hn j (partsOutside_sub n j hj)

end Lemma.Link.Encode
