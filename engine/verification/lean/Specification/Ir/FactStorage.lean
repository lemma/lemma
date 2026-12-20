module
public import Specification.Ir.ApplicationStorage

@[expose] public section

namespace Lemma.Ir.Execution

/-- A table consists of one row header per item and a separate allocation
for each nonempty row, in input order. -/
def tableEvents {α : Type} (items : List α) (length : α → Nat) (header stride : Nat) :
    List Event :=
  freshEvents items.length header ++ items.flatMap fun x => freshEvents (length x) stride

/-- Applications store one label per argument. The initial openness table
stores one flag per member, including members without a given. -/
noncomputable def factEvents (P : Program) (A : Annotations) (header word : Nat) : List Event :=
  tableEvents (P.applications A) (fun a => a.2.2.1.length) header word ++
    tableEvents P.definitions (fun d => d.members.length) header 1

end Lemma.Ir.Execution
