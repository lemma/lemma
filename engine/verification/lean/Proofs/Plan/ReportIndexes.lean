module
public import Proofs.Plan.Pl2Base
public import Specification.Link.Plan
public import Proofs.Encode.New
public import Proofs.Table.Counted

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom
open TableSpec HeapSpec

variable {rp : ir.program.Program} {P : Program}

theorem declaration_count (prog : ProgramRep rp P) (fit : P.Fits) :
    eval.context.declaration_count rp ⦃ r => r.val = P.memberCount ⦄ := by
  let size := fun D : ir.program.Definition => D.members.val.length
  have count : (rp.definitions.val.map size).sum = P.memberCount :=
    Encode.sum_forall₂_length (f := size) (g := fun D : Definition => D.members.length)
      (fun _ _ h => h.1.length_eq) prog.1
  have room := Encode.members_room prog fit
  rw [← count]
  exact declaration_count_raw rp room

end Lemma.Link.PlanRoom
