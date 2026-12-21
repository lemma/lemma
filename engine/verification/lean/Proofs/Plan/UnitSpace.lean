module
public import Proofs.Plan.SizeStorage
public import Proofs.Plan.Room

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec Encode ir.program

structure UnitRoom (rp : Program) (ra : ir.annotations.Annotations) : Prop where
  tables : 64 * (rp.definitions.val.map fun d => d.tables.val.length).sum ≤ Usize.max
  rows : 64 * (rp.definitions.val.map TableSpec.rowsOf).sum ≤ Usize.max
  ranks : 64 * ra.unit_ranks.val.length ≤ Usize.max
  nodes : 64 * rp.exprs.nodes.val.length ≤ Usize.max

private theorem unit_items (ds : List Definition) :
    (ds.map fun d => d.tables.val.length).sum + (ds.map TableSpec.rowsOf).sum ≤
      (ds.map definitionItems).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons,List.sum_cons,definitionItems]
    have eq : (d.tables.val.map rows).sum = TableSpec.rowsOf d := rfl
    omega

/-- The original count includes every row as well as every expression.
A size node added for each row still leaves room for the four indexes. -/
theorem unit_room {rp out : Program} {P : Lemma.Ir.Program} {ra : ir.annotations.Annotations}
    (rep : ProgramRep rp P) (room : plan.room.room rp ra = ok (.Ok ()))
    (defs : out.definitions = rp.definitions)
    (len : out.exprs.nodes.val.length ≤ rp.exprs.nodes.val.length + (defsPairs rp.definitions.val).length) :
    UnitRoom out ra := by
  obtain ⟨k,_,spec⟩ := items_spec rep ra
  obtain ⟨r,call,post⟩ := spec_imp_exists spec
  unfold plan.room.room at room
  rw [call, bind_ok] at room
  cases r with
  | Err s =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at room
  | Ok n =>
    obtain ⟨eq,bound⟩ := post
    have charge := unit_items rp.definitions.val
    unfold items at eq
    rw [defsPairs_length] at len
    change out.exprs.nodes.val.length ≤ rp.exprs.nodes.val.length +
      (rp.definitions.val.map TableSpec.rowsOf).sum at len
    constructor
    · rw [defs]; omega
    · rw [defs]; omega
    · omega
    · omega

end Lemma.Link.PlanRoom
