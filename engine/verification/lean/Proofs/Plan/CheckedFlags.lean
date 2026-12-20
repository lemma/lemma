module
public import Proofs.Plan.CheckedLabels
public import Proofs.Plan.OccurrenceStorage
public import Proofs.Plan.PremisesGlue
public import Proofs.Plan.PremisesFacts

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Ir.Execution Lemma.Proofs

namespace Lemma.Link.PlanRoom
open plan.premises plan.occurrences HeapSpec ControlFlow

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event} {header word : Usize}
  {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}

private theorem flags_unfold (inst : TableBuffer M Bool) (rp : ir.program.Program)
    (apps : Slice Application) (labels : Slice (alloc.vec.Vec Usize)) (out : RowTable Bool) (s : M) (i : Usize) :
    open_rows_loop0 inst rp apps labels out s i = (do
      let action ← open_rows_loop0.body inst rp apps labels out s i
      match action with
      | .cont q => open_rows_loop0 inst rp apps labels q.1 q.2.1 q.2.2
      | .done x => ok x) := by
  unfold open_rows_loop0
  rw [loop.eq_def]
  congr 1
  funext action
  cases action <;> rfl

theorem flags_suffix {state : M} {prior : List Event} (physical : FreshHost Bool host m live 1#usize)
    (width : m.bits = Usize.numBits)
    (here : live state prior) (passed : Passed m prior)
    (fit : P.Fits) (apps : Slice Application) (labels : Slice (alloc.vec.Vec Usize))
    (remaining : List Definition)
    (out : RowTable Bool) (i : Usize)
    (rel : List.Forall₂ (DefRep rp.exprs.nodes.val) (rp.definitions.val.drop i.val) remaining)
    (sub : ∀ x ∈ remaining, x ∈ P.definitions)
    {result : RowTable Bool}
    (direct : open_rows_loop0 directTables rp apps labels out () i = ok (.Ok result,())) :
    Supplied m live (prior ++ remaining.flatMap (fun x => freshEvents x.members.length 1))
      (open_rows_loop0 (TableBuffer.Blanket _ host) rp apps labels out state i) result := by
  rw [flags_unfold] at direct ⊢
  have length := rel.length_eq
  rw [List.length_drop] at length
  cases remaining with
  | nil =>
    have last : ¬ i < alloc.vec.Vec.len rp.definitions := by scalar_tac
    simp only [open_rows_loop0.body,last,↓reduceIte,bind_ok,ok.injEq,Prod.mk.injEq,
      core.result.Result.Ok.injEq] at direct
    simp only [open_rows_loop0.body,last,↓reduceIte,bind_ok,List.flatMap_nil,List.append_nil,direct.1]
    exact Supplied.done here passed
  | cons item rest =>
    rw [List.length_cons] at length
    have valid : i.val < rp.definitions.val.length := by omega
    have get : rp.definitions.val[i.val]? = some rp.definitions.val[i.val] := List.getElem?_eq_getElem valid
    rw [List.drop_eq_getElem_cons valid] at rel
    obtain ⟨rep,remaining⟩ := List.forall₂_cons.mp rel
    have count : (alloc.vec.Vec.len (rp.definitions.val[i.val]).members).val =
        item.members.length := rep.1.length_eq
    have active : i < alloc.vec.Vec.len rp.definitions := by scalar_tac
    simp only [open_rows_loop0.body,active,↓reduceIte,vec_at i get,bind_ok,
      directTables,Direct.Insts.Lemma_irPlanPremisesTableBuffer,
      Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,TableBuffer.Blanket,Std.bind_assoc] at direct ⊢
    clear active
    rw [List.flatMap_cons,← List.append_assoc,← count]
    apply (supply_row physical here passed width (alloc.vec.Vec.len (rp.definitions.val[i.val]).members)
      (by rw [count]; exact flags_layout fit (sub item (by simp)))).continueWith
    · intro next built alive good
      obtain ⟨row,written,r⟩ := (bind_eq_ok ..).mp direct
      obtain ⟨more,pushed,r⟩ := (bind_eq_ok ..).mp r
      obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize)
        (by have := rp.definitions.property; scalar_tac)
      simp only [inc,bind_ok] at r
      have succ : j.val = i.val + 1 := by scalar_tac
      simp only [built,bind_ok,written,pushed,inc]
      exact flags_suffix physical width alive good fit apps labels rest more j
        (by rw [succ]; exact remaining) (fun x hx => sub x (by simp [hx])) (by simpa using r)
    · intro next failed
      simp [failed,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
termination_by remaining.length
decreasing_by simp_all only [List.length_cons]; omega

theorem checked_flags (headers : FreshHost (alloc.vec.Vec Bool) host m live header)
    (flags : FreshHost Bool host m live 1#usize)
    (width : m.bits = Usize.numBits) (small : header.val ≤ 24)
    (here : live state prior) (passed : Passed m prior)
    (rep : ProgramRep rp P) (fit : P.Fits)
    {apps : Slice Application} {labels : Slice (alloc.vec.Vec Usize)} {op : RowTable Bool}
    (direct : open_table directTables directTables rp apps labels () = ok (.Ok op,())) :
    Supplied m live (prior ++ tableEvents P.definitions (fun x => x.members.length)
        header.val 1)
      (open_table (TableBuffer.Blanket _ host) (TableBuffer.Blanket _ host)
        rp apps labels state) op := by
  rw [tableEvents,← List.append_assoc,← rep.1.length_eq]
  apply (supply_row headers here passed width (alloc.vec.Vec.len rp.definitions)
    (definition_layout rep fit small)).continueWith
  · intro next built alive good
    simp only [open_table,open_rows,directTables,Direct.Insts.Lemma_irPlanPremisesTableBuffer,
      Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch] at direct
    simp only [open_table,open_rows,TableBuffer.Blanket,built,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch]
    exact flags_suffix flags width alive good fit apps labels P.definitions
      (alloc.vec.Vec.new _) 0#usize (by simpa using rep.1) (fun _ h => h) direct
  · intro next failed
    simp [open_table,TableBuffer.Blanket,failed,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end Lemma.Link.PlanRoom
