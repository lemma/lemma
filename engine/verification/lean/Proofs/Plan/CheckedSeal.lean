module
public import Proofs.Plan.CheckedEdges
public import Proofs.Plan.CheckedFlags

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Ir.Execution Lemma.Proofs

namespace Lemma.Link.PlanRoom
open plan.scope plan.premises plan.occurrences HeapSpec

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event} {header word : Usize}
  {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
  {g : Growth}

theorem checked_seal (tables : FactHost host m live header)
    (physical : EdgeWrites g host m live word) (words : FreshHost Usize host m live word)
    (width : m.bits = Usize.numBits) (small : header.val ≤ 24) (ws : word.val ≤ 8)
    (here : live state prior) (passed : Passed m prior)
    (input : PlanInputs rp ra P A) {apps : Slice Application}
    (rel : List.Forall₂ (ApplicationRep rp ra) apps.val (P.applications A))
    {result : alloc.vec.Vec Bool × Bool}
    (direct : plan.scope.sealed directTables directTables directTables directEdges rp apps () = ok (.Ok result,())) :
    Supplied m live (prior ++ sealEvents P A g header.val word.val)
      (plan.scope.sealed (TableBuffer.Blanket _ host) (TableBuffer.Blanket _ host)
        (TableBuffer.Blanket _ host) (EdgeBuffer.Blanket host) rp apps state) result := by
  obtain ⟨r,run,rows,rfl,_⟩ := spec_imp_exists (ac_successors rp apps (application_sources input.1 rel))
  unfold directTables at direct
  simp only [plan.scope.sealed,run,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at direct
  simp only [Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,bind_ok,uncurry] at direct
  obtain ⟨out,finish,same⟩ := (bind_eq_ok ..).mp direct
  simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at same
  have room := definition_layout input.1 input.2.2.2.2.1 (stride := (1#usize).val) (by decide)
  simp only [sealEvents,List.append_assoc,← input.1.1.length_eq]
  rw [← List.append_assoc prior]
  apply (checked_successors tables.labels physical width small ws here passed input rel run).continueWith
  · intro next graph alive good
    rw [← List.append_assoc]
    simp only [plan.scope.sealed,graph,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      TableBuffer.Blanket]
    apply (supply_row tables.flags alive good width (alloc.vec.Vec.len rp.definitions) room).continueWith
    · intro marked first alive' good'
      rw [← List.append_assoc]
      apply (supply_row tables.flags alive' good' width (alloc.vec.Vec.len rp.definitions) room).continueWith
      · intro sealed second alive2 good2
        rw [← List.append_assoc]
        apply (supply_row tables.flags alive2 good2 width (alloc.vec.Vec.len rp.definitions) room).continueWith
        · intro visited third alive3 good3
          obtain ⟨last,h⟩ := supply_row words alive3 good3 width (alloc.vec.Vec.len rp.definitions)
            (definition_layout input.1 input.2.2.2.2.1 (by omega))
          refine ⟨last,?_⟩
          rcases h with ⟨done,alive4,passed4⟩ | ⟨stop,denied⟩
          · exact .inl ⟨by simp [first,second,third,done,finish,uncurry,same.1],alive4,passed4⟩
          · exact .inr ⟨by simp [first,second,third,stop,uncurry,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from],denied⟩
        · intro next denied
          simp [first,second,denied,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
      · intro next denied
        simp [first,denied,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    · intro next denied
      simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  · intro next stop
    simp [plan.scope.sealed,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end Lemma.Link.PlanRoom
