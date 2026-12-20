module
public import Proofs.Plan.CheckedLabels
public import Proofs.Plan.CheckedSeal
public import Proofs.Plan.Sealed
public import Proofs.Plan.RoomStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Ir.Execution Lemma.Proofs

namespace Lemma.Link.PlanRoom
open plan.premises plan.occurrences HeapSpec

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event} {header word entry : Usize}

theorem checked_facts {rp ra P A} {apps : AppVector} {result : Facts} {edges : Growth}
    (physical : EdgeWrites edges host m live word)
    (tables : FactHost host m live header) (counting : CountingHost host m live word entry)
    (small : header.val ≤ 24) (here : live state prior) (passed : Passed m prior)
    (input : PlanInputs rp ra P A) (rel : List.Forall₂ (ApplicationRep rp ra) apps.val (P.applications A))
    (ordinary : Facts.from_applications rp apps = ok result) :
    Supplied m live (prior ++ (factEvents P A header.val word.val ++ sealEvents P A edges header.val word.val))
      (Facts.build (TableBuffer.Blanket _ host) (TableBuffer.Blanket _ host)
        (TableBuffer.Blanket _ host) (TableBuffer.Blanket _ host) (plan.scope.EdgeBuffer.Blanket host) rp apps state) result := by
  obtain ⟨r,lr,labels,rfl,hl,_⟩ := spec_imp_exists (PremNewLoop0_spec rp apps (PremAppsOk_of_rep rel))
  obtain ⟨r,opCall,op,rfl,hbS⟩ := spec_imp_exists
    (PremNewLoop1_spec rp (PremWf_of_rep input.1) apps labels hl)
  have relSlice : List.Forall₂ (ApplicationRep rp ra) (alloc.vec.Vec.deref apps).val
      (P.applications A) := by simpa using rel
  obtain ⟨r,sealing,marks,rfl,_⟩ := spec_imp_exists (sealed_spec input.1 _ relSlice)
  unfold directEdges at sealing
  unfold directTables at lr opCall
  simp only [Facts.from_applications,Facts.build,lr,opCall,sealing,bind_ok,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch,Std.bind_assoc] at ordinary
  obtain ⟨final,finished,hf⟩ := (bind_eq_ok ..).mp ordinary
  simp only [ok.injEq] at hf
  subst result
  unfold factEvents
  rw [List.append_assoc,← List.append_assoc prior]
  apply (checked_labels tables.labels counting.words counting.width small counting.small
    here passed input rel lr).continueWith
  · intro next built alive good
    rw [← List.append_assoc]
    apply (checked_flags tables.openRows tables.flags counting.width small
      alive good input.1 input.2.2.2.2.1 opCall).continueWith
    · intro marked done alive' good'
      obtain ⟨last,verdict⟩ := checked_seal tables physical counting.words counting.width small counting.small
        alive' good' input relSlice sealing
      refine ⟨last,?_⟩
      rcases verdict with ⟨sealedCall,finalLive,finalPassed⟩ | ⟨abort,refused⟩
      · refine .inl ⟨?_,finalLive,finalPassed⟩
        simp only [Facts.build,built,done,sealedCall,bind_ok,uncurry,finished,
          core.result.Result.Insts.CoreOpsTry.branch]
      · refine .inr ⟨?_,refused⟩
        simp [Facts.build,built,done,abort,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    · intro next denied
      simp [Facts.build,built,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  · intro next stop
    simp [Facts.build,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end Lemma.Link.PlanRoom
