module
public import Proofs.Plan.NameIndex
public import Proofs.Plan.RoomStorage
public import Specification.Ir.WalkGrowth

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom
open plan.occurrences HeapSpec

theorem checked_names {M : Type} {host : eval.storage.Storage M} {m : Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event} {word entry : Usize}
    {rp ra P A} {dl : Nat} {D : Definition} (inputs : WalkInputs rp ra P A) (hD : P.definitions[dl]? = some D)
    (physical : CountingHost host m live word entry)
    (here : live state prior) (passed : Passed m prior)
    (occ : Slice Occurrence) (rel : List.Forall₂ (OccurrenceRep rp ra) occ.val (D.occs A dl)) :
    ∃ n b, check_names directRoots rp occ () = ok (.Ok (n,b),()) ∧
      Supplied m live (prior ++ nameEvents (D.names A dl).length word.val entry.val)
        (check_names (RootBuffer.Blanket host) rp occ state) (n,b) := by
  obtain ⟨n,b,direct,length,_⟩ := name_check_direct inputs hD occ rel
  refine ⟨n,b,direct,?_⟩
  obtain ⟨k,count,hk⟩ := spec_imp_exists (names_count occ _ rel)
  have names : k.val = (D.names A dl).length := by rw [scopeA_names_eq]; exact hk
  simp only [check_names,count,bind_ok] at direct ⊢
  rw [← names,nameEvents]
  by_cases lt : k < 2#usize
  · have small : k.val < 2 := by scalar_tac
    simp only [lt,small,↓reduceIte,List.append_nil] at direct ⊢
    exact ⟨state,.inl ⟨by simpa using direct,here,passed⟩⟩
  · have large : ¬ k.val < 2 := by scalar_tac
    have room := nameCount_room inputs hD
    rw [← names] at room
    obtain ⟨size,slots,sz,_,_,zeros,next,decision⟩ := empty_index physical here passed k room
    rw [sz] at zeros
    have sized := sized_of_slots k room slots zeros
    simp only [lt,large,↓reduceIte,RootBuffer.Blanket.names,
      Direct.Insts.Lemma_irPlanOccurrencesRootBuffer.names,sized,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch] at direct ⊢
    refine ⟨next,?_⟩
    rcases decision with ⟨okCall,alive,success⟩ | ⟨err,fail⟩
    · refine .inl ⟨?_,alive.1,success⟩
      simp only [okCall,bind_ok,uncurry]
      obtain ⟨r,run,endEq⟩ := (bind_eq_ok ..).mp direct
      simp only [run,bind_ok] at endEq ⊢
      simpa using endEq
    · refine .inr ⟨?_,fail⟩
      simp [err,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

end Lemma.Link.PlanRoom
