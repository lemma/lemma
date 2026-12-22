module
public import Proofs.Steps.Veto
public import Proofs.Steps.StepName
public import Proofs.Steps.StepLeaf
public import Proofs.Steps.ListsIntern

/-! Inspect one memo entry. Only the Boolean result can add a cell. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Link.HeapSpec Lemma.Ir

theorem StepRefines.isVeto_proof : StepRefines.isVeto := by
  rintro ctx heap c memo es place ⟨Φ,e⟩ henv ⟨hfr,hex⟩ hf - - -
  obtain ⟨hwf,hwe,hm⟩ := s1_step_env_parts henv.core
  have hroom := s1_room_succ henv.2.2.2.2.2.2.2.1
  cases e <;> simp only [Fam.isVeto] at hf
  cases hex with
  | @isVeto _ a _ hn hx =>
    rename_i x
    have hp : PlaceRep ctx.program.exprs.nodes.val heap {place with expr := a} ⟨Φ,x⟩ :=
      ⟨hfr,hx⟩
    obtain ⟨s,hs,hpost⟩ := s1_spec_exists (s1_pass_spec hwf hwe hm hp)
    unfold eval.reads.pass at hs
    unfold eval.steps.step eval.steps.step_with_reads
    rw [s1_node_index ctx place _ hn,bind_ok]
    simp only [hs,bind_ok]
    cases s with
    | Need q k =>
      obtain ⟨rfl,_,hmiss⟩ := hpost
      refine ⟨?_,?_⟩
      · intro s' heap' h
        cases Result.ok_injective h
        exact ⟨heapExtends_refl _,hwf,StepEnv.cellsSmall henv,⟨_,hp⟩,by omega⟩
      · intro M' rs' o' ext hs' _
        cases hs' with
        | isVeto read =>
          exact ⟨fun all => absurd hmiss (all _ (by simp)),
            fun _ => ⟨_,k,heap,_,rfl,hp,[],[],rfl,hmiss,by simp⟩⟩
    | Done rs o =>
      obtain ⟨O,hrs,hM,hor⟩ := hpost
      simp only [veto_status_spec hor,bind_ok]
      suffices result : ∀ heap' out, Lists.Grew ctx.program.exprs.nodes.val heap heap' 1 →
          OutcomeRep ctx.program.exprs.nodes.val heap' out O.inspectVeto →
          StepConcl ctx heap c es ⟨Φ,.isVeto x⟩ (ok (.Done rs out,heap')) by
        cases status : O.vetoStatus with
        | none =>
          apply result _ _ ⟨heapExtends_refl _,hwf,by omega,id⟩
          simpa only [Outcome.inspectVeto,status] using hor
        | some b =>
          obtain ⟨⟨i,h⟩,hi,hg,hv⟩ := s1_spec_exists (Lists.value_bool_spec heap b hwf hroom)
          simp only [hi,bind_ok]
          apply result _ _ hg
          simp only [Outcome.inspectVeto,status]
          exact .val hv
      intro heap' out hg hout
      have hd : DoneRep ctx.program.exprs.nodes.val heap' rs out [⟨Φ,x⟩] O.inspectVeto :=
        ⟨by rw [hrs]; exact .cons (heapExtends_place hg.1 hp) .nil,hout⟩
      refine ⟨?_,?_⟩
      · intro s' heap'' h
        cases Result.ok_injective h
        refine ⟨hg.1,hg.2.1,hg.2.2.2 (StepEnv.cellsSmall henv),⟨_,_,hd⟩,?_⟩
        intro rs' o' hd'
        cases Lists.placesFun hd'.1 hd.1
        cases Lists.outcomeFun hd'.2 hd.2
        exact ⟨.isVeto hM, by have := hg.2.2.1; omega⟩
      · intro M' rs' o' ext hs' _
        cases hs' with
        | isVeto read =>
          have he := ext _ _ hM
          rw [read] at he
          cases Option.some.inj he
          refine ⟨fun _ => ⟨rs,out,heap',rfl,hd⟩, fun h => absurd ?_ h⟩
          intro r hr
          simp only [List.mem_singleton] at hr
          subst r
          simp [hM]

end Lemma.Link
