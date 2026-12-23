module
public import Proofs.Query.ProjectPlaces
public import Proofs.Query.SearchGatherWrites
public import Proofs.Query.SearchResumeWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QuerySearch eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place word entry : Usize}

open Classical in
/-- Each represented operand has at most three IDs per heap cell. The
read index gets at most two new entries per member, independent of how
many previous outcomes the join has retained. -/
theorem MergeHost.project_results (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {w : Late.World} {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} (h : ReadRepsRep nodes heap rr ps R)
    (hA : ∀ ρ ∈ ps, Late.ARec.Rep w ρ (R ρ)) {fr ex : Usize} {σ : Place}
    (hσ : PlaceRep nodes heap { frame := fr, expr := ex } σ)
    {mps : Slice eval.outcome.Place} {πs : List Place}
    (hm : List.Forall₂ (PlaceRep nodes heap) mps.val πs) (hin : ∀ ρ ∈ πs, ρ ∈ ps)
    (hroom : 6 * heap.cells.val.length + 2 ≤ Usize.max)
    (hroomr : 2 * πs.length + 2 ≤ Usize.max)
    (cells : (6 * heap.cells.val.length + 1) * 96 < 2 ^ (m.bits - 1))
    (index : (2 * πs.length + 1) * 96 < 2 ^ (m.bits - 1))
    (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : 2 * πs.length * place.val < 2 ^ (m.bits - 1)) :
    eval.query.astep.project_results (table.IndexBuffer.Blanket host)
      (plan.typing.Slot.Blanket outcome.Place host) rr ⟨fr,ex⟩ mps state ⦃ r =>
      ∃ xs, Addressable m.bits xs ∧
        ((live r.2 (prior ++ xs) ∧ Passed m (prior ++ xs) ∧ eval.query.astep.project_results directIds (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) rr ⟨fr,ex⟩ mps () = ok (r.1,()) ∧ ∃ g' : AResult, r.1 = .Ok g' ∧
          ∃ C rs, RepRep nodes heap g'.rep C ∧ Exact (Clo (MemT w πs)) C ∧
            List.Forall₂ (PlaceRep nodes heap) g'.reads.val rs ∧ rs.Nodup ∧
            (∀ ρ, ρ ∈ rs ↔ MemR w σ πs ρ) ∧ C.size ≤ (πs.map fun ρ => (R ρ).rep.size).sum ∧
            rs.length ≤ 2 * πs.length) ∨
        ∃ reason, r.1 = .Err reason ∧ GrowthStop m (prior ++ xs) reason ∧
          reason = .Refused ∧ ∃ before bytes after, xs = before ++ .allocate bytes :: after ∧
            m.grants (prior ++ before) bytes = false) ⦄ := by
  let active (s : M) := ∃ xs, Addressable m.bits xs ∧ live s (prior ++ xs) ∧ Passed m (prior ++ xs)
  let denied (_ : M) (reason : storage.Stop) :=
    ∃ xs, Addressable m.bits xs ∧ GrowthStop m (prior ++ xs) reason
  obtain ⟨init,bill,mid,attempt⟩ := b.gather_start width here paid
  have space := bill.layout (by omega) start
  unfold eval.query.astep.project_results
  rcases attempt with ⟨g,call,ready,passed,direct⟩ | ⟨reason,call,stop⟩
  case inr =>
    simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,spec_ok]
    obtain ⟨rfl,pre,n,rest,eq,bad⟩ := stop.denied paid space
    rw [eq] at space stop
    exact ⟨pre,n,rest,space,rfl,stop,bad⟩
  obtain ⟨g₀,initial,hg⟩ := spec_imp_exists (gathered_new_spec nodes heap)
  cases ok_injective (initial.symm.trans direct)
  simp only [call,direct_gather,initial,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_mono (member_join_spec hn hw h hA hσ hm hin hroom hroomr hg _ _ mid active denied
    ⟨_,space,ready,passed⟩ ?_ ?_) ?_
  · rintro s g A rs r B dst ⟨xs,cx,alive,pass⟩ base rep joined
    have le : A.size + B.size ≤ 6 * heap.cells.val.length := by
      have := WorldEnsure.repRep_size base.1
      have := WorldEnsure.repRep_size rep
      omega
    obtain ⟨ys,sy,next,run⟩ := b.gather_rep width alive pass base rep le hroom cells start
    refine ⟨next,?_⟩
    have cost := cx.append sy
    rcases run with ⟨out,save,a,p,ordinary⟩ | ⟨reason,discarded,save,stop⟩
    · have joinCall := direct_copy_result
        (call := eval.query.table.Rep.try_join directIds g.rep r ()) joined
      simp only [Lemma.Link.QueryLists.directJoinRep,Gathered.try_join_rep,joinCall,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied] at ordinary
      cases ok_injective ordinary
      exact .inl ⟨save,_,cost,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩
    · exact .inr ⟨reason,discarded,save,_,cost,by rwa [← List.append_assoc]⟩
  · rintro s g A rs p ρ dst ⟨xs,cx,alive,pass⟩ base rep few read
    obtain ⟨ys,sy,next,run⟩ := b.gather_read slots width alive pass hn hw base rep few
      hroomr index start bytes
    refine ⟨next,?_⟩
    have cost := cx.append sy
    rcases run with ⟨out,save,a,given,ordinary⟩ | ⟨reason,discarded,save,stop⟩
    · cases ok_injective (ordinary.symm.trans read)
      exact .inl ⟨save,_,cost,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩
    · exact .inr ⟨reason,discarded,save,_,cost,by rwa [← List.append_assoc]⟩
  · rintro r (⟨⟨xs,cx,alive,pass⟩,ok⟩ | ⟨reason,eq,xs,cx,stop⟩)
    · exact ⟨_,cx,.inl ⟨alive,pass,ok⟩⟩
    · exact ⟨_,cx,.inr ⟨reason,eq,stop,stop.denied paid cx⟩⟩

end Lemma.Ir.Execution
