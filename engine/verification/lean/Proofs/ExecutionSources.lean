module
public import Proofs.ExecutionMergeSources

/-! Merging the sources of a sequence of outcomes has the same result
as the direct step. The table is private, even on a partial merge. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize} {h : heap.Heap}
    {nodes : List ir.program.Node} {os : Slice outcome.Outcome} {xs : List Outcome}

theorem MergeHost.rows {state : M} {prior : List Event} {v : alloc.vec.Vec Usize}
    {t : table.KeyTable} (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (room : h.cells.val.length + 2 ≤ Usize.max)
    (rep : List.Forall₂ (OutcomeRep nodes h) os.val xs)
    (kept : Recorded h.cells.val v t) (i : Usize) :
    ∃ writes, MergeWrites h.cells.val.length writes ∧ ∃ next,
      (∃ dst index, outcomes.try_sources_loop (outcomes.SourceBuffer.Blanket host)
        h os state v t i = ok (.Ok dst,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes) ∧ Recorded h.cells.val dst index ∧
        dst.val = ((os.val.drop i.val).flatMap (S1OutSrcs h)).foldl S1Keep v.val) ∨
      ∃ reason, outcomes.try_sources_loop (outcomes.SourceBuffer.Blanket host)
        h os state v t i = ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold outcomes.try_sources_loop
  rw [loop.eq_1]
  dsimp only
  simp only [outcomes.try_sources_loop.body]
  by_cases done : i ≥ os.len
  · have ge : os.val.length ≤ i.val := by scalar_tac
    exact ⟨[],.empty,state,.inl ⟨v,t,by simp [done],by simpa using here,by simpa using paid,
      kept,by simp [List.drop_eq_nil_of_le ge]⟩⟩
  have lt : i.val < os.val.length := by scalar_tac
  let o := os.val[i.val]
  have mem : o ∈ os.val := List.getElem_mem lt
  have pick : Slice.index_usize os i = ok o := typ_slice_index os i _ (List.getElem?_eq_getElem lt)
  obtain ⟨ss,src,eq⟩ := spec_imp_exists (s1_sources_of h o (s1_outcomes_ok rep _ mem))
  have sources : ∀ x ∈ ss.val, S1Pool h.cells.val x := by rw [eq]; exact s1_outcomes_pool rep _ mem
  obtain ⟨writes,charge,mid,⟨dst,index,call,active,pass,more,fold⟩ | ⟨reason,dst,index,call,stop⟩⟩ :=
    b.row width here paid valid.1 room ss sources kept 0#usize
  case inr =>
    refine ⟨_,charge,mid,.inr ⟨reason,?_,stop⟩⟩
    simp [done,pick,src,outcomes.merge_sources,call,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  obtain ⟨j,inc,hj⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  have step : j.val = i.val + 1 := by scalar_tac
  have drop : os.val.drop i.val = o :: os.val.drop j.val := by rw [step,List.drop_eq_getElem_cons lt]
  have fold' : dst.val = (S1OutSrcs h o).foldl S1Keep v.val := by simpa [eq] using fold
  obtain ⟨later,bill,next,run⟩ := b.rows width active pass valid room rep more j
  refine ⟨_,.append charge bill,next,?_⟩
  rw [← List.append_assoc]
  simpa only [outcomes.try_sources_loop,outcomes.try_sources_loop.body,done,ite_false,pick,
    src,outcomes.merge_sources,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,inc,
    bind_ok,drop,List.flatMap_cons,List.foldl_append,← fold'] using run
termination_by os.val.length - i.val
decreasing_by omega

theorem MergeHost.sources (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (room : h.cells.val.length + 2 ≤ Usize.max)
    (rep : List.Forall₂ (OutcomeRep nodes h) os.val xs) :
    ∃ writes, MergeWrites h.cells.val.length writes ∧ ∃ next,
      (∃ dst, outcomes.try_sources (outcomes.SourceBuffer.Blanket host) h os state =
        ok (.Ok dst,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        outcomes.all_sources h os = ok dst ∧ dst.val.length < h.cells.val.length) ∨
      ∃ reason, outcomes.try_sources (outcomes.SourceBuffer.Blanket host) h os state =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨t,start,empty⟩ := spec_imp_exists s1_seen_new
  obtain ⟨mid,⟨call,active,pass⟩ | ⟨reason,call,bytes,denied⟩⟩ :=
    checked_new_index b.slots here paid width start
  case inr =>
    refine ⟨_,.start b.wordSize,mid,.inr ⟨reason,?_,?_⟩⟩
    · simp [outcomes.try_sources,outcomes.SourceBuffer.Blanket.index,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
  have kept : Recorded h.cells.val (alloc.vec.Vec.new Usize) t :=
    ⟨empty,.nil,by simp [alloc.vec.Vec.new]⟩
  obtain ⟨writes,bill,next,run⟩ := b.rows width active pass valid room rep kept 0#usize
  refine ⟨_,.append (.start b.wordSize) bill,next,?_⟩
  rw [← List.append_assoc]
  simp only [outcomes.try_sources,outcomes.SourceBuffer.Blanket.index,call,bind_ok,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch]
  rcases run with ⟨dst,index,check,alive,passed,post,eq⟩ | failed
  · refine .inl ⟨dst,check,alive,passed,?_,post.few valid.1⟩
    obtain ⟨_,trace,ids,rfl,order⟩ := spec_imp_exists
      (s1_all_sources_loop valid.1 room os (s1_outcomes_ok rep) (s1_outcomes_pool rep)
        (alloc.vec.Vec.new Usize) t empty kept.unique kept.sources 0#usize (by simp))
    have same : ids = dst := by apply alloc.vec.Vec.ext; exact order.trans eq.symm
    subst ids
    simp only [outcomes.all_sources,outcomes.try_sources,
      plan.occurrences.Direct.Insts.Lemma_irEvalOutcomesSourceBuffer.index,
      start,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,trace]
  · exact .inr failed

end Lemma.Ir.Execution
