module
public import Proofs.Paths.IntakeHistory

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir.Execution

namespace Lemma.Link.PathsSpec

open eval.paths eval.storage eval.table PlanRoom

variable {M : Type} {host : Storage M} {m : Machine} {live : M → List Event → Prop}
  {limit : Nat} {initial state : M} {prior start : List Event} {b : IntakeHost host m live}

theorem checked_ascend (hist : PathHistory limit b initial start state prior)
    (above : PathSteps) (step : Usize × Usize × eval.heap.Seg)
    (small : above.val.length < Usize.max) (few : above.val.length < limit) {out : PathSteps} (pushed : above.push step = ok out) :
    PathBuffer.Blanket.ascend host state above step ⦃ r => match r.1 with
      | .Err reason => PathStop limit b initial start r.2.1 reason
      | .Ok _ => (∃ history, PathHistory limit b initial start r.2.1 history) ∧ r.2.2 = out ⦄ := by
  obtain ⟨here,passed⟩ := hist.current
  obtain ⟨available,space⟩ := b.steps above here
  obtain ⟨⟨decision,next,v⟩,call,status⟩ := spec_imp_exists
    (AtCapacity.append_checked space step here passed b.width small)
  cases decision with
  | Err reason =>
    obtain ⟨kind,_,failure⟩ := status
    have result : PathBuffer.Blanket.ascend host state above step = ok (.Err reason,next,v) := by
      simp [PathBuffer.Blanket.ascend,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    rw [result,spec_ok]
    exact ⟨_,_,_,hist,.climb few space result,growthStop_of kind (by simpa using failure [])⟩
  | Ok k =>
    obtain ⟨_,write,alive,pass,_⟩ := status
    rw [pushed,ok.injEq] at write
    have result : PathBuffer.Blanket.ascend host state above step = ok (.Ok (),next,v) := by
      simp [PathBuffer.Blanket.ascend,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    rw [result,spec_ok]
    exact ⟨⟨_,hist.write (.climb few space result) alive pass⟩,write.symm⟩

theorem index_input {base : PathIndex} {value : Usize} {added : Bool} {p : Usize} {ix : PathIndex}
    (direct : base.insert p 0#usize value = ok (added,ix)) :
    ∃ t out, cachedTable base t ∧
      t.insert (p,0#usize,0#usize) value = ok (added,out) ∧ ix.table = some out := by
  unfold PathIndex.insert at direct
  cases eq : base.table with
  | none =>
    obtain ⟨t,created,_⟩ := spec_imp_exists TableSpec.new_spec
    simp only [eq,core.option.Option.is_none,Option.isNone_none,ite_true,created,bind_ok] at direct
    obtain ⟨⟨_,out⟩,write,result⟩ := (HeapSpec.bind_eq_ok ..).mp direct
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective result)
    exact ⟨t,out,by simpa [cachedTable,eq] using created,write,rfl⟩
  | some t =>
    simp only [eq,core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,ite_false,bind_ok] at direct
    obtain ⟨⟨_,out⟩,write,result⟩ := (HeapSpec.bind_eq_ok ..).mp direct
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective result)
    exact ⟨t,out,by simp [cachedTable,eq],write,rfl⟩

def getTable (host : Storage M) (ix : PathIndex) (state : M) :
    Result (core.result.Result KeyTable Stop × M) :=
  match ix.table with
  | none => KeyTable.try_new host state
  | some t => ok (.Ok t,state)

theorem get_table (b : IntakeHost host m live) {ix : PathIndex} {t : KeyTable}
    (same : cachedTable ix t) (here : live state prior) (pass : Passed m prior) :
    let events := prior ++ if ix.table.isNone then freshEvents 16 b.word.val else []
    ∃ next, (getTable host ix state = ok (.Ok t,next) ∧ live next events ∧ Passed m events) ∨
      ∃ reason, getTable host ix state = ok (.Err reason,next) ∧ GrowthStop m events reason := by
  unfold cachedTable at same
  cases eq : ix.table with
  | some table =>
    simp only [eq] at same
    subst table
    exact ⟨state,.inl ⟨by simp [getTable,eq],by simpa using here,by simpa using pass⟩⟩
  | none =>
    simp only [eq] at same
    obtain ⟨next,⟨call,success⟩ | ⟨reason,call,bytes,failure⟩⟩ :=
      checked_new_index b.slots here pass b.width same
    · exact ⟨next,.inl ⟨by simpa [getTable,eq] using call,success⟩⟩
    · refine ⟨next,.inr ⟨reason,by simpa [getTable,eq] using call,?_⟩⟩
      rcases failure with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩

theorem checked_remember (hist : PathHistory limit b initial start state prior)
    (ps : Paths) (p : Usize) (f : PathFacts)
    (small : ps.facts.val.length < Usize.max) (few : ps.facts.val.length < limit)
    (sizes : ∃ keys, IxRep ps.index keys ∧ ps.facts.val.length = keys.length)
    {index : PathIndex} {facts : alloc.vec.Vec PathFacts}
    (inserted : ps.index.insert p 0#usize ps.facts.len = ok (true,index))
    (pushed : ps.facts.push f = ok facts) :
    PathBuffer.Blanket.remember host state ps p f ⦃ r => match r.1 with
      | .Err reason => PathStop limit b initial start r.2.1 reason
      | .Ok _ => (∃ history, PathHistory limit b initial start r.2.1 history) ∧
        r.2.2 = { ps with index, facts } ⦄ := by
  obtain ⟨here,passed⟩ := hist.current
  obtain ⟨available,space⟩ := b.facts ps.facts here
  obtain ⟨t,out,table,write,ix⟩ := index_input inserted
  obtain ⟨⟨decision,s,v⟩,reserve,same,status⟩ := spec_imp_exists
    (AtCapacity.reserve_next space here passed b.width small)
  change v = ps.facts at same
  subst v
  cases decision with
  | Err reason =>
    have call : PathBuffer.Blanket.remember host state ps p f = ok (.Err reason,s,ps) := by
      simp [PathBuffer.Blanket.remember,reserve,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    rw [call,spec_ok]
    refine ⟨_,_,_,hist,.store few sizes space table (.inl ⟨rfl,reason,rfl⟩) call,?_⟩
    unfold pathFactEvents
    rw [← List.append_assoc]
    exact growthStop_of status.1 (status.2 _)
  | Ok =>
    obtain ⟨alive,pass,backed⟩ := status
    obtain ⟨u,⟨openCall,active,granted⟩ | ⟨reason,openCall,stop⟩⟩ := get_table b table alive pass
    · obtain ⟨g,entries⟩ := b.entries t active
      have observed : g.At host m live b.entry u
          (prior ++ pathFactEvents available b.fact.val ps.facts.val.length
            b.word.val ps.index.table.isNone []) t.entries := by
        simpa only [pathFactEvents,List.append_nil,List.append_assoc] using entries
      obtain ⟨next,⟨stored,good,accepted⟩ | ⟨reason,stored,failure⟩⟩ :=
        insert_at b.width b.slots active granted (fun _ => entries) write
      · have result : PathBuffer.Blanket.remember host state ps p f =
            ok (.Ok (),next,{ps with index,facts}) := by
          have eq : index = ⟨some out⟩ := by cases index; exact congrArg PathIndex.mk ix
          subst index
          cases ht : ps.index.table <;>
            simp [getTable,ht] at openCall <;>
            simp_all only <;>
            simp [PathBuffer.Blanket.remember,PathBuffer.Blanket.register,reserve,ht,core.option.Option.is_none,
              openCall,stored,pushed,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        rw [result,spec_ok]
        refine ⟨⟨_,hist.write (.store few sizes space table (.inr ⟨g,u,observed,rfl⟩) result) ?_ ?_⟩,rfl⟩
        · simpa only [pathFactEvents,List.append_assoc] using good
        · simpa only [pathFactEvents,List.append_assoc] using accepted
      · have result : PathBuffer.Blanket.remember host state ps p f =
            ok (.Err reason,next,{ps with index := ⟨some t⟩}) := by
          cases ht : ps.index.table <;>
            simp [getTable,ht] at openCall <;>
            simp_all only <;>
            simp [PathBuffer.Blanket.remember,PathBuffer.Blanket.register,reserve,ht,core.option.Option.is_none,
              openCall,stored,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
        rw [result,spec_ok]
        refine ⟨_,_,_,hist,.store few sizes space table (.inr ⟨g,u,observed,rfl⟩) result,?_⟩
        simpa only [pathFactEvents,List.append_assoc] using failure
    · have result : PathBuffer.Blanket.remember host state ps p f =
          ok (.Err reason,u,ps) := by
        cases ht : ps.index.table <;> simp [getTable,ht] at openCall
        simp [PathBuffer.Blanket.remember,PathBuffer.Blanket.register,reserve,ht,core.option.Option.is_none,
          openCall,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      rw [result,spec_ok]
      refine ⟨_,_,_,hist,.store few sizes space table (.inl ⟨rfl,reason,rfl⟩) result,?_⟩
      simpa only [pathFactEvents,List.append_assoc,List.append_nil] using stop

def checkedPaths (b : IntakeHost host m live) (initial : M) (start : List Event)
    (limit : Nat := Usize.max) : PathModel (PathBuffer.Blanket host) limit where
  live s := ∃ prior, PathHistory limit b initial start s prior
  stopped := PathStop limit b initial start
  ascend := by
    rintro s above step next ⟨prior,hist⟩ small few pushed
    exact checked_ascend hist above step small few pushed
  remember := by
    rintro s ps p f index facts ⟨prior,hist⟩ small few sizes inserted pushed
    exact checked_remember hist ps p f small few sizes inserted pushed

end Lemma.Link.PathsSpec
