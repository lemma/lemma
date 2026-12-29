module
public import Proofs.Query.StoredRecord
public import Proofs.Query.WalkWayWrites
public import Proofs.Query.WayPlaceWrites
public import Proofs.Query.WorldRecordReads
public import Proofs.Query.WorldCompare

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryTable WorldEnsure eval.query.ways eval.query.table
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride : Usize} {bound : Nat}

/-- The empty way is always at index zero. Each of its two sets has
    independent storage and is created before the way is published. -/
theorem RecordHost.first_way (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (slots : SlotsAt Way host m live stride) (bytes : stride.val < 2 ^ (m.bits - 1))
    (here : live state prior) (paid : Passed m prior) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ dst, Ways.try_new (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket _ host) state =
        ok (.Ok dst,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        Ways.try_new directIds (Lemma_irPlanTypingSlot _) () = ok (.Ok dst,())) ∨
      ∃ reason, Ways.try_new (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket _ host) state =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold Ways.try_new
  obtain ⟨xs,a,s,⟨own,first,active,pass,direct⟩ | ⟨reason,first,stop⟩⟩ :=
    b.merge.start_run (bound := bound) b.width here paid
  case inr =>
    exact ⟨_,a.layout layout.cells layout.start,s,.inr ⟨reason,by
      simp only [first,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err],stop⟩⟩
  have ax := a.layout layout.cells layout.start
  obtain ⟨ys,bill,t,⟨before,second,alive,pass2,base⟩ | ⟨reason,second,stop⟩⟩ :=
    b.merge.start_run (bound := bound) b.width active pass
  case inr =>
    exact ⟨_,ax.append (bill.layout layout.cells layout.start),t,.inr ⟨reason,by
      simp only [first,second,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err],
      by rwa [← List.append_assoc]⟩⟩
  rw [direct] at base
  cases ok_injective base
  have fit := ax.append (bill.layout layout.cells layout.start)
  let empty := alloc.vec.Vec.new Way
  obtain ⟨zs,az,u,res⟩ := slots.write_bounded b.width alive pass2 (v := empty)
    ⟨own,own⟩ (bound := 1) (by simp [empty,alloc.vec.Vec.new]) (by scalar_tac) (by simpa using bytes)
  unfold empty at res
  refine ⟨_,fit.append az,u,?_⟩
  rcases res with ⟨v,write,push,ready,through⟩ | ⟨reason,write,stop⟩
  · obtain ⟨v',eq,len⟩ := gv_push_ok empty ⟨own,own⟩ (by simp [empty,alloc.vec.Vec.new]; scalar_tac)
    rw [push,ok.injEq] at eq
    cases eq
    obtain ⟨k,sub,-⟩ := usize_sub_ok (x := v.len) (y := 1#usize) (by simp [len])
    refine .inl ⟨⟨v⟩,?_,by simpa only [List.append_assoc] using ready,
      by simpa only [List.append_assoc] using through,?_⟩
    · simp only [first,second,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        Ways.try_add,write,sub]
    · simp only [direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        Ways.try_add,Lemma_irPlanTypingSlot.store,push,sub]
  · exact .inr ⟨reason,by
      simp only [first,second,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        Ways.try_add,write,WorldId.from_err],by simpa only [List.append_assoc] using stop⟩

/-- Expanding the reads of a finished record copies its own ids and then
    follows the ways in encounter order, preserving the allocation prefix. -/
theorem MergeHost.reads_of (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits)
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World}
    {W : eval.query.world.World} {ps : List Place} {h : heap.Heap}
    {π : Place} {i : Usize} (inv : WorldCore nodes c w W h ps)
    (key : ps[i.val]? = some π) (done : W.finished.val[i.val]? = some true)
    (places : ps.length + ps.length ≤ bound) (ways : W.ways.ways.val.length * 2 ≤ bound)
    (room : bound + 2 ≤ Usize.max) :
    MergeRun m live bound (W.try_reads_of (table.IndexBuffer.Blanket host) i)
      (W.try_reads_of directIds i) := by
  intro state prior here paid
  obtain ⟨r,read,atRec⟩ := spec_imp_exists (placeTable_record_spec inv.table
    (List.getElem?_eq_some_iff.mp key).1)
  obtain ⟨full,res,_,⟨-,-,-,⟨xs,ys,rx,ry,px,-⟩,-⟩,_,valid,-⟩ := inv.records _ _ _ key done atRec
  rw [res.fields.2.1] at rx
  rw [res.fields.2.2.1] at ry valid
  have py : ∀ j ∈ ys, j < W.ways.ways.val.length := fun j hj => valid j (by rw [ry.1]; exact hj)
  have nx := nodup_lt_length rx.2.1 px
  unfold eval.query.world.World.try_reads_of
  obtain ⟨xs',a,s,⟨copy,get,live1,pass1,base⟩ | ⟨reason,get,stop⟩⟩ :=
    b.decision_copy width here paid r.reads (by rw [idSetRep_length rx]; omega) room
  case inr =>
    exact ⟨_,a,s,.inr ⟨reason,by
      simp only [read,get,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err],stop⟩⟩
  have copySpec := idSet_copy_spec rx (by omega)
  have copied : r.reads.copy = ok copy := by
    unfold IdSet.copy
    simp only [base,uncurry,bind_ok,plan.types.copied]
  rw [copied,spec_ok] at copySpec
  obtain ⟨ys',bill,t,ans⟩ := b.way_places width live1 pass1 inv.ways places ways room copySpec px ry py
  refine ⟨_,a.append bill,t,?_⟩
  rw [← List.append_assoc]
  rcases ans with ⟨all,visit,live2,pass2,directVisit⟩ | ⟨reason,all,visit,stop⟩
  · exact .inl ⟨all,by simp only [read,get,visit,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch],
      live2,pass2,by simp only [read,base,directVisit,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]⟩
  · exact .inr ⟨reason,by
      simp only [read,get,visit,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err],stop⟩

end Lemma.Ir.Execution
