module
public import Proofs.Query.EnsureLoopChecked
public import Proofs.Query.ReturnChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world eval.query.ways
open QueryTable WorldStorage WorldId WorldEnsure NeedStackSpec plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record row stride rep : Usize} {bound n : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World}
    {W : eval.query.world.World} {h : heap.Heap} {ps : List Place}
    {state : M} {prior : List Event} {p : outcome.Place} {π : Place}

/-- A finished cache hit never requests a schedule. Otherwise the first
    round starts with just the place returned by interning. -/
def VisitWork (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (bound : Nat) (W : eval.query.world.World) (h : heap.Heap) (p : outcome.Place) : Prop :=
  ∀ i t, W.id p = ok (.Ok i,t) → t.finished.val[i.val]? = some false →
    ∀ src added dst, IdSet.new = ok src → IdSet.insert src i = ok (added,dst) →
      EnsureWork host m live bound { t with later := dst } h

theorem ensure_checked (b : Lemma.Size.RetryHost host m live word entry place flag record row rep)
    (links : SlotsAt (Option Link) host m live stride)
    (layout : RecordLayout m place flag record row bound)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (stage : Stage c w) (fits : c.Fits) (precision : c.δ = δRust)
    (inv : WorldRep nodes c w W h ps) (calm : Calm c n w (WorldEnsure.Done W ps))
    (wf : WfHeap nodes h) (atKey : PlaceRep nodes h p π) (good : Late.GoodP w c.ann π)
    (few : ps.length < bound) (work : VisitWork host m live bound W h p)
    (here : live state prior) (paid : Passed m prior) :
    W.try_ensure (RoundBuffer.Blanket host) h p state ⦃ r =>
      WorldEnded m live prior id (W.ensure h p) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  unfold eval.query.world.World.ensure eval.query.world.World.try_ensure
  refine spec_bind (b.records.checked_id here paid inv.toWorldCore atKey few layout) ?_
  rintro ⟨r,t,s⟩ ⟨xs,ax,ans⟩
  dsimp only [uncurry] at ans ⊢
  rcases ans with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_err,bind_ok,spec_ok,id]
    exact .stopped paid ax stop rfl
  have spec := world_id_rep inv wf atKey
  rw [same,spec_ok] at spec
  obtain ⟨qs,inv1,move,done,key⟩ := spec
  dsimp only at inv1 move done key
  simp only [try_id_eq,same,bind_ok,uncurry]
  cases r with
  | Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_err,bind_ok,uncurry,spec_ok]
    exact .granted ax active pass rfl
  | Ok i =>
  have calm1 : Calm c n w (WorldEnsure.Done t qs) := by rw [done]; exact calm
  have ix : i.val < t.finished.val.length := by
    rw [inv1.finishedLen]; exact (List.getElem?_eq_some_iff.mp key).1
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,vec_index_ok (List.getElem?_eq_getElem ix)]
  cases flag : t.finished.val[i.val] with
  | true =>
    simp only [↓reduceIte,bind_ok,uncurry,spec_ok]
    exact .granted ax active pass rfl
  | false =>
  obtain ⟨o,get,none⟩ := spec_imp_exists (top_spec inv1.idle.2.1)
  have noTop : o = Option.none := by simpa using none
  subst o
  simp only [Bool.false_eq_true,↓reduceIte,get,bind_ok,core.option.Option.is_some,Option.isSome_none,
    massert,not_false_eq_true]
  refine WorldEnded.after_writes ax paid ?_
  obtain ⟨ys,bill,u,⟨src,create,alive,through,direct⟩ | ⟨reason,create,stop⟩⟩ :=
    b.records.merge.start_run (bound := bound) b.records.width active pass
  all_goals
    simp only [RoundBuffer.Blanket,ProjectionBuffer.Blanket,create,uncurry,bind_ok]
  case inr =>
    simp only [from_err,bind_ok,spec_ok]
    exact .stopped pass (bill.layout layout.cells layout.start) stop rfl
  refine WorldEnded.after_writes (bill.layout layout.cells layout.start) pass ?_
  have seed : IdSet.new = ok src := by
    unfold IdSet.new
    simp only [direct,uncurry,bind_ok,plan.types.copied]
  have rep0 := idSet_new_spec
  rw [seed,spec_ok] at rep0
  have room := layout.room
  obtain ⟨zs,charge,v,⟨added,dst,insert,ready,pass2,base⟩ | ⟨reason,dst,insert,stop⟩⟩ :=
    b.records.merge.decision_insert b.records.width alive through rep0
      (by simp; omega : ([] : List Nat).length < bound) (by simp; omega) i
  all_goals
    simp only [RunBuffer.Blanket,ReadBuffer.Blanket,RecordBuffer.Blanket,
      RecordBuffer.Blanket.schedule,insert,bind_ok,uncurry]
  case inr =>
    simp only [from_err,bind_ok,spec_ok]
    exact .stopped through (charge.layout layout.cells layout.start) stop rfl
  have scheduled := idSet_insert_spec rep0 i (by simp; omega)
  rw [base,spec_ok] at scheduled
  obtain ⟨-,ids⟩ := scheduled
  simp only [List.not_mem_nil,↓reduceIte,List.nil_append] at ids
  have inv2 : WorldRep nodes c w { t with later := dst } h qs :=
    { inv1 with later := ⟨_,ids,fun j hj => ⟨π,by rw [List.mem_singleton.mp hj]; exact key,good⟩⟩ }
  have flags : ∀ (j : Nat) ρ, qs[j]? = some ρ →
      (t.finished.val[j]? = some true ↔ WorldEnsure.Done t qs ρ) := by
    intro j ρ pos
    refine ⟨fun f => ⟨j,pos,f⟩,fun ⟨k,hk,hf⟩ => ?_⟩
    have eq := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp pos).1
      inv1.table.2.1).mp (pos.trans hk.symm)
    rwa [eq]
  have work1 := work _ _ same (by rw [List.getElem?_eq_getElem ix,flag]) _ _ _ seed base
  simp only [direct,uncurry,bind_ok,Lemma_irEvalQueryWorldRecordBuffer.schedule,base]
  refine WorldEnded.after_writes (charge.layout layout.cells layout.start) through ?_
  exact ensure_loop_checked b links layout bytes fits precision work1 .start stage inv2 calm1
    flags (fun _ ⟨_,pos,_⟩ => List.mem_of_getElem? pos) move.wf ready pass2 i

end Lemma.Ir.Execution
