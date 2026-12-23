module
public import Proofs.Query.DirectOperators
public import Proofs.Query.DecisionWrites
public import Proofs.Query.RustSearchGather

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QuerySearch eval.query.table eval.query.astep

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place : Usize} {bound : Nat}

/-- All three indexes start independently, even when the ordinary call has
the same empty value in all three fields. -/
theorem MergeHost.empty_parts_checked (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior) :
    ∃ writes, MergeWrites 0 writes ∧ ∃ next,
      (∃ dst, Parts.try_empty (table.IndexBuffer.Blanket host) state = ok (.Ok dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧ Parts.empty = ok dst) ∨
      ∃ reason, Parts.try_empty (table.IndexBuffer.Blanket host) state =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  have cost : MergeWrites 0 (typeStart word.val) := .start b.wordSize
  obtain ⟨s,⟨a,ca,sa,pa,da⟩ | ⟨reason,ca,stop⟩⟩ := b.empty_decision width here paid
  case inr =>
    refine ⟨_,cost,s,.inr ⟨reason,?_,stop⟩⟩
    simp [Parts.try_empty,ca,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  obtain ⟨t,⟨i,ci,si,pi,di⟩ | ⟨reason,ci,stop⟩⟩ := b.empty_decision width sa pa
  case inr =>
    refine ⟨_,cost.append cost,t,.inr ⟨reason,?_,by rwa [← List.append_assoc]⟩⟩
    simp [Parts.try_empty,ca,ci,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  obtain ⟨u,res⟩ := b.empty_decision width si pi
  refine ⟨_,(cost.append cost).append cost,u,?_⟩
  rw [← List.append_assoc,← List.append_assoc]
  rcases res with ⟨o,co,so,po,doo⟩ | ⟨reason,co,stop⟩
  · rw [da] at di doo
    cases ok_injective di
    cases ok_injective doo
    refine .inl ⟨⟨a,a,a⟩,?_,so,po,?_⟩ <;>
      simp only [Parts.try_empty,ca,ci,co,empty_parts,da,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
  · refine .inr ⟨reason,?_,stop⟩
    simp [Parts.try_empty,ca,ci,co,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

theorem MergeHost.gather_initial (top flag : Bool) (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior) :
    ∃ writes, MergeWrites 0 writes ∧ ∃ next,
      (∃ dst, Gathered.try_initial (table.IndexBuffer.Blanket host) top flag state = ok (.Ok dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        Gathered.try_initial directIds top flag () = ok (.Ok dst,())) ∨
      ∃ reason, Gathered.try_initial (table.IndexBuffer.Blanket host) top flag state =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨xs,cx,s,⟨a,ca,sa,pa,da⟩ | ⟨reason,ca,stop⟩⟩ := b.empty_parts_checked width here paid
  case inr =>
    refine ⟨_,cx,s,.inr ⟨reason,?_,stop⟩⟩
    simp [Gathered.try_initial,ca,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  obtain ⟨t,start,_⟩ := spec_imp_exists TableSpec.new_spec
  obtain ⟨mid,res⟩ := checked_new_index b.slots sa pa width start
  refine ⟨_,.append cx (.start b.wordSize),mid,?_⟩
  rw [← List.append_assoc]
  rcases res with ⟨call,active,pass⟩ | ⟨reason,call,bytes,denied⟩
  · refine .inl ⟨⟨if top then .Top a else .Plain flag a,alloc.vec.Vec.new outcome.Place,t,top || flag⟩,?_,active,pass,?_⟩
    · cases top <;> simp [Gathered.try_initial,ca,table.IndexBuffer.Blanket.index,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
    · cases top <;> simp [Gathered.try_initial,direct_empty_parts,da,start,uncurry,
        plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index,
        core.result.Result.Insts.CoreOpsTry.branch]
  · refine .inr ⟨reason,?_,?_⟩
    · cases top <;> simp [Gathered.try_initial,ca,table.IndexBuffer.Blanket.index,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩

theorem MergeHost.gather_start (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior) :
    ∃ writes, MergeWrites 0 writes ∧ ∃ next,
      (∃ dst, Gathered.try_new (table.IndexBuffer.Blanket host) state = ok (.Ok dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧ Lemma.Link.QueryLists.directNew = ok dst) ∨
      ∃ reason, Gathered.try_new (table.IndexBuffer.Blanket host) state =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨xs,hx,t,⟨g,call,active,grants,direct⟩ | stop⟩ :=
    b.gather_initial false false width here paid
  · refine ⟨_,hx,t,.inl ⟨g,call,active,grants,?_⟩⟩
    simp only [Lemma.Link.QueryLists.directNew,Gathered.try_new,direct,uncurry,bind_ok,plan.types.copied]
  · exact ⟨_,hx,t,.inr stop⟩

variable {nodes : List ir.program.Node} {h : heap.Heap}
    {g : Gathered} {a : ARep} {rs : List Place} {any : Bool}
    {p : outcome.Place} {π : Place}

/-- A repeated read touches neither buffer. A first read grows the index
before the ordered places, each with its own capacity. -/
theorem MergeHost.gather_read (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h) (hg : GatheredRep nodes h g a rs any)
    (hp : PlaceRep nodes h p π) (few : rs.length < bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1)) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ dst, Gathered.try_read (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) g p state = ok (.Ok (),dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧ Lemma.Link.QueryLists.directRead g p = ok dst) ∨
      ∃ reason discarded, Gathered.try_read (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) g p state =
        ok (.Err reason,discarded,next) ∧ GrowthStop m (prior ++ writes) reason := by
  have count := hg.2.1.1.length_eq
  have k := seenRep_entries hg.2.1
  obtain ⟨⟨added,t⟩,ins,_⟩ := spec_imp_exists (seen_insert_spec hn hw hg.2.1 hp
    (alloc.vec.Vec.len g.reads) (alloc.vec.Vec.len_val _) (by omega))
  obtain ⟨writes,charge,mid,⟨call,active,pass⟩ | ⟨reason,call,stop⟩⟩ :=
    b.mark width here paid (k.trans_lt few) ins
  case inr =>
    refine ⟨_,charge.layout cells start,mid,.inr ⟨reason,g,?_,stop⟩⟩
    simp [Gathered.try_read,table.IndexBuffer.Blanket.remember,call,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [Gathered.try_read,table.IndexBuffer.Blanket.remember,call,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,gathered_read,ins]
  cases added
  · exact ⟨_,charge.layout cells start,mid,.inl ⟨{g with seen := t},by simp,active,pass,by simp⟩⟩
  have fits : (g.reads.val.length + 1) * place.val < 2 ^ (m.bits - 1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bytes
  obtain ⟨growth,next,⟨dst,store,push,ready,passed⟩ | ⟨reason,store,stop⟩⟩ :=
    SlotsAt.write slots width active pass (v := g.reads) p (by omega)
  · refine ⟨_,(charge.layout cells start).append (growth.push_layout fits),
      next,.inl ⟨{g with reads := dst,seen := t},?_,?_,?_,?_⟩⟩
    · simp [store,uncurry]
    · rwa [← List.append_assoc]
    · rwa [← List.append_assoc]
    · simp [push]
  · refine ⟨_,(charge.layout cells start).append (growth.push_layout fits),
      next,.inr ⟨reason,{g with seen := t},?_,?_⟩⟩
    · simp [store,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rwa [← List.append_assoc]

end Lemma.Ir.Execution
