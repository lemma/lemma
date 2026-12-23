module
public import Proofs.Query.DirectOperators
public import Proofs.Query.GatherReads
public import Proofs.Query.OutcomeWrites
public import Proofs.Query.WorldForce

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QuerySearch eval.query.astep eval.query.astep.lists
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place : Usize} {bound : Nat} {nodes : List ir.program.Node} {h : heap.Heap}
    {a : ARep} {rs πs : List Place} {any : Bool} {v : Slice outcome.Place}

open eval.query.table

/-- A branch can be published only after both its result and every read have
been recorded. A partially updated gatherer is discarded on refusal. -/
def GatherResult (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (checked : Result (core.result.Result Unit storage.Stop × Gathered × M))
    (ordinary : Result Gathered) : Prop :=
  ∃ writes, Addressable m.bits writes ∧ ∃ next,
    (∃ dst, checked = ok (.Ok (),dst,next) ∧ live next (prior ++ writes) ∧
      Passed m (prior ++ writes) ∧ ordinary = ok dst) ∨
    ∃ reason discarded, checked = ok (.Err reason,discarded,next) ∧
      GrowthStop m (prior ++ writes) reason

variable {state : M} {prior : List Event} {g : Gathered}

theorem MergeHost.gather_add_prefix (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h)
    (hg : GatheredRep nodes h g a rs any) (hp : List.Forall₂ (PlaceRep nodes h) v.val πs)
    {o : outcome.Outcome} {O : Outcome} (ho : OutcomeRep nodes h o O)
    (size : h.cells.val.length ≤ bound) (space : a.size + 1 ≤ bound)
    (few : ∀ i < πs.length, (readsAdd rs (πs.take i)).length < bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1)) :
    GatherResult m live prior (Gathered.try_add (table.IndexBuffer.Blanket host)
      (plan.typing.Slot.Blanket outcome.Place host) g h v o state) (Gathered.add g h v o) := by
  obtain ⟨xs,cx,mid,⟨r,call,active,pass,direct⟩ | ⟨reason,call,stop⟩⟩ :=
    b.add_outcome width hw ho hg.1 size space room here paid
  case inr =>
    refine ⟨_,cx.layout cells start,mid,.inr ⟨reason,g,?_,stop⟩⟩
    simp [Gathered.try_add,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  have result := rep_add_spec hw eqvV (WorldEnsure.eqvV_iff hw) hg.1 ho (by omega)
  simp only [Rep.add,direct,uncurry,bind_ok,plan.types.copied,spec_ok] at result
  obtain ⟨C,hC,-⟩ := result
  have rep : GatheredRep nodes h {g with rep := r} C rs any := ⟨hC,hg.2⟩
  obtain ⟨ys,space',next,res⟩ := b.gather_prefix (rs := rs) (a := C) (any := any)
    slots width active pass hn hw hp {g with rep := r} 0#usize
    (by simpa [readsAdd] using rep) few room cells start bytes
  refine ⟨_,(cx.layout cells start).append space',next,?_⟩
  rw [← List.append_assoc]
  rcases res with ⟨dst,write,alive,passed,ordinary⟩ | ⟨reason,discarded,write,stop⟩
  · refine .inl ⟨{dst with any := true},?_,alive,passed,?_⟩ <;>
      simp only [Gathered.add,Gathered.try_add,call,direct,try_read_places,write,ordinary,
        uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]
  · refine .inr ⟨reason,discarded,?_,stop⟩
    simp [Gathered.try_add,call,try_read_places,write,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

theorem MergeHost.gather_add (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h)
    (hg : GatheredRep nodes h g a rs any) (hp : List.Forall₂ (PlaceRep nodes h) v.val πs)
    {o : outcome.Outcome} {O : Outcome} (ho : OutcomeRep nodes h o O)
    (size : h.cells.val.length ≤ bound) (space : a.size + 1 ≤ bound)
    (few : rs.length + πs.length ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1)) :
    GatherResult m live prior (Gathered.try_add (table.IndexBuffer.Blanket host)
      (plan.typing.Slot.Blanket outcome.Place host) g h v o state) (Gathered.add g h v o) := by
  refine b.gather_add_prefix slots width here paid hn hw hg hp ho size space ?_ room cells start bytes
  intro k lt
  have count := length_readsAdd rs (πs.take k)
  rw [List.length_take] at count
  omega

theorem MergeHost.gather_join (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h)
    (hg : GatheredRep nodes h g a rs any) {other : AResult} {B : ARep}
    (ho : RepRep nodes h other.rep B)
    (hp : List.Forall₂ (PlaceRep nodes h) other.reads.val πs)
    (space : a.size + B.size ≤ bound)
    (few : rs.length + πs.length ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1)) :
    GatherResult m live prior (Gathered.try_join (table.IndexBuffer.Blanket host)
      (plan.typing.Slot.Blanket outcome.Place host) g other state) (Lemma.Link.QueryLists.directMerge g other) := by
  obtain ⟨xs,cx,mid,⟨r,call,active,pass,direct⟩ | ⟨reason,call,stop⟩⟩ :=
    b.join_reps width hg.1 ho space room here paid
  case inr =>
    refine ⟨_,cx.layout cells start,mid,.inr ⟨reason,g,?_,stop⟩⟩
    simp [Gathered.try_join,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  have result := rep_join_spec_wf hw hg.1 ho (by omega)
  simp only [Rep.join,direct,uncurry,bind_ok,plan.types.copied,spec_ok] at result
  obtain ⟨C,hC,-⟩ := result
  have rep : GatheredRep nodes h {g with rep := r} C rs any := ⟨hC,hg.2⟩
  obtain ⟨ys,space',next,res⟩ := b.gather_loop (rs := rs) (a := C) (any := any)
    (v := alloc.vec.Vec.deref other.reads) (πs := πs) slots width active pass hn hw
    (by simpa using hp) {g with rep := r} 0#usize
    (by simpa [readsAdd] using rep) few room cells start bytes
  refine ⟨_,(cx.layout cells start).append space',next,?_⟩
  rw [← List.append_assoc]
  rcases res with ⟨dst,write,alive,passed,ordinary⟩ | ⟨reason,discarded,write,stop⟩
  · refine .inl ⟨dst,?_,alive,passed,?_⟩ <;>
      simp only [Lemma.Link.QueryLists.directMerge,Gathered.try_join,call,direct,try_read_places,write,ordinary,
        uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]
  · exact .inr ⟨reason,discarded,by simpa only [Gathered.try_join,call,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,try_read_places] using write,stop⟩

theorem MergeHost.gather_rep (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hg : GatheredRep nodes h g a rs any) {r : Rep} {B : ARep} (hr : RepRep nodes h r B)
    (space : a.size + B.size ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1)) :
    GatherResult m live prior (Gathered.try_join_rep (table.IndexBuffer.Blanket host) g r state)
      (Lemma.Link.QueryLists.directJoinRep g r) := by
  obtain ⟨xs,cx,next,res⟩ := b.join_reps width hg.1 hr space room here paid
  refine ⟨_,cx.layout cells start,next,?_⟩
  rcases res with ⟨rep,call,active,pass,direct⟩ | ⟨reason,call,stop⟩
  · refine .inl ⟨{g with rep := rep, any := true},?_,active,pass,?_⟩ <;>
      simp only [Lemma.Link.QueryLists.directJoinRep,Gathered.try_join_rep,call,direct,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]
  · refine .inr ⟨reason,g,?_,stop⟩
    simp [Gathered.try_join_rep,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end Lemma.Ir.Execution
