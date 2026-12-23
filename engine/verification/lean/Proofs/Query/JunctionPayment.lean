module
public import Proofs.Query.JunctionResults
public import Proofs.Query.JunctionWrites
public import Proofs.Query.SearchGatherWrites
public import Proofs.Query.WitnessWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place word entry : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {h : heap.Heap} {g : Gathered}
    {a : ARep} {rs : List Place} {any : Bool}

abbrev JunctionResult (M : Type) := Result (core.result.Result Unit storage.Stop × heap.Heap × Gathered × M)

def JunctionRun (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (checked : JunctionResult M) (ordinary : JunctionResult Unit) : Prop :=
  ∃ writes, Addressable m.bits writes ∧ ∃ next,
    (∃ h g, checked = ok (.Ok (),h,g,next) ∧ live next (prior ++ writes) ∧
      Passed m (prior ++ writes) ∧ ordinary = ok (.Ok (),h,g,())) ∨
    ∃ reason h g, checked = ok (.Err reason,h,g,next) ∧ GrowthStop m (prior ++ writes) reason

theorem StrictHost.junction_boolean (b : StrictHost host m live)
    (merge : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hw : WfHeap nodes h) (hg : GatheredRep nodes h g a rs any)
    (room : h.cells.val.length + 2 ≤ Usize.max) (space : a.size ≤ bound)
    (enough : bound + 2 ≤ Usize.max) (items : 65536 * 4 < 2 ^ (m.bits - 1))
    (cells : (h.cells.val.length + 1) * 96 < 2 ^ (m.bits - 1))
    (copies : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (hit value : Bool) :
    JunctionRun m live prior
      (lists.junction_boolean (Lemma.eval.cells.OperandBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        h g hit value state)
      (lists.junction_boolean directBool directIds h g hit value ()) := by
  cases hit with
  | false =>
    exact ⟨[],by simp [Addressable],state,.inl ⟨h,g,rfl,by simpa using here,
      by simpa using paid,rfl⟩⟩
  | true =>
    obtain ⟨⟨id,out⟩,call,grow,rep⟩ := spec_imp_exists (value_bool_spec h value hw room)
    obtain ⟨xs,ax,s,run⟩ := b.witness_boolean width here paid room cells items call
    unfold lists.junction_boolean
    rcases run with ⟨store,active,granted⟩ | ⟨reason,partialHeap,store,stop⟩
    case inr =>
      refine ⟨_,ax,s,.inr ⟨reason,partialHeap,g,?_,stop⟩⟩
      simp [store,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    have start : 16 * 8 < 2 ^ (m.bits - 1) := by omega
    obtain ⟨ys,ay,t,join⟩ := merge.gather_rep width active granted (gatheredRep_mono grow.1 hg)
      (r := .Single id) (B := .single (.bool value)) rep (by rw [single_size]; omega)
      enough copies start
    refine ⟨_,ax.append ay,t,?_⟩
    rw [← List.append_assoc]
    rcases join with ⟨dst,write,alive,pass,direct⟩ | ⟨reason,dst,write,stop⟩
    · refine .inl ⟨out,dst,?_,alive,pass,?_⟩
      · simp only [↓reduceIte,store,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,write]
      · simp only [↓reduceIte,plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer.boolean,
          call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,direct_join_result direct]
    · refine .inr ⟨reason,out,dst,?_,stop⟩
      simp [store,write,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

end Lemma.Ir.Execution
