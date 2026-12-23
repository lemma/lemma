module

public import Proofs.Query.BodyFinish
public import Proofs.Query.FindResultWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {h : heap.Heap} {a : ARep} {rs πs : List Place}
    {any : Bool} {v : Slice outcome.Place} {g : Gathered}

variable {post : BodyPostcondition} {more : MorePlaces} {rho : outcome.Place} {π : Place}

open WorldEnsure

theorem MergeHost.body_join (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hw : WfHeap nodes h) (hg : GatheredRep nodes h g a rs any)
    {r : query.table.Rep} {B : ARep} (hr : RepRep nodes h r B)
    (space : 6 * h.cells.val.length ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    {k : core.result.Result Unit storage.Stop × Gathered × M → Result (BodyReturn M)}
    (denied : ∀ s g t, k (.Err s,g,t) = ok (.Err (.Stop s),h,g,more,t))
    (next : ∀ dst t xs A, live t (prior ++ xs) → Passed m (prior ++ xs) →
      GatheredRep nodes h dst A rs true → Lemma.Link.QueryLists.directJoinRep g r = ok dst →
      k (.Ok (),dst,t) ⦃ BodyEnded m live (prior ++ xs) post ⦄) :
    Std.bind (g.try_join_rep (table.IndexBuffer.Blanket host) r state) k
      ⦃ BodyEnded m live prior post ⦄ := by
  have cap : a.size + B.size ≤ bound := by
    have := repRep_size hg.1
    have := repRep_size hr
    omega
  refine GatherResult.then_body (b.gather_rep width here paid hg hr cap room cells start)
    paid denied ?_
  intro dst t xs active pass join
  obtain ⟨A,valid⟩ := gathered_after_join hw hg hr cap room join
  exact next _ t xs A active pass valid join

end Lemma.Ir.Execution
