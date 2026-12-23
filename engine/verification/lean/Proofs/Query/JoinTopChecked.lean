module
public import Proofs.Query.ForceChecked
public import Proofs.Query.SupplyLoopChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} {p pi : outcome.Place} {π ρ : Place}
    {R E : Place → ARec} {index : Nat}

open eval.query.astep plan.occurrences.Direct.Insts Lemma.Size RecordJoin

/-- A top alternative is built before it is joined. On refusal of the join,
the creation of the empty alternative is already in the host history. -/
theorem RecordHost.join_top (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    (layout : RecordLayout m place flag record row bound)
    (hw : WfHeap nodes h) {rep : Rep} {B : ARep} (hB : RepRep nodes h rep B)
    (size : 3 * h.cells.val.length ≤ bound) :
    ∃ xs, Addressable m.bits xs ∧
    ((∃ t reason, Parts.try_empty (table.IndexBuffer.Blanket host) state =
      ok (.Err reason,t) ∧ GrowthStop m (prior ++ xs) reason) ∨
    ∃ parts t, Parts.try_empty (table.IndexBuffer.Blanket host) state = ok (.Ok parts,t) ∧
      Parts.empty = ok parts ∧
      ((∃ u reason, Rep.try_join (table.IndexBuffer.Blanket host) rep (.Top parts) t =
        ok (.Err reason,u) ∧ GrowthStop m (prior ++ xs) reason) ∨
      ∃ dst u, Rep.try_join (table.IndexBuffer.Blanket host) rep (.Top parts) t =
        ok (.Ok dst,u) ∧ Rep.try_join directIds rep (.Top parts) () = ok (.Ok dst,()) ∧
        live u (prior ++ xs) ∧ Passed m (prior ++ xs) ∧ ∃ D, RepRep nodes h dst D)) := by
  obtain ⟨xs,charge,t,result⟩ := b.merge.empty_parts_checked b.width here paid
  have start := layout.start
  have ax := charge.layout (by omega) start
  rcases result with ⟨parts,call,active,pass,direct⟩ | ⟨reason,call,stop⟩
  case inr => exact ⟨xs,ax,.inl ⟨t,reason,call,stop⟩⟩
  have spec := parts_empty_spec nodes h
  rw [direct,spec_ok] at spec
  have top : RepRep nodes h (.Top parts) topR := spec
  have count := repRep_size hB
  have sz : topR.size = 0 := rfl
  have room := layout.room
  obtain ⟨ys,bill,u,result⟩ := b.merge.join_reps b.width hB top (by omega) room active pass
  have ay := bill.layout layout.cells start
  refine ⟨xs ++ ys,?_,.inr ⟨parts,t,call,direct,?_⟩⟩
  · exact ax.append ay
  rw [← List.append_assoc]
  rcases result with ⟨dst,write,ready,through,same⟩ | ⟨reason,write,stop⟩
  case inr => exact .inl ⟨u,reason,write,stop⟩
  obtain ⟨dst',joined,D,nextRep,-⟩ :=
    spec_imp_exists (rep_join_spec eqvV (eqvV_iff hw) hB top (by omega))
  have eq := direct_copy_result (call := Rep.try_join directIds rep (.Top parts) ()) joined
  rw [same] at eq
  cases ok_injective eq
  exact .inr ⟨dst,u,write,same,ready,through,D,nextRep⟩

end Lemma.Ir.Execution
