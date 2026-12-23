module

public import Proofs.Query.WaySize
public import Proofs.Query.GlobalMarks
public import Proofs.Query.WalkFunding

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable WorldEnsure Globals
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot : Usize}
    {bound : Nat} {ps : List Place}

/-- Traverse the source ids in order. Even when many steps refer to the
    same rows, every completed merge again contains at most one id per place. -/
theorem RecordHost.merge_reads (b : RecordHost host m live word entry place flag record slot)
    (layout : RecordLayout m place flag record slot bound)
    (here : live state prior) (paid : Passed m prior)
    {dst src : IdSet} (left : ReadsOk ps dst) (right : ReadsOk ps src)
    (small : 2 * ps.length ≤ bound) (limit : ps.length ≤ heapRoom + 1) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ changed out, dst.try_insert_all (table.IndexBuffer.Blanket host) src state =
        ok (.Ok changed,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        dst.try_insert_all directIds src () = ok (.Ok changed,out,()) ∧ ReadsOk ps out) ∨
      ∃ reason out, dst.try_insert_all (table.IndexBuffer.Blanket host) src state =
        ok (.Err reason,out,next) ∧ GrowthStop m (prior ++ writes) reason := by
  have hx := left.places.length
  have hy := right.places.length
  obtain ⟨xs,rep,-⟩ := left.places
  rw [idSetRep_length rep] at hx
  obtain ⟨writes,charge,next,result⟩ := b.merge.decision_rows (other := src) b.width here paid
    rep 0#usize false (by simp; omega) layout.room
  refine ⟨writes,charge.layout layout.cells layout.start,next,?_⟩
  rcases result with ⟨changed,out,call,active,pass,direct⟩ | stop
  · refine .inl ⟨changed,out,call,active,pass,direct,?_⟩
    have facts := left.places.insert_all right.places limit
    have run : dst.try_insert_all directIds src () = ok (.Ok changed,out,()) := direct
    rw [Lemma.Size.try_insert_all_eq] at run
    obtain ⟨⟨a,t⟩,eq,last⟩ := (bind_eq_ok ..).mp run
    cases ok_injective last
    rw [eq,spec_ok] at facts
    exact ⟨_,facts⟩
  · exact .inr stop

end Lemma.Ir.Execution
