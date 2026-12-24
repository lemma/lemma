module
public import Proofs.Query.ConditionDrain
public import Proofs.Query.InspectionLaunch

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness.Work PlanRoom

variable [DecidableEq Place] {places : List Place} {users : Rows}
  {rows : Slice (alloc.vec.Vec Usize)} {needs : Place → Option (List Place)} {slack : Place → Nat}
  {cells : alloc.vec.Vec Usize} {M : Type} {host : storage.Storage M}
  {m : Machine} {live : M → List Event → Prop} {state : M} {prior : List Event} {word : Usize}

theorem started
    (counter : Counters places cells.val (start needs slack places).left) :
    propagate_loop0 cells (alloc.vec.Vec.new Usize) cells.len ⦃ r =>
      Rep places (start needs slack places) cells.val r ⦄ := by
  refine spec_mono (seed (n := cells.len) (waiting := alloc.vec.Vec.new Usize)
    (pending := []) counter .nil (by simp [alloc.vec.Vec.len])) ?_
  intro r stack
  have len : cells.len.val = places.length := counter.size
  rw [len,List.take_length,List.append_nil] at stack
  refine ⟨counter,?_⟩
  have eq : (places.filter fun y => decide ((start needs slack places).left y = 0)) =
      (start needs slack places).waiting := by
    apply List.filter_congr
    intro y mem
    simp [start,mem]
  rwa [eq] at stack

theorem checked (unique : places.Nodup) (adj : RowsRep places rows users)
    (index : Indexed needs users places)
    (counter : Counters places cells.val (start needs slack places).left)
    (fresh : FreshHost Usize host m live word) (width : m.bits = Usize.numBits)
    (room : places.length * word.val < 2 ^ (m.bits-1))
    (active : live state prior) (paid : Passed m prior) :
    ∃ out, ResultOf places (drain users places.length (start needs slack places) []) out ∧
      PlanRoom.Supplied m live (prior ++ freshEvents places.length word.val)
        (propagate (plan.premises.TableBuffer.Blanket _ host) rows cells state) out := by
  obtain ⟨stack,first,rep⟩ := spec_imp_exists (started counter)
  obtain ⟨out,second,result⟩ := spec_imp_exists
    (dispatch unique adj index places.length (by simp) (initial unique) rep)
  have len : cells.len.val = places.length := counter.size
  obtain ⟨s,status⟩ := supply_row fresh active paid width cells.len (by rwa [len,← width])
  rw [len] at status
  refine ⟨out,result,s,?_⟩
  unfold propagate
  rcases status with ⟨call,here,pass⟩ | ⟨call,denied⟩
  · exact .inl ⟨by simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      first,second],here,pass⟩
  · exact .inr ⟨by simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err],denied⟩

end Lemma.Ir.Execution.Conditions
