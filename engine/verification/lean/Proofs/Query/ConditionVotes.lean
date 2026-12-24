module
public import Proofs.Query.ConditionHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness.Work PlanRoom

abbrev Indices := alloc.vec.Vec Usize

def EmptyAt (n : Nat) (v : Votes) :=
  v.users.val = List.replicate n (alloc.vec.Vec.new Usize) ∧ v.left.val = List.replicate n 1#usize

theorem fill (n i : Usize) (v : Votes) (init : EmptyAt i.val v) (le : i.val ≤ n.val) :
    Votes.new_loop n v.users v.left i ⦃ r => EmptyAt n.val ⟨r.1,r.2⟩ ⦄ := by
  unfold Votes.new_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i < n
  case neg =>
    have eq : n.val = i.val := by scalar_tac
    simpa only [Votes.new_loop.body,lt,↓reduceIte,bind_ok,spec_ok,eq] using init
  have cap : i.val < Usize.max := by scalar_tac
  obtain ⟨a,rows,ra⟩ := gv_push_ok v.users (alloc.vec.Vec.new Usize)
    (by rw [init.1,List.length_replicate]; exact cap)
  obtain ⟨b,counts,rb⟩ := gv_push_ok v.left 1#usize
    (by rw [init.2,List.length_replicate]; exact cap)
  obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by scalar_tac
  have next : EmptyAt j.val ⟨a,b⟩ := by
    simp only [EmptyAt,ra,rb,init.1,init.2,succ,List.replicate_succ',and_self]
  simp only [Votes.new_loop.body,lt,↓reduceIte,rows,counts,add,bind_ok]
  exact fill n j ⟨a,b⟩ next (by scalar_tac)
termination_by n.val - i.val
decreasing_by scalar_tac

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {word row : Usize}

/-- The reservation for the counters follows the reservation for the rows,
including when the host only grants the first. -/
theorem create (n : Usize) (rows : FreshHost Indices host m live row)
    (words : FreshHost Usize host m live word) (width : m.bits = Usize.numBits)
    (rowRoom : n.val * row.val < 2 ^ (m.bits-1))
    (wordRoom : n.val * word.val < 2 ^ (m.bits-1))
    (active : live state prior) (paid : Passed m prior) :
    ∃ v, EmptyAt n.val v ∧
      PlanRoom.Supplied m live (prior ++ freshEvents n.val row.val ++ freshEvents n.val word.val)
        (Votes.new (plan.premises.TableBuffer.Blanket _ host)
          (plan.premises.TableBuffer.Blanket _ host) n state) v := by
  obtain ⟨⟨a,b⟩,call,init⟩ := spec_imp_exists (fill n 0#usize
    ⟨alloc.vec.Vec.new Indices,alloc.vec.Vec.new Usize⟩ ⟨rfl,rfl⟩ (by simp))
  refine ⟨⟨a,b⟩,init,?_⟩
  apply (supply_row rows active paid width n (by rwa [← width])).continueWith
  · intro s first here pass
    obtain ⟨t,granted | denied⟩ := supply_row words here pass width n (by rwa [← width])
    · exact ⟨t,.inl ⟨by simp only [Votes.new,first,granted.1,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,call],granted.2⟩⟩
    · exact ⟨t,.inr ⟨by simp only [Votes.new,first,denied.1,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err],denied.2⟩⟩
  · intro s denied
    simp only [Votes.new,denied,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err]

end Lemma.Ir.Execution.Conditions
