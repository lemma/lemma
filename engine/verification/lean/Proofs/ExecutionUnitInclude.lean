module
public import Proofs.ExecutionUnitCost

/-! Extending an already populated operand or read vector. Each push
sees its own capacity, including any spare room after a previous push. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M T : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {stride : Usize} {dst : alloc.vec.Vec T}
    {sizes : Slice T} {count : Nat}

theorem SlotsAt.append_operands {state : M} {prior : List Event} {i : Usize} {row : alloc.vec.Vec T}
    (b : SlotsAt T host m live stride) (small : stride.val ≤ 16)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (eq : dst.val = row.val ++ sizes.val.drop i.val) (len : dst.val.length ≤ count) (bound : Nat) :
    let call := units.append_operands_loop (plan.typing.Slot.Blanket T host) state row sizes i
    ∃ writes, JunctionWrites bound count writes ∧ ∃ next,
      (call = ok (.Ok dst,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, call = ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  dsimp only
  unfold units.append_operands_loop
  rw [loop.eq_1]
  dsimp only
  simp only [units.append_operands_loop.body]
  by_cases hit : i < sizes.len
  case neg =>
    have ge : sizes.val.length ≤ i.val := by scalar_tac
    rw [List.drop_eq_nil_of_le ge,List.append_nil] at eq
    have same : dst = row := by apply alloc.vec.Vec.ext; exact eq
    subst dst
    exact ⟨[],.empty,state,.inl ⟨by simp [hit],by simpa using here,by simpa using paid⟩⟩
  have lt : i.val < sizes.val.length := by scalar_tac
  have pick := typ_slice_index sizes i _ (List.getElem?_eq_getElem lt)
  rw [List.drop_eq_getElem_cons lt] at eq
  have more : row.val.length < dst.val.length := by rw [eq]; simp [lt]
  have room : row.val.length < Usize.max := more.trans_le dst.property
  obtain ⟨g,mid,⟨after,push,add,active,grants⟩ | ⟨reason,push,stop⟩⟩ :=
    b.write (v := row) width here paid sizes.val[i.val] room
  case inr =>
    refine ⟨_,.push (g := g) small (more.trans_le len),mid,.inr ⟨reason,?_,stop⟩⟩
    simp [hit,pick,push,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  obtain ⟨j,inc,plus⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have tail : dst.val = after.val ++ sizes.val.drop j.val := by
    rw [plus,Replay.vec_push_ok_val add,List.append_assoc]
    exact eq
  obtain ⟨later,cost,next,run⟩ := b.append_operands small width active grants tail len bound
  refine ⟨_,.append (.push (g := g) small (more.trans_le len)) cost,next,?_⟩
  rw [← List.append_assoc]
  simpa only [units.append_operands_loop,units.append_operands_loop.body,hit,ite_true,pick,push,inc,
    bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] using run
termination_by sizes.val.length - i.val
decreasing_by scalar_tac

end Lemma.Ir.Execution
