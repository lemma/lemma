module
public import Proofs.Query.RustSearchWit
public import Proofs.ExecutionMerge

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom QuerySearch Lemma.eval Lemma.eval.query.astep

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {stride : Usize} {items : Slice Usize} {dst : alloc.vec.Vec outcome.Outcome}

def WitnessItems (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (call : Result (core.result.Result Unit storage.Stop × alloc.vec.Vec outcome.Outcome × M))
    (dst : alloc.vec.Vec outcome.Outcome) : Prop :=
  ∃ writes, Addressable m.bits writes ∧ ∃ next,
    (call = ok (.Ok (),dst,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
    ∃ reason partialRow, call = ok (.Err reason,partialRow,next) ∧
      GrowthStop m (prior ++ writes) reason

theorem WitnessItems.extend {prior writes call} (fits : Addressable m.bits writes)
    (tail : WitnessItems m live (prior ++ writes) call dst) :
    WitnessItems m live prior call dst := by
  obtain ⟨ys,bill,rest⟩ := tail
  exact ⟨_,fits.append bill,by rwa [← List.append_assoc]⟩

theorem SlotsAt.witness_items {state : M} {prior : List Event} {i : Usize}
    {ws : alloc.vec.Vec outcome.Outcome} (slots : SlotsAt outcome.Outcome host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (eq : dst.val = ws.val ++ (items.val.drop i.val).map outcome.Outcome.Val)
    (bytes : dst.val.length * stride.val < 2 ^ (m.bits - 1)) :
    WitnessItems m live prior
      (push_items_loop (plan.typing.Slot.Blanket outcome.Outcome host) ws items state i) dst := by
  unfold push_items_loop
  rw [loop.eq_1]
  dsimp only
  rw [push_items_loop.body]
  by_cases done : i ≥ Slice.len items
  · have ge : items.val.length ≤ i.val := by scalar_tac
    have same : dst = ws := alloc.vec.Vec.ext dst ws (by simpa [List.drop_eq_nil_of_le ge] using eq)
    exact ⟨[],by simp [Addressable],state,.inl ⟨by simp [done,same],by simpa using here,
      by simpa using paid⟩⟩
  have lt : i.val < items.val.length := by scalar_tac
  simp only [done,ite_false,slice_index_ok (List.getElem?_eq_getElem lt),bind_ok]
  rw [List.drop_eq_getElem_cons lt,List.map_cons] at eq
  have len := congrArg List.length eq
  simp only [List.length_append,List.length_cons] at len
  have room : ws.val.length < Usize.max := by have := dst.property; omega
  obtain ⟨g,s,r⟩ := slots.write width here paid (outcome.Outcome.Val items.val[i.val]) room
  have fits : Addressable m.bits (g.push stride.val ws.val.length) :=
    Growth.push_layout g (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bytes)
  rcases r with ⟨row,write,push,active,pass⟩ | ⟨reason,write,stop⟩
  case inr =>
    refine ⟨_,fits,s,.inr ⟨reason,ws,?_,stop⟩⟩
    simp [plan.typing.Slot.Blanket,write,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  apply WitnessItems.extend fits
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by simpa using step
  have pushed := alloc.vec.Vec.push_spec ws (outcome.Outcome.Val items.val[i.val]) room
  rw [push,spec_ok] at pushed
  simp only [plan.typing.Slot.Blanket,write,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,inc]
  exact slots.witness_items (i := j) (ws := row) width active pass
    (by rw [pushed,succ,List.append_assoc,List.singleton_append]; exact eq) bytes
termination_by items.val.length - i.val
decreasing_by omega

/-- Each kind of value is appended to the same buffer. Its capacity is
observed again after a kind transition, without assuming exact growth. -/
theorem SlotsAt.witness_values {state : M} {prior : List Event}
    {ws : alloc.vec.Vec outcome.Outcome} {parts : query.table.Parts}
    (slots : SlotsAt outcome.Outcome host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (eq : dst.val = ws.val ++ (parts.insts.items.val ++ parts.lists.items.val ++
      parts.other.items.val).map outcome.Outcome.Val)
    (bytes : dst.val.length * stride.val < 2 ^ (m.bits - 1)) :
    WitnessItems m live prior
      (push_values (plan.typing.Slot.Blanket outcome.Outcome host) ws parts state) dst := by
  have count := congrArg List.length eq
  simp only [List.length_append,List.length_map] at count
  have small := dst.property
  obtain ⟨first,_,firstEq⟩ := push_items_spec ws (alloc.vec.Vec.deref parts.insts.items)
    (by rw [deref_val]; omega)
  obtain ⟨second,_,secondEq⟩ := push_items_spec first (alloc.vec.Vec.deref parts.lists.items)
    (by rw [firstEq]; simp [deref_val]; omega)
  have bound : second.val.length ≤ dst.val.length := by
    rw [secondEq,firstEq]; simp [deref_val]; omega
  have one : first.val.length ≤ second.val.length := by rw [secondEq]; simp
  unfold push_values
  dsimp only
  unfold push_items
  obtain ⟨xs,cost,s,⟨read,active,pass⟩ | ⟨reason,partialRow,read,refused⟩⟩ :=
    slots.witness_items (i := 0#usize) (items := alloc.vec.Vec.deref parts.insts.items)
      (ws := ws) (dst := first) width here paid (by simpa using firstEq)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (one.trans bound)) bytes)
  case inr =>
    refine ⟨_,cost,s,.inr ⟨reason,partialRow,?_,refused⟩⟩
    simp [read,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  apply WitnessItems.extend cost
  simp only [read,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨ys,bill,t,⟨run,still,accept⟩ | ⟨reason,partialRow,run,refused⟩⟩ :=
    slots.witness_items (i := 0#usize) (items := alloc.vec.Vec.deref parts.lists.items)
      (ws := first) (dst := second) width active pass (by simpa using secondEq)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ bound) bytes)
  case inr =>
    refine ⟨_,bill,t,.inr ⟨reason,partialRow,?_,refused⟩⟩
    simp [run,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  apply WitnessItems.extend bill
  simp only [run,uncurry,bind_ok]
  exact slots.witness_items (i := 0#usize) (items := alloc.vec.Vec.deref parts.other.items)
    (ws := second) width still accept (by simp [eq,secondEq,firstEq,deref_val]) bytes

end Lemma.Ir.Execution
