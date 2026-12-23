module
public import Proofs.Query.UnitSelection

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.graph RoomUnit
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {stride : Usize} {bound : Nat}

structure ColumnHost (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (stride : Usize) (bound : Nat) : Prop where
  width : m.bits = Usize.numBits
  slots : SlotsAt Usize host m live stride
  room : bound + 2 ≤ Usize.max
  bytes : bound * stride.val < 2 ^ (m.bits - 1)

/-- A column shared with an earlier unit does not request another slot. -/
theorem ColumnHost.extend (b : ColumnHost host m live stride bound)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior)
    (dim : Slice (Usize × plan.measures.Wide)) (small : ∀ p ∈ dim.val, p.1.val < bound)
    (cs : alloc.vec.Vec Usize) (i : Usize) (L : List Nat) (inv : CInvWithin bound L cs.val) :
    extend_columns_loop (plan.typing.Slot.Blanket _ host) cs dim state i ⦃ r =>
      WorldEnded m live prior _root_.id
        (extend_columns_loop (Lemma_irPlanTypingSlot _) cs dim () i)
        (r.1,(r.2.1,()),r.2.2) ⦄ := by
  unfold extend_columns_loop
  rw [loop.eq_1]
  conv in (loop _ (cs,(),i)) => rw [loop.eq_1]
  dsimp only
  rw [extend_columns_loop.body,extend_columns_loop.body]
  by_cases lt : i < Slice.len dim
  case neg =>
    simp only [lt,ite_false,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hi : i.val < dim.val.length := by scalar_tac
  have hn : dim.val.length ≤ Usize.max := dim.property
  obtain ⟨⟨a,w⟩,atRow⟩ : ∃ x, dim.val[i.val]? = some x :=
    ⟨_,List.getElem?_eq_getElem hi⟩
  have next := cinv_snoc inv a (small (a,w) (List.mem_of_getElem? atRow))
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
  have hj : j.val = i.val + 1 := by simpa using step
  simp only [lt,ite_true,slice_at i atRow,bind_ok,uncurry_apply_pair,contains_usize,deref_val]
  by_cases present : a ∈ cs.val
  · simp only [present,decide_true,ite_true,inc,bind_ok]
    exact b.extend here paid dim small cs j L inv
  simp only [present,decide_false,Bool.false_eq_true,ite_false] at next ⊢
  have len := cinv_length next
  simp at len
  obtain ⟨xs,ax,mid,result⟩ := SlotsAt.write_bounded b.slots b.width here paid
    (v := cs) a (by omega) b.room b.bytes
  rcases result with ⟨dst,wrote,push,active,pass⟩ | ⟨reason,denied,stop⟩
  · obtain ⟨out,call,eq⟩ := spec_imp_exists (alloc.vec.Vec.push_spec cs a (by have := b.room; omega))
    rw [push] at call
    cases ok_injective call
    rw [← eq] at next
    simp only [wrote,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,inc]
    refine spec_mono (b.extend active pass dim small dst j _ next) ?_
    exact fun _ h => WorldEnded.prepend h ax paid
  · simp only [denied,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid ax stop rfl
termination_by dim.val.length - i.val
decreasing_by all_goals omega

/-- Visit every unit, then the target. A failed column insertion
discards the partial row before any later dimension can be inspected. -/
theorem ColumnHost.collect (b : ColumnHost host m live stride bound)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior)
    (dims : Slice (alloc.vec.Vec (Usize × plan.measures.Wide)))
    (target : Slice (Usize × plan.measures.Wide))
    (small : ∀ w ∈ dims.val, ∀ p ∈ w.val, p.1.val < bound)
    (tgt : ∀ p ∈ target.val, p.1.val < bound)
    (cs : alloc.vec.Vec Usize) (i : Usize) (L : List Nat) (inv : CInvWithin bound L cs.val) :
    unit_columns_loop (plan.typing.Slot.Blanket _ host) dims target state cs i ⦃ r =>
      WorldEnded m live prior _root_.id
        (unit_columns_loop (Lemma_irPlanTypingSlot _) dims target () cs i)
        (r.1,(),r.2) ⦄ := by
  unfold unit_columns_loop
  rw [loop.eq_1]
  conv in (loop _ ((),cs,i)) => rw [loop.eq_1]
  dsimp only
  rw [unit_columns_loop.body,unit_columns_loop.body]
  by_cases lt : i < Slice.len dims
  case neg =>
    simp only [lt,ite_false,extend_columns,Std.bind_assoc]
    refine spec_bind (b.extend here paid target tgt cs 0#usize L inv) ?_
    rintro ⟨r,out,mid⟩ ⟨xs,ax,result⟩
    dsimp only at result ⊢
    rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
    · rw [same]
      cases r <;> simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok] <;> exact .granted ax active pass rfl
    · simp only [id,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid ax stop rfl
  have hi : i.val < dims.val.length := by scalar_tac
  have hn : dims.val.length ≤ Usize.max := dims.property
  obtain ⟨w,pick⟩ : ∃ w, dims.val[i.val]? = some w := ⟨_,List.getElem?_eq_getElem hi⟩
  have terms : ∀ p ∈ w.deref.val, p.1.val < bound := by
    rw [deref_val]
    exact small w (List.mem_of_getElem? pick)
  simp only [lt,ite_true,slice_at i pick,bind_ok,extend_columns,Std.bind_assoc]
  refine spec_bind (b.extend here paid w.deref terms cs 0#usize L inv) ?_
  rintro ⟨r,out,mid⟩ ⟨xs,ax,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [id,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid ax stop rfl
  obtain ⟨⟨res,cols,⟨⟩⟩,call,eq,next⟩ := spec_imp_exists
    (cols_inner_spec (by have := b.room; omega) w.deref terms cs 0#usize (by simp) L inv)
  dsimp only at eq next
  subst res
  rw [same] at call
  cases ok_injective call
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
  have hj : j.val = i.val + 1 := by simpa using step
  simp only [same,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,inc]
  refine spec_mono (b.collect active pass dims target small tgt out j _ next) ?_
  exact fun _ h => WorldEnded.prepend h ax paid
termination_by dims.val.length - i.val
decreasing_by omega

end Lemma.Ir.Execution
