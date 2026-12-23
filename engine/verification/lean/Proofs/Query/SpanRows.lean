module
public import Proofs.Query.SpanDivision

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open eval.query.hnf QueryHnf plan.occurrences.Direct.Insts Lemma.Size

variable {M : Type} {host : eval.storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {stride : Usize}
    (physical : FreshHost U32 host m live 4#usize)
    (native : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)

include native here paid

theorem span_zeros (fresh : FreshHost Integer host m live stride)
    (width : Usize) (fit : width.val * stride.val < 2 ^ (m.bits - 1)) :
    eval.query.hnf.zeros (plan.premises.TableBuffer.Blanket _ host) state width ⦃ r =>
      WorldEnded m live prior _root_.id
        (eval.query.hnf.zeros (Lemma_irPlanPremisesTableBuffer _) () width) (r.1,(),r.2) ⦄ := by
  unfold eval.query.hnf.zeros
  refine WorldEnded.stage paid (WorldEnded.reserve_row fresh native here paid width fit) rfl (by
    intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  obtain ⟨o,call,-⟩ := spec_imp_exists (zeros_loop_spec width (alloc.vec.Vec.new _) 0#usize
    (by simp) (by simp [RowRep,alloc.vec.Vec.new]))
  simp only [Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,call,spec_ok]
  exact .unchanged active pass

include physical

omit here paid in
theorem span_copied_loop {state : M} {prior : List Event}
    (here : live state prior) (paid : Passed m prior) {a : Slice Integer} {ra : List Int} (ha : RowRep a.val ra)
    (bits : Hnf.rowBits ra ≤ stepRoom) (width : Usize) (hw : width.val ≤ ra.length)
    (out : alloc.vec.Vec Integer) (i : Usize) (count : out.val.length = i.val) :
    copied_loop (plan.premises.TableBuffer.Blanket _ host) state a width out i ⦃ r =>
      WorldEnded m live prior _root_.id
        (copied_loop (Lemma_irPlanPremisesTableBuffer _) () a width out i) (r.1,(),r.2) ⦄ := by
  unfold copied_loop
  rw [loop.eq_1]
  conv in (loop _ ((),out,i)) => rw [loop.eq_1]
  dsimp only
  rw [copied_loop.body,copied_loop.body]
  by_cases lt : i < width
  case neg =>
    simp only [lt,ite_false,bind_ok,spec_ok]
    exact .unchanged here paid
  have hi : i.val < width.val := lt
  obtain ⟨x,hx,hxv⟩ := rowRep_get ha (i := i.val) (by omega)
  have short := limbs_le hxv (entry_bits bits i.val)
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
  have hj : j.val = i.val + 1 := by simpa using step
  simp only [lt,ite_true,slice_index_ok hx,bind_ok,Std.bind_assoc]
  have copy : LimbCall (fun slot s => math.naturals.try_copy slot s x.magnitude.limbs.deref)
      x.magnitude (freshEvents x.magnitude.limbs.val.length 4) := copy_checked x.magnitude
  refine WorldEnded.stage paid (WorldEnded.limbs copy physical native here paid
    (.copy (by omega))) copy.direct (by
    intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  obtain ⟨next,push,v⟩ := gv_push_ok out x (by rw [count]; scalar_tac)
  simp only [copy.direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,push,inc]
  exact span_copied_loop active pass ha bits width hw next j (by simp [v,hj,count])
termination_by width.val - i.val
decreasing_by omega

theorem span_copied (fresh : FreshHost Integer host m live stride)
    {a : Slice Integer} {ra : List Int} (ha : RowRep a.val ra)
    (bits : Hnf.rowBits ra ≤ stepRoom) (width : Usize) (hw : width.val ≤ ra.length)
    (fit : width.val * stride.val < 2 ^ (m.bits - 1)) :
    eval.query.hnf.copied (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) state a width ⦃ r =>
      WorldEnded m live prior _root_.id
        (eval.query.hnf.copied (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
          () a width) (r.1,(),r.2) ⦄ := by
  unfold eval.query.hnf.copied
  refine WorldEnded.stage paid (WorldEnded.reserve_row fresh native here paid width fit) rfl (by
    intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  exact span_copied_loop physical native active pass ha bits width hw _ _ (by simp [alloc.vec.Vec.new])

omit here paid in
theorem span_negated_loop {state : M} {prior : List Event}
    (here : live state prior) (paid : Passed m prior) {a : Slice Integer} {ra : List Int} (ha : RowRep a.val ra)
    (bits : Hnf.rowBits ra ≤ stepRoom) (width : Usize) (hw : width.val ≤ ra.length)
    (out : alloc.vec.Vec Integer) (i : Usize) (count : out.val.length = i.val) :
    negated_loop (plan.premises.TableBuffer.Blanket _ host) state a width out i ⦃ r =>
      WorldEnded m live prior _root_.id
        (negated_loop (Lemma_irPlanPremisesTableBuffer _) () a width out i) (r.1,(),r.2) ⦄ := by
  unfold negated_loop
  rw [loop.eq_1]
  conv in (loop _ ((),out,i)) => rw [loop.eq_1]
  dsimp only
  rw [negated_loop.body,negated_loop.body]
  by_cases lt : i < width
  case neg =>
    simp only [lt,ite_false,bind_ok,spec_ok]
    exact .unchanged here paid
  have hi : i.val < width.val := lt
  obtain ⟨x,hx,hxv⟩ := rowRep_get ha (i := i.val) (by omega)
  have short := limbs_le hxv (entry_bits bits i.val)
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
  have hj : j.val = i.val + 1 := by simpa using step
  simp only [lt,ite_true,slice_index_ok hx,bind_ok,Std.bind_assoc]
  obtain ⟨⟨res,⟨⟩⟩,call,n,eq,-⟩ := spec_imp_exists (try_negate_spec hxv)
  dsimp only at eq
  subst res
  refine WorldEnded.stage paid (span_negate physical native here paid hxv short) call (by
    intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  obtain ⟨next,push,v⟩ := gv_push_ok out n (by rw [count]; scalar_tac)
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,push,inc]
  exact span_negated_loop active pass ha bits width hw next j (by simp [v,hj,count])
termination_by width.val - i.val
decreasing_by omega

theorem span_negated (fresh : FreshHost Integer host m live stride)
    {a : Slice Integer} {ra : List Int} (ha : RowRep a.val ra)
    (bits : Hnf.rowBits ra ≤ stepRoom) (width : Usize) (hw : width.val ≤ ra.length)
    (fit : width.val * stride.val < 2 ^ (m.bits - 1)) :
    eval.query.hnf.negated (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) state a width ⦃ r =>
      WorldEnded m live prior _root_.id
        (eval.query.hnf.negated (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
          () a width) (r.1,(),r.2) ⦄ := by
  unfold eval.query.hnf.negated
  refine WorldEnded.stage paid (WorldEnded.reserve_row fresh native here paid width fit) rfl (by
    intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  exact span_negated_loop physical native active pass ha bits width hw _ _ (by simp [alloc.vec.Vec.new])

end Lemma.Ir.Execution
