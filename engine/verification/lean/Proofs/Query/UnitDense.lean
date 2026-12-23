module
public import Proofs.Query.UnitCoefficient

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.graph RoomUnit Meas QueryHnf
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {layout : InferenceLayout} {state : M} {prior : List Event} {stride : Usize}

theorem WorldEnded.reserve_row {T : Type} (fresh : FreshHost T host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (count : Usize) (room : count.val * stride.val < 2 ^ (m.bits - 1)) :
    plan.premises.TableBuffer.Blanket.fresh T host state count ⦃ r =>
      WorldEnded m live prior _root_.id (ok (.Ok (alloc.vec.Vec.new T),())) (r.1,(),r.2) ⦄ := by
  obtain ⟨mid,status⟩ := supply_row fresh here paid width count (by rwa [← width])
  have fit : Addressable m.bits (freshEvents count.val stride.val) := by
    by_cases zero : count.val = 0 <;> simp [Addressable,freshEvents,zero,room]
  rcases status with ⟨start,active,pass⟩ | ⟨start,denied⟩
  · rw [start,spec_ok]
    exact .granted fit active pass rfl
  · rw [start,spec_ok]
    exact WorldEnded.stopped paid fit (reason := .Refused) denied rfl

def CoefficientsFit (dim : Slice (Usize × plan.measures.Wide)) : Prop :=
  (∀ p ∈ dim.val, Natural.Wf p.2.magnitude ∧ Small (Natural.value p.2.magnitude)) ∧
  (keysN dim.val).Nodup

theorem dense_loop_checked (physical : ObservedHost host m live layout)
    (native : layout.Native) {state : M} {prior : List Event}
    (here : live state prior) (paid : Passed m prior)
    (dim : Slice (Usize × plan.measures.Wide)) (columns : Slice Usize)
    (fit : CoefficientsFit dim) (row : alloc.vec.Vec eval.query.hnf.Integer) (i : Usize)
    (len : row.val.length = i.val) :
    dense_loop (plan.premises.TableBuffer.Blanket _ host) dim columns state row i ⦃ r =>
      WorldEnded m live prior _root_.id
        (dense_loop (Lemma_irPlanPremisesTableBuffer _) dim columns () row i)
        (r.1,(),r.2) ⦄ := by
  unfold dense_loop
  rw [loop.eq_1]
  conv in (loop _ ((),row,i)) => rw [loop.eq_1]
  dsimp only
  rw [dense_loop.body,dense_loop.body]
  by_cases lt : i < Slice.len columns
  case neg =>
    simp only [lt,ite_false,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hi : i.val < columns.val.length := by scalar_tac
  have hn : columns.val.length ≤ Usize.max := columns.property
  obtain ⟨col,pick⟩ : ∃ t, columns.val[i.val]? = some t :=
    ⟨_,List.getElem?_eq_getElem hi⟩
  obtain ⟨z,hz,hzv⟩ := spec_imp_exists QueryHnf.zero_spec
  simp only [lt,ite_true,slice_at i pick,bind_ok,column_value,hz,Std.bind_assoc]
  refine spec_bind (coefficient_loop physical native here paid dim col fit.1 z 0#usize) ?_
  rintro ⟨r,mid⟩ ⟨writes,ax,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,id,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
    exact WorldEnded.stopped paid ax stop rfl
  obtain ⟨⟨res,⟨⟩⟩,call,x,eq,-⟩ := spec_imp_exists (dense_inner_spec dim col
    (fun p h => (fit.1 p h).1) fit.2 z 0#usize (by simp) (by simpa [wval] using hzv))
  dsimp only at eq
  subst res
  rw [call] at same
  cases ok_injective same
  obtain ⟨next,push,grown⟩ := spec_imp_exists (alloc.vec.Vec.push_spec row x (by omega))
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
  have hj : j.val = i.val + 1 := by simpa using step
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,push,inc]
  refine spec_mono (dense_loop_checked physical native active pass dim columns fit next j ?_) ?_
  · simp [grown,len,hj]
  · exact fun _ h => WorldEnded.prepend h ax paid
termination_by columns.val.length - i.val
decreasing_by omega

theorem dense_checked (physical : ObservedHost host m live layout)
    (native : layout.Native) (fresh : FreshHost eval.query.hnf.Integer host m live stride)
    (here : live state prior) (paid : Passed m prior)
    (dim : Slice (Usize × plan.measures.Wide)) (columns : Slice Usize)
    (fit : CoefficientsFit dim) (room : columns.val.length * stride.val < 2 ^ (m.bits - 1)) :
    dense (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
        dim columns state ⦃ r =>
      WorldEnded m live prior _root_.id
        (dense (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) dim columns ())
        (r.1,(),r.2) ⦄ := by
  unfold dense
  refine spec_bind (WorldEnded.reserve_row fresh physical.width here paid columns.len (by simpa using room)) ?_
  rintro ⟨r,mid⟩ ⟨writes,ax,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,id,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
    exact WorldEnded.stopped paid ax stop rfl
  cases ok_injective same
  simp only [Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_mono (dense_loop_checked physical native active pass dim columns fit _ _ (by simp)) ?_
  exact fun _ h => WorldEnded.prepend h ax paid

end Lemma.Ir.Execution
