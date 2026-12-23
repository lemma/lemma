module
public import Proofs.Query.UnitDense
public import Proofs.Query.UnitColumns

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.graph RoomUnit Meas QueryHnf
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {layout : InferenceLayout} {stride : Usize}

theorem dense_rows_checked (physical : ObservedHost host m live layout)
    (native : layout.Native) (fresh : FreshHost eval.query.hnf.Integer host m live stride)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior)
    (dims : Slice (alloc.vec.Vec (Usize × plan.measures.Wide))) (columns : Slice Usize)
    (fit : ∀ w ∈ dims.val, CoefficientsFit w.deref)
    (room : columns.val.length * stride.val < 2 ^ (m.bits - 1))
    (rows : alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer)) (i : Usize)
    (len : rows.val.length = i.val) :
    dense_units_loop (UnitBuffer.Blanket host) dims columns state rows i ⦃ r =>
      WorldEnded m live prior _root_.id
        (dense_units_loop Lemma_irEvalQueryGraphUnitBuffer dims columns () rows i)
        (r.1,(),r.2) ⦄ := by
  unfold dense_units_loop
  rw [loop.eq_1]
  conv in (loop _ ((),rows,i)) => rw [loop.eq_1]
  dsimp only
  rw [dense_units_loop.body,dense_units_loop.body]
  by_cases lt : i < Slice.len dims
  case neg =>
    simp only [lt,ite_false,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hi : i.val < dims.val.length := by scalar_tac
  have hn : dims.val.length ≤ Usize.max := dims.property
  obtain ⟨w,pick⟩ : ∃ t, dims.val[i.val]? = some t :=
    ⟨_,List.getElem?_eq_getElem hi⟩
  have terms := fit w (List.mem_of_getElem? pick)
  simp only [lt,ite_true,slice_at i pick,bind_ok,Std.bind_assoc]
  refine spec_bind (dense_checked physical native fresh here paid w.deref columns terms room) ?_
  rintro ⟨r,mid⟩ ⟨writes,ax,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,id,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
    exact WorldEnded.stopped paid ax stop rfl
  obtain ⟨⟨res,⟨⟩⟩,call,x,eq,-⟩ := spec_imp_exists (dense_spec w.deref columns
    (fun p h => (terms.1 p h).1) terms.2)
  dsimp only at eq
  subst res
  rw [call] at same
  cases ok_injective same
  obtain ⟨next,push,grown⟩ := spec_imp_exists (alloc.vec.Vec.push_spec rows x (by omega))
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
  have hj : j.val = i.val + 1 := by simpa using step
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,push,inc]
  refine spec_mono (dense_rows_checked physical native fresh active pass dims columns fit room next j ?_) ?_
  · simp [grown,len,hj]
  · exact fun _ h => WorldEnded.prepend h ax paid
termination_by dims.val.length - i.val
decreasing_by omega

end Lemma.Ir.Execution
