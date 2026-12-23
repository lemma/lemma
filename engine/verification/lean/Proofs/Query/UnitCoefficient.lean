module
public import Proofs.Query.UnitDimensions
public import Proofs.Plan.MeasuresWide1

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.graph RoomUnit Meas QueryHnf
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {layout : InferenceLayout} {state : M} {prior : List Event}

theorem coefficient_copy (physical : ObservedHost host m live layout)
    (native : layout.Native) (here : live state prior) (paid : Passed m prior)
    (a : math.naturals.Natural) (wf : Natural.Wf a) (small : Small (Natural.value a)) :
    math.naturals.try_copy (plan.premises.TableBuffer.Blanket _ host) state a.limbs.deref ⦃ r =>
      WorldEnded m live prior _root_.id (ok (.Ok a,())) (r.1,(),r.2) ⦄ := by
  have copied : LimbCall (fun slot s => math.naturals.try_copy slot s a.limbs.deref) a
      (limbEvents a.limbs.val.length a.limbs.val.length) := by
    simp only [limbEvents,ite_true,List.append_nil]
    exact copy_checked a
  exact WorldEnded.measure_read (from_limbs copied (Nat.le_refl _) (by
    have := wide_len_le wf small
    omega)) physical native here paid

/-- Only the matching coordinate copies the coefficient. Missing
coordinates leave the initial zero and the allocation history intact. -/
theorem coefficient_loop (physical : ObservedHost host m live layout)
    (native : layout.Native) {state : M} {prior : List Event}
    (here : live state prior) (paid : Passed m prior)
    (dim : Slice (Usize × plan.measures.Wide)) (col : Usize)
    (small : ∀ p ∈ dim.val, Natural.Wf p.2.magnitude ∧ Small (Natural.value p.2.magnitude))
    (x : eval.query.hnf.Integer) (i : Usize) :
    column_value_loop (plan.premises.TableBuffer.Blanket _ host) dim col state x i ⦃ r =>
      WorldEnded m live prior _root_.id
        (column_value_loop (Lemma_irPlanPremisesTableBuffer _) dim col () x i)
        (r.1,(),r.2) ⦄ := by
  unfold column_value_loop
  rw [loop.eq_1]
  conv in (loop _ ((),x,i)) => rw [loop.eq_1]
  dsimp only
  rw [column_value_loop.body,column_value_loop.body]
  by_cases lt : i < Slice.len dim
  case neg =>
    simp only [lt,ite_false,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hi : i.val < dim.val.length := by scalar_tac
  have hn : dim.val.length ≤ Usize.max := dim.property
  obtain ⟨⟨a,w⟩,atRow⟩ : ∃ t, dim.val[i.val]? = some t :=
    ⟨_,List.getElem?_eq_getElem hi⟩
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
  have hj : j.val = i.val + 1 := by simpa using step
  simp only [lt,ite_true,slice_at i atRow,bind_ok,uncurry_apply_pair]
  by_cases matchCol : a = col
  case neg =>
    simp only [matchCol,ite_false,inc,bind_ok]
    exact coefficient_loop physical native here paid dim col small x j
  obtain ⟨wf,room⟩ := small (a,w) (List.mem_of_getElem? atRow)
  simp only [matchCol,ite_true,Std.bind_assoc]
  refine spec_bind (coefficient_copy physical native here paid w.magnitude wf room) ?_
  rintro ⟨r,mid⟩ ⟨writes,ax,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,id,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
    exact WorldEnded.stopped paid ax stop rfl
  cases ok_injective same
  obtain ⟨y,call,-⟩ := spec_imp_exists (signed_spec w.negative wf)
  have copy := LimbCall.direct (copy_checked w.magnitude)
  simp only [copy,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    eval.query.hnf.from_sign_magnitude,call,inc]
  refine spec_mono (coefficient_loop physical native active pass dim col small y j) ?_
  exact fun _ h => WorldEnded.prepend h ax paid
termination_by dim.val.length - i.val
decreasing_by all_goals omega

end Lemma.Ir.Execution
