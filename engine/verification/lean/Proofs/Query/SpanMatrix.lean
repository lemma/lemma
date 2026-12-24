module
public import Proofs.Query.SpanColumns
import all Proofs.Query.SpanColumns
import all Proofs.Query.SpanRows
import all Proofs.Query.SpanGather
import all Proofs.Query.SpanPivots

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open eval.query.hnf QueryHnf plan.occurrences.Direct.Insts Lemma.Size

variable {M : Type} {host : eval.storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {stride : Usize}
    (physical : FreshHost U32 host m live 4#usize)
    (native : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)


open Hnf
variable {header pivot : Usize} (fresh : FreshHost Integer host m live stride)
    (headers : FreshHost (alloc.vec.Vec Integer) host m live header)
    (pivots : FreshHost eval.query.hnf.Pivot host m live pivot)
private theorem gathered_inputs {n col k : Nat} {a : List Int} {ys : List (List Int)}
    (bits : gatherBits n col a ys ≤ k) : ∀ r ∈ ys, rowBits r ≤ k := by
  induction ys generalizing a with
  | nil => simp
  | cons y ys ih =>
    rw [gatherBits, max_le_iff] at bits
    exact List.forall_mem_cons.mpr ⟨(euclidBits_le bits.1).2.1, ih bits.2⟩

include physical native fresh

theorem span_matrix_loop {state : M} {prior : List Event} (here : live state prior)
    (paid : Passed m prior) {vectors : Slice (alloc.vec.Vec Integer)} {width : Usize}
    {V : List (List Int)} (hV : RowsRep vectors.val V) (hVl : ∀ r ∈ V, r.length = width.val)
    (bits : ∀ r ∈ V, rowBits r ≤ stepRoom) (fit : width.val * stride.val < 2 ^ (m.bits - 1))
    (rest : alloc.vec.Vec (alloc.vec.Vec Integer)) (i : Usize) (count : rest.val.length = i.val) :
    copy_matrix_loop (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) state vectors width rest i ⦃ r =>
      WorldEnded m live prior _root_.id
        (copy_matrix_loop (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
          () vectors width rest i) (r.1,(),r.2) ⦄ := by
  unfold copy_matrix_loop
  rw [loop.eq_1]
  conv in (loop _ ((),rest,i)) => rw [loop.eq_1]
  dsimp only
  rw [copy_matrix_loop.body,copy_matrix_loop.body]
  split_ifs with lt
  swap
  · simp only [bind_ok,spec_ok]
    exact .unchanged here paid
  have iv : i.val < vectors.val.length := by scalar_tac
  have il : i.val < V.length := by rwa [← hV.length_eq]
  have hv : RowRep vectors.val[i.val].val V[i.val] := (List.forall₂_iff_get.mp hV).2 i.val iv il
  have len := hVl _ (List.getElem_mem il)
  have size := bits _ (List.getElem_mem il)
  have idx := slice_index_ok (v := vectors) (u := i) (x := vectors.val[i.val]) (List.getElem?_eq_getElem iv)
  have chk := check_width_spec (alloc.vec.Vec.deref vectors.val[i.val]) width (by
    rw [deref_val, rowRep_length hv]; exact len)
  have hr : RowRep (alloc.vec.Vec.deref vectors.val[i.val]).val V[i.val] := by simpa using hv
  obtain ⟨⟨r,⟨⟩⟩,call,row,eq,hrow⟩ := spec_imp_exists (copied_spec _ width hr len.ge)
  dsimp only at eq
  subst r
  simp only [idx,bind_ok,chk,Std.bind_assoc]
  refine WorldEnded.stage paid (span_copied physical native here paid fresh hr size width len.ge fit)
    call (by intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  have max := vectors.property
  obtain ⟨next,push,v⟩ := gv_push_ok rest row (by scalar_tac)
  obtain ⟨j,add,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by simpa using eq
  simp only [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,push,add]
  exact span_matrix_loop active pass hV hVl bits fit next j (by simp [v,count,succ])
termination_by vectors.val.length - i.val
decreasing_by omega

include headers pivots

theorem span_hnf {state : M} {prior : List Event} (here : live state prior)
    (paid : Passed m prior) {vectors : Slice (alloc.vec.Vec Integer)} {width : Usize}
    {V : List (List Int)} {n : Nat} (hV : RowsRep vectors.val V) (hVl : ∀ r ∈ V, r.length = width.val)
    (bits : columnsBits width.val 0 [] V ≤ n) (room : 2 * n ≤ stepRoom)
    (fit : width.val * stride.val < 2 ^ (m.bits - 1))
    (rows : V.length * header.val < 2 ^ (m.bits - 1))
    (basis : width.val * pivot.val < 2 ^ (m.bits - 1)) :
    try_hnf (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) state vectors width ⦃ r =>
      WorldEnded m live prior _root_.id
        (try_hnf (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
          (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () vectors width)
        (r.1,(),r.2) ⦄ := by
  have inputs : ∀ r ∈ V, rowBits r ≤ stepRoom := by
    intro r hr
    by_cases zero : width.val = 0
    · have nil := List.length_eq_zero_iff.mp ((hVl r hr).trans zero)
      simp [nil,rowBits]
    exact (gathered_inputs (columnsBits_lt (Nat.pos_of_ne_zero zero) bits).2.1 r hr).trans (by omega)
  have height : (Slice.len vectors).val * header.val < 2 ^ (m.bits - 1) := by
    simpa [Slice.len, hV.length_eq] using rows
  obtain ⟨⟨r,⟨⟩⟩,call,rest,eq,hrv⟩ := spec_imp_exists (hnf_copy_loop_spec vectors width hV hVl
    (alloc.vec.Vec.new _) 0#usize (by simp) (by simp [QueryHnf.RowsRep, alloc.vec.Vec.new]))
  dsimp only at eq
  subst r
  unfold try_hnf copy_matrix
  simp only [plan.premises.TableBuffer.Blanket, Std.bind_assoc]
  refine WorldEnded.stage paid (WorldEnded.reserve_row headers native here paid _ height) rfl (by
    intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [Lemma_irPlanPremisesTableBuffer, Lemma_irPlanPremisesTableBuffer.fresh,uncurry,
    bind_ok,core.result.Result.Insts.CoreOpsTry.branch,Std.bind_assoc]
  refine WorldEnded.stage pass (span_matrix_loop physical native fresh active pass hV hVl inputs fit
    (alloc.vec.Vec.new _) 0#usize (by simp [alloc.vec.Vec.new])) call (by
    intros; simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro next history' active' pass'
  simp only [call,uncurry,bind_ok]
  exact span_columns physical native fresh headers pivots active' pass' hrv (D := [])
    (by simp [alloc.vec.Vec.new]) hVl (by simp) (by simp) (by simpa using bits) room fit rows basis

end Lemma.Ir.Execution
