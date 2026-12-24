module
public import Proofs.Query.SpanTarget
import all Proofs.Query.SpanTarget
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
include physical native fresh

theorem span_reduction_loop {state : M} {prior : List Event} (here : live state prior)
    (paid : Passed m prior) {basis : Slice eval.query.hnf.Pivot} {width : Usize}
    {B : List Hnf.Pivot} {n : Nat} (hB : List.Forall₂ PivotRep basis.val B)
    (hBp : BasisOk width.val B) (room : 2 * n ≤ stepRoom)
    (fit : width.val * stride.val < 2 ^ (m.bits - 1))
    (Y : alloc.vec.Vec Integer) (d : Bool) (k : Usize)
    (valid : d = true → ∃ z, RowRep Y.val z ∧ z.length = width.val ∧
      reducesBits width.val (B.drop k.val) z ≤ n) :
    try_reduces_loop (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) state basis width Y d k ⦃ r =>
      WorldEnded m live prior _root_.id
        (try_reduces_loop (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
          () basis width Y d k) (r.1,(),r.2) ⦄ := by
  unfold try_reduces_loop
  rw [loop.eq_1]
  conv in (loop _ ((),Y,d,k)) => rw [loop.eq_1]
  dsimp only
  rw [try_reduces_loop.body,try_reduces_loop.body]
  cases d with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,bind_ok,spec_ok]
    exact .unchanged here paid
  | true =>
  obtain ⟨z,hz,hzl,bits⟩ := valid rfl
  simp only [↓reduceIte]
  split_ifs with lt
  swap
  · obtain ⟨b,hb,_⟩ := spec_imp_exists (reduces_zero_loop_spec width Y hz hzl)
    simp only [hb,bind_ok,spec_ok]
    exact .unchanged here paid
  have iv : k.val < basis.val.length := by scalar_tac
  have il : k.val < B.length := by rwa [← hB.length_eq]
  have hp : PivotRep basis.val[k.val] B[k.val] := (List.forall₂_iff_get.mp hB).2 k.val iv il
  obtain ⟨pc,p0,pl⟩ := hBp _ (List.getElem_mem il)
  rw [List.drop_eq_getElem_cons il,reducesBits] at bits
  obtain ⟨⟨next,b⟩,call,run⟩ := span_target physical native fresh here paid hp pc p0 pl hz hzl
    (by omega) (by omega) room fit
  have spec := reduce_target_spec hp pc p0 pl hz hzl
  rw [call,spec_ok] at spec
  simp only [slice_index_ok (v := basis) (u := k) (List.getElem?_eq_getElem iv),bind_ok,Std.bind_assoc]
  refine WorldEnded.stage paid run rfl (by
    intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  obtain ⟨j,add,eq⟩ := usize_add_ok (x := k) (y := 1#usize) (by scalar_tac)
  have succ : j.val = k.val + 1 := by simpa using eq
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,add]
  refine span_reduction_loop active pass hB hBp room fit next b j ?_
  intro yes
  exact ⟨_,spec.2 yes,minusMultiple_length _ _ _ _,by rw [succ]; omega⟩
termination_by basis.val.length - k.val
decreasing_by omega

theorem span_reduces {state : M} {prior : List Event} (here : live state prior)
    (paid : Passed m prior) {basis : Slice eval.query.hnf.Pivot} {x : Slice Integer}
    {width : Usize} {B : List Hnf.Pivot} {xm : List Int} {n : Nat}
    (hB : List.Forall₂ PivotRep basis.val B) (hBp : BasisOk width.val B)
    (hx : RowRep x.val xm) (hxl : xm.length = width.val)
    (bits : reducesBits width.val B (Hnf.copied width.val xm) ≤ n) (room : 2 * n ≤ stepRoom)
    (fit : width.val * stride.val < 2 ^ (m.bits - 1)) :
    try_reduces (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) state basis x width ⦃ r =>
      WorldEnded m live prior _root_.id
        (try_reduces (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
          () basis x width) (r.1,(),r.2) ⦄ := by
  unfold try_reduces
  have size : rowBits xm ≤ stepRoom := by
    rw [copied_eq hxl] at bits
    cases B <;> rw [reducesBits] at bits <;> omega
  obtain ⟨⟨r,⟨⟩⟩,hy,y,eq,hyv⟩ := spec_imp_exists (copied_spec x width hx hxl.ge)
  dsimp only at eq
  subst r
  simp only [check_width_spec x width (by rw [rowRep_length hx,hxl]),bind_ok]
  refine WorldEnded.stage paid (span_copied physical native here paid fresh hx size width hxl.ge fit)
    hy (by intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [hy,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  exact span_reduction_loop physical native fresh active pass hB hBp room fit y true 0#usize
    fun _ => ⟨_,hyv,copied_length _ _,by simpa using bits⟩

end Lemma.Ir.Execution
