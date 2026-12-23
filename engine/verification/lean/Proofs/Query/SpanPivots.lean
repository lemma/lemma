module
public import Proofs.Query.SpanGather
import all Proofs.Query.SpanDifference

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open eval.query.hnf QueryHnf plan.occurrences.Direct.Insts Lemma.Size

variable {M : Type} {host : eval.storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {stride : Usize}
    (physical : FreshHost U32 host m live 4#usize)
    (native : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)


open Hnf
variable (fresh : FreshHost Integer host m live stride)
include physical native fresh

theorem span_pivot {state : M} {prior : List Event} (here : live state prior)
    (paid : Passed m prior) {p : eval.query.hnf.Pivot} {P : Hnf.Pivot}
    {row : Slice Integer} {column width : Usize} {rr : List Int} {n : Nat}
    (hP : PivotRep p P) (hPl : P.row.length = width.val)
    (hr : RowRep row.val rr) (hrl : rr.length = width.val)
    (hc : column.val < width.val) (nz : entry rr column.val ≠ 0)
    (left : rowBits P.row ≤ n) (right : rowBits rr ≤ n) (room : 2 * n ≤ stepRoom)
    (fit : width.val * stride.val < 2 ^ (m.bits - 1)) :
    ∃ r, reduce_pivot (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      () p row column width = ok (.Ok r,()) ∧
      reduce_pivot (plan.premises.TableBuffer.Blanket _ host)
        (plan.premises.TableBuffer.Blanket _ host) state p row column width ⦃ out =>
        WorldEnded m live prior _root_.id (ok (.Ok r,())) (out.1,(),out.2) ⦄ := by
  obtain ⟨x,hx,hxv⟩ := rowRep_get hP.2 (i := column.val) (by omega)
  obtain ⟨y,hy,hyv⟩ := rowRep_get hr (i := column.val) (by omega)
  have ex := entry_bits left column.val
  have ey := entry_bits right column.val
  obtain ⟨d,div,hd⟩ := span_result (try_divide_spec hxv hyv nz)
    (divide_size hxv hyv nz ex ey) (by omega)
  have aa : RowRep p.row.deref.val P.row := by simpa using hP.2
  obtain ⟨r,sub,-⟩ := span_result (minus_multiple_spec _ d.quotient _ width aa hd.1 hr hPl.ge hrl.ge)
    (minus_multiple_size aa hd.1 hr hPl.ge hrl.ge left (ediv_bits ex) right) room
  unfold reduce_pivot
  simp only [vec_index_ok hx,slice_index_ok hy,bind_ok]
  refine ⟨⟨p.column,r⟩,by simp only [div,sub,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch],?_⟩
  refine WorldEnded.stage paid (span_divide physical native here paid hxv hyv nz
    ((limbs_le hxv ex).trans (by omega)) ((limbs_le hyv ey).trans (by omega))) div (by
      intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  refine WorldEnded.stage pass (span_minus physical native active pass fresh aa hd.1 hr left
    (ediv_bits ex) right room width hPl.ge hrl.ge fit) sub (by
      intros; simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro next history' live' passed
  simp only [uncurry,bind_ok,spec_ok]
  exact .unchanged live' passed

variable {done : Slice eval.query.hnf.Pivot} {D : List Hnf.Pivot}
    {row : Slice Integer} {column width : Usize} {rr : List Int} {n : Nat}
    (hD : List.Forall₂ PivotRep done.val D) (hr : RowRep row.val rr) (hrl : rr.length = width.val)
    (hDl : ∀ P ∈ D, P.row.length = width.val)
    (hc : column.val < width.val) (nz : entry rr column.val ≠ 0)
    (left : pivotBits D ≤ n) (right : rowBits rr ≤ n) (room : 2 * n ≤ stepRoom)
    (fit : width.val * stride.val < 2 ^ (m.bits - 1))

include hD hr hrl hDl hc nz left right room fit

theorem span_pivots_loop {state : M} {prior : List Event} (here : live state prior)
    (paid : Passed m prior) (out : alloc.vec.Vec eval.query.hnf.Pivot)
    (i : Usize) (count : out.val.length = i.val) :
    reduced_above_loop (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) state done row column width out i ⦃ r =>
      WorldEnded m live prior _root_.id
        (reduced_above_loop (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
          () done row column width out i) (r.1,(),r.2) ⦄ := by
  unfold reduced_above_loop
  rw [loop.eq_1]
  conv in (loop _ ((),out,i)) => rw [loop.eq_1]
  dsimp only
  rw [reduced_above_loop.body,reduced_above_loop.body]
  by_cases lt : i < Slice.len done
  case neg =>
    simp only [lt,ite_false,bind_ok,spec_ok]
    exact .unchanged here paid
  have hi : i.val < done.val.length := by scalar_tac
  have hj : i.val < D.length := by rwa [← hD.length_eq]
  have hv : PivotRep done.val[i.val] D[i.val] := (List.forall₂_iff_get.mp hD).2 i.val hi hj
  have mem := List.getElem_mem hj
  obtain ⟨r,call,checked⟩ := span_pivot physical native fresh here paid hv (hDl _ mem)
    hr hrl hc nz (pivotBits_le.mp left _ mem) right room fit
  have hn := done.property
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
  have hj' : j.val = i.val + 1 := by simpa using step
  simp only [lt,ite_true,slice_index_ok (x := done.val[i.val]) (List.getElem?_eq_getElem hi),
    bind_ok,Std.bind_assoc]
  refine WorldEnded.stage paid checked rfl (by
    intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  obtain ⟨next,push,v⟩ := gv_push_ok out r (by omega)
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,push,inc]
  exact span_pivots_loop active pass next j (by simp [v,hj',count])
termination_by done.val.length - i.val
decreasing_by omega

include here paid

theorem span_pivots {header : Usize} (pivots : FreshHost eval.query.hnf.Pivot host m live header)
    (more : done.val.length < Usize.max)
    (bytes : (done.val.length + 1) * header.val < 2 ^ (m.bits - 1)) :
    reduced_above (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      state done row column width ⦃ r =>
      WorldEnded m live prior _root_.id
        (reduced_above (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
          (Lemma_irPlanPremisesTableBuffer _) () done row column width) (r.1,(),r.2) ⦄ := by
  obtain ⟨k,inc,step⟩ := usize_add_ok (x := Slice.len done) (y := 1#usize) (by simp; omega)
  have hk : k.val = done.val.length + 1 := by simpa using step
  simp only [reduced_above,inc,bind_ok]
  refine WorldEnded.stage paid (WorldEnded.reserve_row pivots native here paid k
    (by rwa [hk])) rfl (by
      intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro next history' live' paid'
  simp only [Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  exact span_pivots_loop physical native fresh hD hr hrl hDl hc nz left right room fit live' paid' _ _
    (by simp [alloc.vec.Vec.new])

end Lemma.Ir.Execution
