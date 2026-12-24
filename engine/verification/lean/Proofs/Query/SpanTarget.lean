module
public import Proofs.Query.SpanMatrix
import all Proofs.Query.SpanMatrix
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

theorem span_target {state : M} {prior : List Event} (here : live state prior)
    (paid : Passed m prior) {Y : alloc.vec.Vec Integer} {p : eval.query.hnf.Pivot}
    {P : Hnf.Pivot} {zm : List Int} {width : Usize} {n : Nat}
    (hP : PivotRep p P) (hPc : P.column < width.val) (hP0 : entry P.row P.column ≠ 0)
    (hPl : P.row.length = width.val) (hz : RowRep Y.val zm) (hzl : zm.length = width.val)
    (left : rowBits zm ≤ n) (right : rowBits P.row ≤ n) (room : 2 * n ≤ stepRoom)
    (fit : width.val * stride.val < 2 ^ (m.bits - 1)) :
    ∃ r, reduce_target (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      () Y p width = ok (.Ok r,()) ∧
      reduce_target (plan.premises.TableBuffer.Blanket _ host)
        (plan.premises.TableBuffer.Blanket _ host) state Y p width ⦃ out =>
          WorldEnded m live prior _root_.id (ok (.Ok r,())) (out.1,(),out.2) ⦄ := by
  unfold reduce_target
  obtain ⟨hpc,hpr⟩ := hP
  obtain ⟨x,hx,hxv⟩ := rowRep_get hz (i := P.column) (by omega)
  rw [← hpc] at hx
  obtain ⟨w,hw,hwv⟩ := rowRep_get hpr (i := P.column) (by omega)
  rw [← hpc] at hw
  have ex := entry_bits left P.column
  have ew := entry_bits right P.column
  obtain ⟨d,div,hd⟩ := span_result (try_divide_spec hxv hwv hP0)
    (divide_size hxv hwv hP0 ex ew) (by omega)
  obtain ⟨b,hb,_⟩ := spec_imp_exists (QueryHnf.is_zero_spec hd.2)
  simp only [vec_index_ok hx,vec_index_ok hw,bind_ok,div,uncurry,core.result.Result.Insts.CoreOpsTry.branch,hb]
  have pay := span_divide physical native here paid hxv hwv hP0
    ((limbs_le hxv ex).trans (by omega)) ((limbs_le hwv ew).trans (by omega))
  cases b with
  | false =>
    refine ⟨(Y,false),rfl,?_⟩
    refine WorldEnded.stage paid pay div (by intros; simp only [uncurry,bind_ok,
      WorldId.from_err]) ?_
    intro mid history active pass
    simp only [uncurry,bind_ok,hb,
      Bool.false_eq_true,↓reduceIte,spec_ok]
    exact .unchanged active pass
  | true =>
    have aa : RowRep Y.deref.val zm := by simpa using hz
    have bb : RowRep p.row.deref.val P.row := by simpa using hpr
    obtain ⟨r,sub,_⟩ := span_result (minus_multiple_spec _ d.quotient _ width aa hd.1 bb hzl.ge hPl.ge)
      (minus_multiple_size aa hd.1 bb hzl.ge hPl.ge left (ediv_bits ex) right) room
    refine ⟨(r,true),?_,?_⟩
    · simp only [↓reduceIte,sub,uncurry,bind_ok]
    refine WorldEnded.stage paid pay div (by intros; simp only [uncurry,bind_ok,
      WorldId.from_err]) ?_
    intro mid history active pass
    simp only [uncurry,bind_ok,hb,↓reduceIte]
    refine WorldEnded.stage pass (span_minus physical native active pass fresh aa hd.1 bb left
      (ediv_bits ex) right room width hzl.ge hPl.ge fit) sub (by
        intros; simp only [uncurry,bind_ok,WorldId.from_err]) ?_
    intro last history' active' pass'
    simp only [uncurry,bind_ok,spec_ok]
    exact .unchanged active' pass'

end Lemma.Ir.Execution
