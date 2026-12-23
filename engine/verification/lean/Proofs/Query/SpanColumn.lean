module
public import Proofs.Query.SpanPivots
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
include physical native fresh headers pivots

theorem span_column {state : M} {prior : List Event} (here : live state prior)
    (paid : Passed m prior) {RR : Slice (alloc.vec.Vec Integer)} {DD : alloc.vec.Vec eval.query.hnf.Pivot}
    {width c : Usize} {R : List (List Int)} {D : List Hnf.Pivot} {n : Nat}
    (hR : RowsRep RR.val R) (hD : List.Forall₂ PivotRep DD.val D)
    (hRl : ∀ r ∈ R, r.length = width.val) (hDl : ∀ P ∈ D, P.row.length = width.val)
    (short : D.length ≤ c.val) (lt : c.val < width.val)
    (bits : columnsBits width.val c.val D R ≤ n) (room : 2 * n ≤ stepRoom)
    (fit : width.val * stride.val < 2 ^ (m.bits - 1))
    (rows : RR.val.length * header.val < 2 ^ (m.bits - 1))
    (basis : width.val * pivot.val < 2 ^ (m.bits - 1)) :
    reduce_column (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) state RR DD c width ⦃ r =>
      WorldEnded m live prior _root_.id
        (reduce_column (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
          (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () RR DD c width)
        (r.1,(),r.2) ⦄ := by
  obtain ⟨left,right,-⟩ := columnsBits_lt lt bits
  obtain ⟨⟨acc,others⟩,call,ha,_,len,-⟩ := span_result (gather_spec RR c width hR hRl lt)
    (gather_size hR hRl lt right) room
  unfold reduce_column
  refine WorldEnded.stage paid (span_gather physical native here paid fresh headers hR hRl lt
    right room fit rows) call (by
      intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  set g := Hnf.gather width.val c.val (Hnf.zeros width.val) [] R
  change RowRep acc.val g.1 at ha
  change g.1.length = width.val at len
  obtain ⟨y,hy,hyv⟩ := rowRep_get ha (i := c.val) (by omega)
  obtain ⟨zero,check,test⟩ := spec_imp_exists (QueryHnf.is_zero_spec hyv)
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,vec_index_ok hy,check]
  by_cases hz : zero = true
  · simp only [hz,↓reduceIte,spec_ok]
    exact .unchanged active pass
  have nz : entry g.1 c.val ≠ 0 := fun h => hz (test.mpr h)
  obtain ⟨neg,sign,negative⟩ := spec_imp_exists (is_negative_spec hyv)
  simp only [hz,Bool.false_eq_true,↓reduceIte,sign,bind_ok]
  have size : rowBits g.1 ≤ n := gather_bits _ _ _ _ _ right
  have finish {t : M} {xs : List Event} (atRow : live t xs) (granted : Passed m xs)
      {row : alloc.vec.Vec Integer} (hrow : RowRep row.val (pivotRow width.val c.val g.1)) :
      ∃ old next, reduced_above (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
        (Lemma_irPlanPremisesTableBuffer _) () DD.deref row.deref c width = ok (.Ok old,()) ∧
        alloc.vec.Vec.push old ({column := c,row := row} : eval.query.hnf.Pivot) = ok next ∧
        reduced_above (plan.premises.TableBuffer.Blanket _ host)
          (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
          t DD.deref row.deref c width ⦃ r =>
          WorldEnded m live xs _root_.id (ok (.Ok old,())) (r.1,(),r.2) ⦄ := by
    have length : (pivotRow width.val c.val g.1).length = width.val := by
      unfold pivotRow; split
      · exact negated_length _ _
      · exact len
    have nonzero : entry (pivotRow width.val c.val g.1) c.val ≠ 0 := by
      unfold pivotRow; split
      · rw [Hnf.negated,entry_map_range]
        simp [lt,nz]
      · exact nz
    have dd : List.Forall₂ PivotRep DD.deref.val D := by simpa using hD
    have rr : RowRep row.deref.val (pivotRow width.val c.val g.1) := by simpa using hrow
    have bound : D.length < Usize.max := by have := width.hBounds; scalar_tac
    obtain ⟨old,reduce,hold⟩ := span_result
      (reduced_above_spec _ _ c width dd rr length hDl lt nonzero bound)
      (reduced_above_size dd rr length hDl lt nonzero left (pivotRow_bits size)) room
    have small : old.val.length < Usize.max := by
      have := hold.length_eq
      simp only [reducedAbove,List.length_map] at this
      omega
    obtain ⟨next,push,-⟩ := gv_push_ok old ({column := c,row := row} : eval.query.hnf.Pivot) small
    refine ⟨old,next,reduce,push,?_⟩
    rw [← reduce]
    exact span_pivots physical native atRow granted fresh dd rr length hDl lt nonzero left
      (pivotRow_bits size) room fit pivots (by rw [dd.length_eq]; exact bound)
      (by rw [dd.length_eq]; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) basis)
  split_ifs with h
  · have ar : RowRep acc.deref.val g.1 := by simpa using ha
    obtain ⟨⟨r,⟨⟩⟩,negate,row,eq,hrow⟩ := spec_imp_exists (negated_spec _ width ar len.ge)
    dsimp only at eq
    subst r
    refine WorldEnded.stage pass (span_negated physical native active pass fresh ar
      (by omega) width len.ge fit) negate (by intros; simp only [uncurry,bind_ok,WorldId.from_err]) ?_
    intro next history' live' passed
    simp only [negate,uncurry,bind_ok]
    rw [← show pivotRow width.val c.val g.1 = Hnf.negated width.val g.1 from
      ite_eq_left (negative.mp h)] at hrow
    obtain ⟨old,out,reduce,push,checked⟩ := finish live' passed hrow
    refine WorldEnded.stage passed checked rfl (by intros; simp only [uncurry,bind_ok,WorldId.from_err]) ?_
    intro final finalHistory liveFinal paidFinal
    simp only [reduce,uncurry,bind_ok,push,spec_ok]
    exact .unchanged liveFinal paidFinal
  · have hrow : RowRep acc.val (pivotRow width.val c.val g.1) := by
      rw [pivotRow,ite_eq_right (fun hneg => h (negative.mpr hneg))]
      exact ha
    obtain ⟨old,out,reduce,push,checked⟩ := finish active pass hrow
    refine WorldEnded.stage pass checked rfl (by intros; simp only [uncurry,bind_ok,WorldId.from_err]) ?_
    intro final finalHistory liveFinal paidFinal
    simp only [reduce,uncurry,bind_ok,push,spec_ok]
    exact .unchanged liveFinal paidFinal

end Lemma.Ir.Execution
