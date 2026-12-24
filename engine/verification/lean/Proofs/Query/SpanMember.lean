module
public import Proofs.Query.SpanReduce
import all Proofs.Query.SpanReduce
import all Proofs.Query.SpanRows
import all Proofs.Query.SpanMatrix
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

/-- All reservations of the unit-span decision, from the private matrix
through the last divisibility check, extend the caller's history. -/
theorem span_member {state : M} {prior : List Event} (here : live state prior)
    (paid : Passed m prior) {vectors : Slice (alloc.vec.Vec Integer)} {x : Slice Integer}
    {V : List (List Int)} {xm : List Int}
    (hV : RowsRep vectors.val V) (hx : RowRep x.val xm)
    (hVl : ∀ r ∈ V, r.length = xm.length) (room : 2 * memberBits V xm ≤ stepRoom)
    (fit : xm.length * stride.val < 2 ^ (m.bits - 1))
    (rows : V.length * header.val < 2 ^ (m.bits - 1))
    (basis : xm.length * pivot.val < 2 ^ (m.bits - 1)) :
    try_member (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) state vectors x ⦃ r =>
      WorldEnded m live prior _root_.id
        (try_member (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
          (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () vectors x)
        (r.1,(),r.2) ⦄ := by
  unfold try_member
  dsimp only
  have hw : (Slice.len x).val = xm.length := by simp [rowRep_length hx]
  have b1 : columnsBits (Slice.len x).val 0 [] V ≤ memberBits V xm := by
    rw [hw]; exact le_max_left _ _
  have b2 : reducesBits (Slice.len x).val (Hnf.hnf xm.length V)
      (Hnf.copied (Slice.len x).val xm) ≤ memberBits V xm := by
    rw [hw]; exact le_max_right _ _
  have hVl' : ∀ r ∈ V, r.length = (Slice.len x).val := by rw [hw]; exact hVl
  obtain ⟨v,call,hvP,hvl⟩ := span_result (try_hnf_spec vectors (Slice.len x) hV hVl')
    (hnf_size hV hVl' b1) room
  refine WorldEnded.stage paid (span_hnf physical native fresh headers pivots here paid hV hVl'
    b1 room (by rwa [hw]) rows (by rwa [hw])) call (by
    intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rw [hw] at hvP hvl
  obtain ⟨-,hp⟩ := hnf_echelon xm.length V
  exact span_reduces physical native fresh active pass (by simpa using hvP) (by
    rw [hw]
    exact fun P hP => ⟨(hp P hP).1,ne_of_gt (hp P hP).2.1,hvl P hP⟩) hx hw.symm b2 room (by rwa [hw])

end Lemma.Ir.Execution
