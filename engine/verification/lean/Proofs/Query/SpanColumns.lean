module
public import Proofs.Query.SpanColumn
import all Proofs.Query.SpanColumn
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
private theorem gather_height (n i : Nat) (a : List Int) (xs ys : List (List Int)) :
    (Hnf.gather n i a xs ys).2.length = xs.length + ys.length := by
  induction ys generalizing a xs with
  | nil => simp [Hnf.gather]
  | cons y ys ih => rw [Hnf.gather]; rw [ih]; simp; omega

private theorem column_height (n i : Nat) (D : List Hnf.Pivot) (R : List (List Int)) :
    (Hnf.column n i D R).2.length = R.length := by
  unfold Hnf.column
  dsimp only
  split <;> simp [gather_height]

include physical native fresh headers pivots

theorem span_columns {state : M} {prior : List Event} (here : live state prior)
    (paid : Passed m prior) {RR : alloc.vec.Vec (alloc.vec.Vec Integer)} {DD : alloc.vec.Vec eval.query.hnf.Pivot}
    {width c : Usize} {R : List (List Int)} {D : List Hnf.Pivot} {n : Nat}
    (hR : RowsRep RR.val R) (hD : List.Forall₂ PivotRep DD.val D)
    (hRl : ∀ r ∈ R, r.length = width.val) (hDl : ∀ P ∈ D, P.row.length = width.val)
    (short : D.length ≤ c.val)
    (bits : columnsBits width.val c.val D R ≤ n) (room : 2 * n ≤ stepRoom)
    (fit : width.val * stride.val < 2 ^ (m.bits - 1))
    (rows : R.length * header.val < 2 ^ (m.bits - 1))
    (basis : width.val * pivot.val < 2 ^ (m.bits - 1)) :
    try_hnf_loop (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) state width RR DD c ⦃ r =>
      WorldEnded m live prior _root_.id
        (try_hnf_loop (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
          (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () width RR DD c)
        (r.1,(),r.2) ⦄ := by
  unfold try_hnf_loop
  rw [loop.eq_1]
  conv in (loop _ ((),RR,DD,c)) => rw [loop.eq_1]
  dsimp only
  rw [try_hnf_loop.body,try_hnf_loop.body]
  split_ifs with lt
  swap
  · simp only [bind_ok,spec_ok]
    exact .unchanged here paid
  have hc : c.val < width.val := lt
  have r : RowsRep RR.deref.val R := by simpa using hR
  obtain ⟨⟨next,other⟩,call,bd,rest,rl,dl,bound⟩ := span_result
    (reduce_column_spec r hD hRl hDl short hc)
    (reduce_column_size (RR := RR) r hD hRl hDl hc bits) room
  have height : RR.deref.val.length * header.val < 2 ^ (m.bits - 1) := by
    rw [List.Forall₂.length_eq r]; exact rows
  simp only [Std.bind_assoc]
  refine WorldEnded.stage paid (span_column physical native fresh headers pivots here paid r hD hRl hDl
    short hc bits room fit height basis) call (by
      intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  obtain ⟨j,add,eq⟩ := usize_add_ok (x := c) (y := 1#usize) (by scalar_tac)
  have succ : j.val = c.val + 1 := by simpa using eq
  simp only [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,add]
  exact span_columns active pass rest bd rl dl (by rw [succ]; exact bound)
    (by rw [succ]; exact (columnsBits_lt hc bits).2.2) room fit (by rw [column_height]; exact rows) basis
termination_by width.val - c.val
decreasing_by omega

end Lemma.Ir.Execution
