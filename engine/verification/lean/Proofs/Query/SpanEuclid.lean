module
public import Proofs.Query.SpanDifference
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
include physical native

theorem span_euclid (fresh : FreshHost Integer host m live stride)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior)
    {a b : alloc.vec.Vec Integer} {column width : Usize} {ra rb : List Int} {n : Nat}
    (ha : RowRep a.val ra) (hb : RowRep b.val rb)
    (hla : ra.length = width.val) (hlb : rb.length = width.val) (hc : column.val < width.val)
    (bits : euclidBits width.val column.val ra rb ≤ n) (room : 2 * n ≤ stepRoom)
    (fit : width.val * stride.val < 2 ^ (m.bits - 1)) :
    eval.query.hnf.euclid (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) state a b column width ⦃ r =>
      WorldEnded m live prior _root_.id
        (eval.query.hnf.euclid (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
          () a b column width) (r.1,(),r.2) ⦄ := by
  unfold eval.query.hnf.euclid euclid_loop
  rw [loop.eq_1]
  conv in (loop _ ((),a,b)) => rw [loop.eq_1]
  dsimp only
  rw [euclid_loop.body,euclid_loop.body]
  obtain ⟨left,right,again⟩ := euclidBits_le bits
  obtain ⟨y,hy,hyv⟩ := rowRep_get hb (i := column.val) (by omega)
  obtain ⟨zero,check,test⟩ := spec_imp_exists (QueryHnf.is_zero_spec hyv)
  simp only [vec_index_ok hy,bind_ok,check]
  split_ifs with hz
  · simp only [bind_ok,spec_ok]
    exact .unchanged here paid
  have nz : entry rb column.val ≠ 0 := fun h => hz (test.mpr h)
  obtain ⟨x,hx,hxv⟩ := rowRep_get ha (i := column.val) (by omega)
  have ex := entry_bits left column.val
  have ey := entry_bits right column.val
  obtain ⟨d,div,hd⟩ := span_result (try_divide_spec hxv hyv nz)
    (divide_size hxv hyv nz ex ey) (by omega)
  simp only [vec_index_ok hx,bind_ok,Std.bind_assoc]
  refine WorldEnded.stage paid (span_divide physical native here paid hxv hyv nz
    ((limbs_le hxv ex).trans (by omega)) ((limbs_le hyv ey).trans (by omega))) div (by
      intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [div,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Std.bind_assoc]
  have aa : RowRep a.deref.val ra := by simpa using ha
  have bb : RowRep b.deref.val rb := by simpa using hb
  obtain ⟨r,sub,hr⟩ := span_result (minus_multiple_spec _ d.quotient _ width aa hd.1 bb hla.ge hlb.ge)
    (minus_multiple_size aa hd.1 bb hla.ge hlb.ge left (ediv_bits ex) right) room
  refine WorldEnded.stage pass (span_minus physical native active pass fresh aa hd.1 bb left
    (ediv_bits ex) right room width hla.ge hlb.ge fit) sub (by
      intros; simp only [bind_ok,WorldId.from_err]) ?_
  intro next history' live' passed
  simp only [sub,bind_ok]
  exact span_euclid fresh live' passed hb hr hlb (minusMultiple_length _ _ _ _) hc (again nz) room fit
termination_by (entry rb column.val).natAbs
decreasing_by exact natAbs_remainder_lt _ _ _ _ nz

end Lemma.Ir.Execution
