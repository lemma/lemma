module
public import Proofs.Query.SpanRows
import all Proofs.Query.SpanRows

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open eval.query.hnf QueryHnf plan.occurrences.Direct.Insts Lemma.Size

variable {M : Type} {host : eval.storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {stride : Usize}
    (physical : FreshHost U32 host m live 4#usize)
    (native : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)


theorem span_result {α : Type} {call : Result (core.result.Result α eval.storage.Stop × Unit)}
    {P : α → Prop} {n : Nat}
    (spec : call ⦃ r => IndexOr P r.1 ⦄)
    (size : Post call fun r => OnErr r.1 (Full n)) (fits : n ≤ stepRoom) :
    ∃ x, call = ok (.Ok x,()) ∧ P x := by
  obtain ⟨⟨r,⟨⟩⟩,done,result⟩ := spec_imp_exists spec
  rw [done,post_ok] at size
  cases r with
  | Ok x => exact ⟨x,done,result⟩
  | Err _ => exact absurd size (Nat.not_lt.mpr fits)

include native physical here paid

theorem span_difference {a q b : Integer} {x z y : Int} {n : Nat}
    (ha : IntRep a x) (hq : IntRep q z) (hb : IntRep b y)
    (ax : x.natAbs.size ≤ n) (qz : z.natAbs.size ≤ n) (by' : y.natAbs.size ≤ n)
    (room : 2 * n ≤ stepRoom) :
    ∃ r, difference_at (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      () a q b = ok (.Ok r,()) ∧
      difference_at (plan.premises.TableBuffer.Blanket _ host)
        (plan.premises.TableBuffer.Blanket _ host) state a q b ⦃ out =>
          WorldEnded m live prior _root_.id (ok (.Ok r,())) (out.1,(),out.2) ⦄ := by
  obtain ⟨p,mul,hp⟩ := span_result (try_multiply_spec hq hb)
    (post_mono (post_spec (try_multiply_operands hq hb)) fun _ h => operand_size h hq hb qz by')
    (by omega)
  have size : (z * y).natAbs.size ≤ 2 * n := (mul_bits qz by').trans (by omega)
  obtain ⟨r,sub,-⟩ := span_result (try_subtract_spec ha hp)
    (subtract_size ha hp (by omega) size) room
  unfold difference_at
  refine ⟨r,by simp only [mul,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,sub],?_⟩
  refine WorldEnded.stage paid (span_multiply physical native here paid
    ((limbs_le hq qz).trans (by omega)) ((limbs_le hb by').trans (by omega))) mul (by
      intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rw [← sub]
  exact span_subtract physical native active pass ha hp ((limbs_le ha ax).trans (by omega))
    ((limbs_le hp size).trans room)

omit here paid in
theorem span_difference_loop {state : M} {prior : List Event}
    (here : live state prior) (paid : Passed m prior)
    {a b : Slice Integer} {q : Integer} {ra rb : List Int} {z : Int} {n : Nat}
    (ha : RowRep a.val ra) (hq : IntRep q z) (hb : RowRep b.val rb)
    (ab : Hnf.rowBits ra ≤ n) (qz : z.natAbs.size ≤ n) (bb : Hnf.rowBits rb ≤ n)
    (room : 2 * n ≤ stepRoom) (width : Usize) (hwa : width.val ≤ ra.length)
    (hwb : width.val ≤ rb.length) (out : alloc.vec.Vec Integer) (i : Usize)
    (count : out.val.length = i.val) :
    minus_multiple_loop (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) state a q b width out i ⦃ r =>
      WorldEnded m live prior _root_.id
        (minus_multiple_loop (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
          () a q b width out i) (r.1,(),r.2) ⦄ := by
  unfold minus_multiple_loop
  rw [loop.eq_1]
  conv in (loop _ ((),out,i)) => rw [loop.eq_1]
  dsimp only
  rw [minus_multiple_loop.body,minus_multiple_loop.body]
  by_cases lt : i < width
  case neg =>
    simp only [lt,ite_false,bind_ok,spec_ok]
    exact .unchanged here paid
  have hi : i.val < width.val := lt
  obtain ⟨x,hx,hxv⟩ := rowRep_get ha (i := i.val) (by omega)
  obtain ⟨y,hy,hyv⟩ := rowRep_get hb (i := i.val) (by omega)
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
  have hj : j.val = i.val + 1 := by simpa using step
  simp only [lt,ite_true,slice_index_ok hx,slice_index_ok hy,bind_ok,Std.bind_assoc]
  obtain ⟨r,call,checked⟩ := span_difference physical native here paid hxv hq hyv
    (entry_bits ab _) qz (entry_bits bb _) room
  refine WorldEnded.stage paid checked rfl (by
    intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  obtain ⟨next,push,v⟩ := gv_push_ok out r (by rw [count]; scalar_tac)
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,push,inc]
  exact span_difference_loop active pass ha hq hb ab qz bb room width hwa hwb next j (by simp [v,hj,count])
termination_by width.val - i.val
decreasing_by omega

theorem span_minus (fresh : FreshHost Integer host m live stride)
    {a b : Slice Integer} {q : Integer} {ra rb : List Int} {z : Int} {n : Nat}
    (ha : RowRep a.val ra) (hq : IntRep q z) (hb : RowRep b.val rb)
    (ab : Hnf.rowBits ra ≤ n) (qz : z.natAbs.size ≤ n) (bb : Hnf.rowBits rb ≤ n)
    (room : 2 * n ≤ stepRoom) (width : Usize) (hwa : width.val ≤ ra.length)
    (hwb : width.val ≤ rb.length) (fit : width.val * stride.val < 2 ^ (m.bits - 1)) :
    minus_multiple (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) state a q b width ⦃ r =>
      WorldEnded m live prior _root_.id
        (minus_multiple (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
          () a q b width) (r.1,(),r.2) ⦄ := by
  unfold minus_multiple
  obtain ⟨test,check,-⟩ := spec_imp_exists (QueryHnf.is_zero_spec hq)
  simp only [check,bind_ok]
  split_ifs
  · exact span_copied physical native here paid fresh ha (by omega) width hwa fit
  refine WorldEnded.stage paid (WorldEnded.reserve_row fresh native here paid width fit) rfl (by
    intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  exact span_difference_loop physical native active pass ha hq hb ab qz bb room width hwa hwb _ _
    (by simp [alloc.vec.Vec.new])

end Lemma.Ir.Execution
