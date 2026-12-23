module
public import Proofs.Query.SpanArithmetic

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open eval.query.hnf QueryHnf plan.occurrences.Direct.Insts

variable {M : Type} {host : eval.storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event}

/-- For a negative dividend with nonzero remainder, the correction of the
quotient and remainder makes three further calls in the same history. -/
theorem span_divide (physical : FreshHost U32 host m live 4#usize)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {a b : Integer} {z w : Int} (ha : IntRep a z) (hb : IntRep b w) (nz : w ≠ 0)
    (sa : a.magnitude.limbs.val.length ≤ stepRoom) (sb : b.magnitude.limbs.val.length ≤ stepRoom) :
    try_divide (plan.premises.TableBuffer.Blanket _ host) state a b ⦃ r =>
      WorldEnded m live prior _root_.id (try_divide (Lemma_irPlanPremisesTableBuffer _) () a b)
        (r.1,(),r.2) ⦄ := by
  unfold try_divide
  obtain ⟨b0,test,h0⟩ := spec_imp_exists (QueryHnf.is_zero_spec hb)
  have no : b0 = false := by cases b0 <;> first | rfl | exact absurd (h0.mp rfl) nz
  obtain ⟨r,room,-⟩ := spec_imp_exists (operands_room_spec a b)
  simp only [test,no,bind_ok,massert,Bool.false_eq_true,not_false_eq_true,↓reduceIte,room]
  rcases r with u | reason
  case Err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldId.from_err,spec_ok]
    exact .unchanged here paid
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  have := (span_limb_layout width).2
  have hk : 0 < Natural.value b.magnitude := by rw [← hb.natAbs]; omega
  obtain ⟨dv,events,hq,hr,hqv,hrv,writes,div⟩ := divide_checked ha.1 hb.1 hk (by omega)
  refine WorldEnded.stage paid (WorldEnded.limbs div physical width here paid
    (wider_limbs (by omega) writes.1)) div.direct (by
      intros; simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [div.direct,uncurry,bind_ok]
  obtain ⟨s,opp,-⟩ := spec_imp_exists (opposite_spec a.negative b.negative)
  obtain ⟨q,quot,-⟩ := spec_imp_exists (signed_spec s hq)
  obtain ⟨r,rem,-⟩ := spec_imp_exists (signed_spec false hr)
  split_ifs
  case neg =>
    simp only [opp,quot,rem,bind_ok,spec_ok]
    exact .unchanged active pass
  obtain ⟨zero,testRem,-⟩ := spec_imp_exists (Lemma.Proofs.is_zero_spec hr)
  simp only [testRem,bind_ok]
  split_ifs
  · simp only [opp,quot,rem,bind_ok,spec_ok]
    exact .unchanged active pass
  obtain ⟨one,hone,hvalue,digit⟩ := small_checked 1#u32
  have single : one.limbs.val.length ≤ 1 := by
    rw [Natural.length_iff hone,hvalue]; decide
  have short : dv.quotient.limbs.val.length ≤ a.magnitude.limbs.val.length := by
    rw [Natural.length_iff hq,hqv]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) ((Natural.length_iff ha.1).mp le_rfl)
  have digitFit : LimbWrites (2 * stepRoom + 2) (digitEvents (1#u32).val) := by
    unfold digitEvents
    apply LimbWrites.copy
    split <;> omega
  refine WorldEnded.stage pass (WorldEnded.limbs digit physical width active pass digitFit)
    digit.direct (by intros; simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro next history' live' paid'
  simp only [digit.direct,uncurry,bind_ok]
  obtain ⟨q1,hq1,_,few,add⟩ := add_checked dv.quotient one (by omega) (by omega)
  refine WorldEnded.stage paid' (WorldEnded.limbs add physical width live' paid'
    (.work few (by omega))) add.direct (by
      intros; simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro adjusted history'' live'' paid''
  simp only [add.direct,uncurry,bind_ok]
  have le : Natural.value dv.remainder ≤ Natural.value b.magnitude := by
    rw [hrv]; exact (Nat.mod_lt _ hk).le
  obtain ⟨n1,hn1,_,few',sub⟩ := subtract_checked hr le
  refine WorldEnded.stage paid'' (WorldEnded.limbs sub physical width live'' paid''
    (.work few' (by omega))) sub.direct (by
      intros; simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro final history''' live''' paid'''
  obtain ⟨i,signQ,-⟩ := spec_imp_exists (signed_spec (¬ b.negative) hq1)
  obtain ⟨j,signR,-⟩ := spec_imp_exists (signed_spec false hn1)
  simp only [sub.direct,uncurry,bind_ok,signQ,signR,spec_ok]
  exact .unchanged live''' paid'''

end Lemma.Ir.Execution
