module
public import Proofs.Query.UnitVectorStages
public import Proofs.Query.SizeHnf
public import Proofs.ExecutionStrict

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open eval.query.hnf QueryHnf plan.occurrences.Direct.Insts

variable {M : Type} {host : eval.storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event}

/-- Bound both operands, including the extra limbs of division. -/
theorem span_limb_layout (width : m.bits = Usize.numBits) :
    (2 * stepRoom + 2) * 4 < 2 ^ (m.bits - 1) ∧ 2 * stepRoom + 2 ≤ Usize.max := by
  have lim : Usize.max = 2 ^ m.bits - 1 := by simp [width,Usize.max,Usize.numBits]
  have sizes : m.bits = 32 ∨ m.bits = 64 := by
    rw [width,Usize.numBits,UScalarTy.Usize_numBits_eq]
    exact System.Platform.numBits_eq
  rcases sizes with eq | eq <;> rw [eq] at lim ⊢ <;> omega

theorem WorldEnded.limbs {α : Type} {run : ArithmeticRun α} {out events}
    (call : LimbResult run out events) (physical : FreshHost U32 host m live 4#usize)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (record : LimbWrites (2 * stepRoom + 2) events) :
    run (plan.premises.TableBuffer.Blanket U32 host) state ⦃ r =>
      WorldEnded m live prior _root_.id (run (Lemma_irPlanPremisesTableBuffer _) ())
        (r.1,(),r.2) ⦄ := by
  have fits := limb_layout record (span_limb_layout width).1
  obtain ⟨mid,reply⟩ := call.host physical width here paid
  rcases reply with ⟨done,active,pass⟩ | ⟨reason,denied,bytes,status⟩
  · rw [done,spec_ok]
    exact .granted fits active pass call.direct
  · rw [denied,spec_ok]
    apply WorldEnded.stopped paid fits (reason := reason) _ rfl
    rcases status with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩

theorem WorldEnded.unchanged {α : Type} {x : core.result.Result α eval.storage.Stop}
    (here : live state prior) (paid : Passed m prior) :
    WorldEnded m live prior _root_.id (ok (x,())) (x,(),state) :=
  .granted (writes := []) (by simp [Addressable]) (by simpa using here)
    (by simpa using paid) rfl

variable (physical : FreshHost U32 host m live 4#usize)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {a b : Integer} {z w : Int}

include physical width here paid

theorem span_negate (ha : IntRep a z) (small : a.magnitude.limbs.val.length ≤ stepRoom) :
    try_negate (plan.premises.TableBuffer.Blanket _ host) state a ⦃ r =>
      WorldEnded m live prior _root_.id (try_negate (Lemma_irPlanPremisesTableBuffer _) () a)
        (r.1,(),r.2) ⦄ := by
  unfold try_negate
  have copy : LimbCall (fun slot s => math.naturals.try_copy slot s a.magnitude.limbs.deref)
      a.magnitude (freshEvents a.magnitude.limbs.val.length 4) := copy_checked a.magnitude
  refine WorldEnded.stage paid (WorldEnded.limbs copy physical width here paid (.copy (by omega)))
    copy.direct (by intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err]) ?_
  intro mid history active pass
  obtain ⟨r,sign,-⟩ := spec_imp_exists (signed_spec (¬ a.negative) ha.1)
  simp only [copy.direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,sign,spec_ok]
  exact .unchanged active pass

theorem span_multiply
    (sa : a.magnitude.limbs.val.length ≤ stepRoom) (sb : b.magnitude.limbs.val.length ≤ stepRoom) :
    try_multiply (plan.premises.TableBuffer.Blanket _ host) state a b ⦃ r =>
      WorldEnded m live prior _root_.id (try_multiply (Lemma_irPlanPremisesTableBuffer _) () a b)
        (r.1,(),r.2) ⦄ := by
  unfold try_multiply
  obtain ⟨r,room,-⟩ := spec_imp_exists (operands_room_spec a b)
  rw [room,bind_ok]
  rcases r with u | reason
  case Err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldId.from_err,spec_ok]
    exact .unchanged here paid
  obtain ⟨s,opp,-⟩ := spec_imp_exists (opposite_spec a.negative b.negative)
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,opp]
  have := (span_limb_layout width).2
  obtain ⟨n,hn,_,short,call⟩ := multiply_checked a.magnitude b.magnitude (by omega)
  refine WorldEnded.stage paid (WorldEnded.limbs call physical width here paid
    (.work short (by omega))) call.direct (by
      intros; simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro mid history active pass
  obtain ⟨r,sign,-⟩ := spec_imp_exists (signed_spec s hn)
  simp only [call.direct,uncurry,bind_ok,sign,spec_ok]
  exact .unchanged active pass

theorem span_add (ha : IntRep a z) (hb : IntRep b w)
    (sa : a.magnitude.limbs.val.length ≤ stepRoom) (sb : b.magnitude.limbs.val.length ≤ stepRoom) :
    try_add (plan.premises.TableBuffer.Blanket _ host) state a b ⦃ r =>
      WorldEnded m live prior _root_.id (try_add (Lemma_irPlanPremisesTableBuffer _) () a b)
        (r.1,(),r.2) ⦄ := by
  unfold try_add
  obtain ⟨r,room,-⟩ := spec_imp_exists (operands_room_spec a b)
  rw [room,bind_ok]
  rcases r with u | reason
  case Err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldId.from_err,spec_ok]
    exact .unchanged here paid
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  have := (span_limb_layout width).2
  split_ifs
  · obtain ⟨n,hn,_,short,call⟩ := add_checked a.magnitude b.magnitude (by omega) (by omega)
    refine WorldEnded.stage paid (WorldEnded.limbs call physical width here paid
      (.work short (by omega))) call.direct (by
        intros; simp only [uncurry,bind_ok,WorldId.from_err]) ?_
    intro mid history active pass
    obtain ⟨r,sign,-⟩ := spec_imp_exists (signed_spec a.negative hn)
    simp only [call.direct,uncurry,bind_ok,sign,spec_ok]
    exact .unchanged active pass
  obtain ⟨ord,cmp,h⟩ := spec_imp_exists (compare_natural_spec ha.1 hb.1)
  rw [cmp,bind_ok]
  cases ord with
  | Equal =>
    obtain ⟨r,eq,-⟩ := spec_imp_exists QueryHnf.zero_spec
    simp only [eq,bind_ok,spec_ok]
    exact .unchanged here paid
  | Less =>
    have lt : Natural.value a.magnitude < Natural.value b.magnitude := h
    obtain ⟨n,hn,_,short,call⟩ := subtract_checked ha.1 lt.le
    refine WorldEnded.stage paid (WorldEnded.limbs call physical width here paid
      (.work short (by omega))) call.direct (by
        intros; simp only [uncurry,bind_ok,WorldId.from_err]) ?_
    intro mid history active pass
    obtain ⟨r,sign,-⟩ := spec_imp_exists (signed_spec b.negative hn)
    simp only [call.direct,uncurry,bind_ok,sign,spec_ok]
    exact .unchanged active pass
  | Greater =>
    have lt : Natural.value b.magnitude < Natural.value a.magnitude := h
    obtain ⟨n,hn,_,short,call⟩ := subtract_checked hb.1 lt.le
    refine WorldEnded.stage paid (WorldEnded.limbs call physical width here paid
      (.work short (by omega))) call.direct (by
        intros; simp only [uncurry,bind_ok,WorldId.from_err]) ?_
    intro mid history active pass
    obtain ⟨r,sign,-⟩ := spec_imp_exists (signed_spec a.negative hn)
    simp only [call.direct,uncurry,bind_ok,sign,spec_ok]
    exact .unchanged active pass

theorem span_subtract (ha : IntRep a z) (hb : IntRep b w)
    (sa : a.magnitude.limbs.val.length ≤ stepRoom) (sb : b.magnitude.limbs.val.length ≤ stepRoom) :
    try_subtract (plan.premises.TableBuffer.Blanket _ host) state a b ⦃ r =>
      WorldEnded m live prior _root_.id (try_subtract (Lemma_irPlanPremisesTableBuffer _) () a b)
        (r.1,(),r.2) ⦄ := by
  obtain ⟨⟨res,⟨⟩⟩,call,n,eq,hn,mag⟩ := spec_imp_exists (try_negate_spec hb)
  dsimp only at eq
  subst res
  unfold try_subtract
  refine WorldEnded.stage paid (span_negate physical width here paid hb sb) call (by
    intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  exact span_add physical width active pass ha hn sa (by rw [mag]; exact sb)

end Lemma.Ir.Execution
