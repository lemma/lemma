module
public import Proofs.Query.NeedStack
public import Proofs.Query.WorldPayment

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.ways NeedStackSpec plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat} {stride : Usize} {key : Usize}

/-- Padding reserves each missing link exactly once. Reordering an existing
    link requires no allocation, even if the buffer is full. -/
theorem SlotsAt.stack_pad {state : M} {prior : List Event} (slots : SlotsAt (Option Link) host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (small : key.val < bound) (room : bound + 2 ≤ Usize.max)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1)) (ns : NeedStack) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ dst, ns.pad (plan.typing.Slot.Blanket _ host) key state = ok (.Ok (),dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        ns.pad (Lemma_irPlanTypingSlot _) key () = ok (.Ok (),dst,())) ∨
      ∃ reason dst, ns.pad (plan.typing.Slot.Blanket _ host) key state = ok (.Err reason,dst,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  unfold NeedStack.pad NeedStack.pad_loop
  conv => pattern (occs := 2) (loop _ (ns,state)); rw [loop.eq_1]
  conv in (loop _ (ns,state)) => rw [loop.eq_1]
  conv in (loop _ (ns,())) => rw [loop.eq_1]
  simp only [NeedStack.pad_loop.body]
  by_cases grow : ns.links.len ≤ key
  case neg =>
    exact ⟨[],by simp [Addressable],state,.inl ⟨ns,by simp [grow],by simpa using here,
      by simpa using paid,by simp [grow]⟩⟩
  have short : ns.links.val.length ≤ key.val := by scalar_tac
  obtain ⟨xs,fit,s,⟨dst,write,push,active,pass⟩ | ⟨reason,write,stop⟩⟩ :=
    slots.write_bounded width here paid (v := ns.links) none (by omega) room bytes
  case inr =>
    refine ⟨_,fit,s,.inr ⟨reason,ns,?_,stop⟩⟩
    simp only [grow,↓reduceIte,write,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp
  have size := alloc.vec.Vec.push_spec ns.links none (by omega)
  rw [push,spec_ok] at size
  have len : dst.val.length = ns.links.val.length + 1 := by simp [size]
  obtain ⟨more,space,next,out⟩ :=
    slots.stack_pad width active pass small room bytes { ns with links := dst }
  refine ⟨_,fit.append space,next,?_⟩
  simp only [grow,↓reduceIte,write,Lemma_irPlanTypingSlot.store,push,bind_ok,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch]
  rw [← List.append_assoc]
  exact out
termination_by key.val + 1 - ns.links.val.length
decreasing_by omega

theorem SlotsAt.stack_push (slots : SlotsAt (Option Link) host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (small : key.val < bound) (room : bound + 2 ≤ Usize.max)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1)) {ns dst : NeedStack}
    (ordinary : ns.try_push (Lemma_irPlanTypingSlot _) key () = ok (.Ok (),dst,())) :
    ns.try_push (plan.typing.Slot.Blanket _ host) key state ⦃ r =>
      WorldEnded m live prior id (ok (.Ok (),dst)) r ⦄ := by
  unfold NeedStack.try_push at ordinary ⊢
  obtain ⟨mid,removed,rest⟩ := (bind_eq_ok ..).mp ordinary
  rw [removed,bind_ok]
  obtain ⟨xs,fit,next,⟨padded,pad,active,pass,base⟩ | ⟨reason,partialStack,pad,stop⟩⟩ :=
    slots.stack_pad width here paid small room bytes mid
  case inr =>
    simp [pad,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,spec_ok]
    exact WorldEnded.stopped paid fit stop rfl
  simp only [base,pad,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at rest ⊢
  obtain ⟨above,link,tail⟩ := (bind_eq_ok ..).mp rest
  obtain ⟨⟨old,back⟩,atKey,tail⟩ := (bind_eq_ok ..).mp tail
  obtain ⟨len,add,done⟩ := (bind_eq_ok ..).mp tail
  cases ok_injective done
  simp only [link,atKey,add,uncurry,bind_ok,spec_ok]
  exact WorldEnded.granted fit active pass rfl

/-- A granted push moves an existing id or inserts a new one at the top.
    The rest of the pending computation keeps its order. -/
theorem SlotsAt.stack_move (slots : SlotsAt (Option Link) host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (small : key.val < bound) (room : bound + 2 ≤ Usize.max)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1)) {ns : NeedStack} {st : List Nat}
    (stack : StackRep ns st) :
    ∃ dst, StackRep dst (key.val :: st.erase key.val) ∧
      ns.try_push (plan.typing.Slot.Blanket _ host) key state ⦃ r =>
        WorldEnded m live prior id (ok (.Ok (),dst)) r ⦄ := by
  obtain ⟨⟨r,dst,⟨⟩⟩,run,okResult,rep⟩ := spec_imp_exists (push_spec stack key (by omega))
  change r = _ at okResult
  subst r
  exact ⟨dst,rep,slots.stack_push width here paid small room bytes run⟩

end Lemma.Ir.Execution
