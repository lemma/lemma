module
public import Proofs.Machine.BytesGiven

/-! Discharge the rule checks using each actual creation, copy or insert.
The two sets of the element accumulator have separate growth histories. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Link.QueryWorld
open Lemma.eval.query.table
open Lemma.Proofs (spec_imp_exists)

namespace Lemma.Machine.GlobalBytes

def paidBuffers : RuleBuffers where
  copy := PaidCopy
  rep := RepSets Retained
  join := JoinWork
  ids := Retained
  vector := GraphRoom

theorem bufferFunding (word : Usize.max = 2^64-1) : BufferFunding paidBuffers where
  vec := wideRoomOf
  key prior call rep cap := by
    obtain ⟨xs,ids,bound,-⟩ := rep
    exact retained word cap ⟨xs,ids,bound⟩ (Creator.key_reads (retainedBuilt prior) _ call)
  copy := copiedRecord word
  ready cells rep make :=
    retainRep word (repRoom_of_rep rep (cells.trans (by decide))) (outcomeBuilt make)
  empty new := by
    obtain ⟨s,call,-⟩ := spec_imp_exists QueryTable.idSet_new_spec
    have kept := (freshReads word call).2
    simp only [Parts.empty,call,bind_ok] at new
    cases Result.ok_injective new
    exact ⟨kept,kept,kept⟩
  join cells left right result call :=
    ⟨joinWork word cells left right,
      retainRep word (repRoom_of_rep result (cells.trans (by decide))) (Creator.joinRep _ call)⟩
  insert prior call rep cap := by
    obtain ⟨xs,ids,bound,-⟩ := rep
    exact retained word cap ⟨xs,ids,bound⟩ ((retainedBuilt prior).more (single call))

theorem pairStorage (word : Usize.max = 2^64-1) {el} (sizes : SizedPair el)
    (made : Creator.BuiltElems el) : ElemsStorage el :=
  elemSpace word sizes.1 made (keepBuilt word sizes.2 made.2).2

theorem elemStepStorage (word : Usize.max = 2^64-1) {p d W h el q stage}
    (prior : ElemsStorage el) (step : QueryWorld.ElemProducer paidBuffers p d W h el q stage)
    (sizes : SizedPair q.2.2.2) : ElemsStorage q.2.2.2 := by
  have made : Creator.BuiltElems el := ⟨retainedBuilt prior.1,retainedBuilt prior.2⟩
  apply pairStorage word sizes
  cases step with
  | pass call => exact Creator.pass_elements made _ call
  | member call _ => exact Creator.member_elements made _ call
  | picked call _ => exact Creator.picked_elements made _ call
  | last call _ => exact Creator.end_elements made _ call
  | find call _ => exact Creator.find_elements made _ call

theorem chainStorage (word : Usize.max = 2^64-1) {p d stages W h el q}
    (prior : ElemsStorage el) (chain : ElemChain paidBuffers SizedPair p d stages W h el q) :
    ElemChain paidBuffers ElemsStorage p d stages W h el q := by
  induction chain with
  | last step size => exact .last step (elemStepStorage word prior step size)
  | stop step size =>
    have stored := elemStepStorage word prior step size
    exact .stop step stored
  | next step size _ ih =>
    have stored := elemStepStorage word prior step size
    exact .next step stored (ih stored)

theorem elementsStorage (word : Usize.max = 2^64-1) {W h p r d el q}
    (prior : ElemsStorage el) (raw : ElementsWork paidBuffers SizedPair W h p r d el q) :
    ElementsWork paidBuffers ElemsStorage W h p r d el q := by
  obtain ⟨hv,a,call,copy,size,chain⟩ := raw
  have made := Creator.add_list_elements ⟨retainedBuilt prior.1,retainedBuilt prior.2⟩ _ call
  have stored := pairStorage word size made
  exact ⟨hv,a,call,copy,stored,chainStorage word stored chain⟩

end Lemma.Machine.GlobalBytes
