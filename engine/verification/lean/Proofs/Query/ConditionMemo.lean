module
public import Proofs.Query.ConditionChoice
public import Proofs.Query.InspectionMember
public import Proofs.Query.Contract

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions InspectionMarks

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {start p : outcome.Place} {π ρ : Place}
  {M : Type} {host : storage.Storage M} {state : M}

theorem locate_entry (input : QueryInputs ctx h c memo es start π)
    (place : PlaceRep ctx.program.exprs.nodes.val h p ρ) (inside : HasEntry es ρ) :
    ∃ i : Usize, entry memo p = ok i ∧ (es.map Entry.place)[i.val]? = some ρ := by
  obtain ⟨e,mem,rfl⟩ := inside
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨r,atRow,same⟩ := concrete input.wf.2.2.1 input.wf.1.1 input.memo get place
  obtain ⟨j,call,id⟩ := locate input.memo.2.2
    (Lists.entries_nodup input.wf.2.2.1 input.wf.1.1 input.memo.1 input.total.1.1) atRow same
  exact ⟨j,by simp [entry,call],by simp [id,get]⟩

/-- Resolving a name uses the frame already read in the total answer.
The lookup therefore has no new reservation and preserves the whole heap. -/
theorem named_both (input : QueryInputs ctx h c memo es start π)
    {inst label : Usize} {l : Nat} {I : Instance} {D : Definition} {md : MemberDecl}
    (stored : InstanceRep ctx.program.exprs.nodes.val h inst.val I)
    (spelling : NatRep label l) (hd : c.prog.definitions[I.definition]? = some D)
    (hm : D.member l = some md)
    (inside : HasEntry es ⟨I.frame l,md.expr⟩)
    (host : storage.Storage M) (state : M) :
    ∃ q, PlaceRep ctx.program.exprs.nodes.val h q ⟨I.frame l,md.expr⟩ ∧
      member (cells.FrameBuffer.Blanket host) ctx h inst label state = ok (.Ok q,h,state) ∧
      member plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer ctx h inst label () =
        ok (.Ok q,h,()) := by
  obtain ⟨d,getDef,defRep⟩ := spec_imp_exists (gv_instance_definition stored)
  obtain ⟨o,lookup,related⟩ := spec_imp_exists (Lemma.Link.given_member input.rep.1 input.wf.2.2.2.2 d label)
  rw [defRep.1,spelling.1,hd] at related
  dsimp only at related
  rw [hm] at related
  obtain ⟨mr,rfl,rep⟩ := related
  obtain ⟨a,mem,eq⟩ := inside
  obtain ⟨j,ha⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨b,_,link⟩ := (Lemma.Machine.memoRep_get input.memo).2 j a ha
  have original := link.1
  rw [eq] at original
  obtain ⟨frame,checked⟩ := frame_hit host state input.wf.2.2.1 stored spelling original.1
  refine ⟨⟨b.place.frame,mr.expr⟩,⟨original.1,rep.2.2.2.1⟩,?_⟩
  constructor <;> simp only [member,getDef,lookup,bind_ok,cells.FrameBuffer.Blanket.frame,checked,uncurry,
    plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer.frame,frame,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem named (input : QueryInputs ctx h c memo es start π)
    {inst label : Usize} {l : Nat} {I : Instance} {D : Definition} {md : MemberDecl}
    (stored : InstanceRep ctx.program.exprs.nodes.val h inst.val I)
    (spelling : NatRep label l) (hd : c.prog.definitions[I.definition]? = some D)
    (hm : D.member l = some md)
    (inside : HasEntry es ⟨I.frame l,md.expr⟩)
    (host : storage.Storage M) (state : M) :
    ∃ q, PlaceRep ctx.program.exprs.nodes.val h q ⟨I.frame l,md.expr⟩ ∧
      member (cells.FrameBuffer.Blanket host) ctx h inst label state = ok (.Ok q,h,state) := by
  obtain ⟨q,rep,call,_⟩ := named_both input stored spelling hd hm inside host state
  exact ⟨q,rep,call⟩

end Lemma.Ir.Execution.Conditions
