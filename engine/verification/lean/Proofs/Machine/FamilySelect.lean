module
public import Proofs.Machine.FamilyRun
public import Proofs.Machine.FamilyPlaces
public import Proofs.Steps.GivenAccess
public import Proofs.Steps.GivenMemo

/-! Resolve the selected application on the actual root memo. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Lemma.Ir.Execution

variable {ctx : eval.context.Ctx} {c : Ctx} {memo : eval.outcome.Memo}
    {base E : List Entry} {heap : eval.heap.Heap} {j : Instance} {D : Definition}
    {roots : alloc.vec.Vec eval.outcome.Place}

structure SelectionRead (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (roots : alloc.vec.Vec eval.outcome.Place) (label : Usize) (j : Instance) (D : Definition)
    (inst defId : Usize) (raw : ir.program.Definition) : Prop where
  read : ∃ pos place v, ctx.member_index ctx.program.root label = ok (some pos) ∧
    roots.val[pos.val]? = some place ∧ eval.reads.get memo place = ok (some (.Val v)) ∧
    eval.cells.instance_of_value heap v = ok (some inst)
  instanceRep : InstanceRep ctx.program.exprs.nodes.val heap inst.val j
  definition : eval.cells.instance_definition heap inst = ok defId
  idRep : NatRep defId j.definition
  atDefinition : ctx.program.definitions.val[defId.val]? = some raw
  members : List.Forall₂ (MemberRep ctx.program.exprs.nodes.val) raw.members.val D.members

theorem selected_read (env : AnswerEnv ctx heap c memo base) (law : EvalLaw c base)
    (lookup : RootLookup ctx heap c roots.val memo base) (total : TotalLaw c E)
    {R : Definition} {member : MemberDecl} {label : Usize}
    (root : c.prog.definitions[c.prog.root]? = some R)
    (atMember : R.member label.val = some member)
    (chosen : Memo.ofEntries E ⟨c.rootInstance.frame member.label, member.expr⟩ =
      some (.val (.inst j))) (definition : c.prog.definitions[j.definition]? = some D) :
    Selected c base j D ∧ ∃ inst defId raw, SelectionRead ctx heap memo roots label j D inst defId raw := by
  obtain ⟨pos,find,hit⟩ := lookup R root label
  cases pos with
  | none => exact absurd atMember (by simp [show R.member label.val = none from hit])
  | some i =>
    obtain ⟨d,p,idx,row,e,first,whereD,whereP,rep,-,-,entry,place,-⟩ := hit
    rw [atMember] at first
    cases first
    obtain ⟨sweep,swept⟩ := env.2.2.2.2.1.structural.sweep
    have mem := List.mem_of_getElem? entry
    have same := Memo.ofEntries_of_mem total.1.1
      (swept.in_total total (law.in_sweep swept mem))
    rw [place,chosen] at same
    have read := Memo.ofEntries_of_mem law.1.1 mem
    rw [place,← same] at read
    refine ⟨⟨law,⟨_,⟨R,member,root,List.mem_of_getElem? whereD,rfl⟩,read⟩,definition⟩,?_⟩
    obtain ⟨o,get,found⟩ := spec_imp_exists (gv_get env.2.1.2.2.1 env.2.1.1.1
      (memoEntriesRep_of_memoRep env.2.2.2.2.2.1) law.1.1 rep)
    cases o with
    | none => exact absurd read (by simp [show Memo.ofEntries base _ = none from found])
    | some value =>
      obtain ⟨o,rel,eq⟩ := found
      rw [read] at eq
      cases eq
      cases rel with
      | val vr =>
        obtain ⟨_,call,inst,rfl,instanceRep⟩ := spec_imp_exists (gv_instance_of_value vr)
        obtain ⟨defId,access,idRep⟩ := spec_imp_exists (gv_instance_definition instanceRep)
        obtain ⟨raw,atRaw,memberRep⟩ := scan_forall₂_get? env.1.1.1 _ _ definition
        rw [← idRep.1] at atRaw
        exact ⟨inst,defId,raw,⟨i,p,_,find,whereP,get,call⟩,instanceRep,access,idRep,atRaw,memberRep.1⟩

theorem AnswerEnv.on_frames {h : eval.heap.Heap} (env : AnswerEnv ctx heap c memo base)
    (ext : HeapExtends heap h) (valid : WfHeap ctx.program.exprs.nodes.val h)
    (small : CellsSmall h) : AnswerEnv ctx h c memo base := by
  obtain ⟨rep,wf,fit,delta,setup,mem,ans,-,doubled⟩ := env
  exact ⟨ctxRep_mono ext wf rep,wfCtx_mono ext valid wf,fit,delta,setup,
    memoRep_mono' ext mem,ans,small,doubled⟩

end Lemma.Machine
