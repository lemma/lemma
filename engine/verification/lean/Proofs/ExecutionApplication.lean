module
public import Proofs.ExecutionArguments

/-! A checked application retains the prefix of its path, arguments
and instance that was built before a refusal. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists Apply Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {header stride cell word : Usize}
    {h out : heap.Heap} {nodes : List ir.program.Node} {p : outcome.Place}
    {args : Slice ir.program.Argument} {xs : List (Nat × Expr)} {f n : Usize} {Φ : Frame}
    {fl nl : Nat} {result : outcome.Stepped}

theorem application_step
    (b : Collector heap.Arg host m live heap.Heap.args cell word header stride 16)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (prog : WfExprs nodes) (frame : FrameRep nodes h p.frame.val Φ)
    (defn : NatRep f fl) (site : NatRep n nl) (elements : ArgsRep nodes args.val xs)
    (space : h.cells.val.length + args.val.length + Φ.positions.length + 4 < Usize.max)
    (size : args.val.length ≤ partRoom)
    (ordinary : steps.step_apply h p f n args = ok (result,out)) :
    ∃ writes, Collection (h.cells.val.length + Φ.positions.length + args.val.length + 2)
      args.val.length 16 writes ∧ ∃ next,
      (steps.try_step_apply (steps.ApplicationBuffer.Blanket host) h p f n args state =
        ok (.Ok result,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps.try_step_apply (steps.ApplicationBuffer.Blanket host)
        h p f n args state = ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap nodes partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  let bound := h.cells.val.length + Φ.positions.length + args.val.length + 2
  have room : bound + 2 ≤ Usize.max := by unfold bound; omega
  have hI := gvInternAt_of prog
  obtain ⟨inst,p0,p1,h1,p2,h2,arguments,h3,made,h4,v,h5,plain,readFrame,readPath,push,hg1,hp1,
    positions,hg2,packed,hg3,len,make,hg4,value,hg5,hv⟩ :=
    application_run hI h p f n args fl nl xs Φ valid prog space frame defn site elements size
  have hl1 := hg1.2.2.1
  have hl2 := hg2.2.2.1
  have hl3 := hg3.2.2.1
  have hl4 := hg4.2.2.1
  have ext2 := heapExtends_trans hg1.1 hg2.1
  have ext3 := heapExtends_trans ext2 hg3.1
  have ext4 := heapExtends_trans ext3 hg4.1
  simp only [steps.try_step_apply,readFrame,readPath,steps.apply_positions,steps.application_args,
    steps.ApplicationBuffer.Blanket.extend,heap.Heap.try_path_push,bind_ok]
  obtain ⟨w1,c1,s1,⟨call1,live1,pass1⟩ | ⟨reason,call1,stop⟩⟩ :=
    b.single (d := .PathPush p0 (.Application n)) (bound := bound) (length := args.val.length)
      width here paid trivial (by omega) (by unfold bound; omega) push
  case inr =>
    refine ⟨_,c1,s1,.inr ⟨reason,h,?_,heapExtends_refl _,valid,stop⟩⟩
    simp [call1,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [call1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w2,c2,s2,⟨call2,live2,pass2⟩ | ⟨reason,partialHeap,call2,ext,wf,stop⟩⟩ :=
    collect_positions (length := args.val.length) b width live1 pass1 hI hg1.2.1
      (heapExtends_frame hg1.1 frame) hp1 room (by unfold bound; omega) positions
  case inr =>
    refine ⟨_,.append c1 c2,s2,.inr ⟨reason,partialHeap,?_,heapExtends_trans hg1.1 ext,wf,
      by rwa [← List.append_assoc]⟩⟩
    simp [call2,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  have cost2 := c1.append c2
  rw [List.append_assoc] at pass2 live2
  simp only [call2,uncurry,bind_ok]
  obtain ⟨s3,⟨call3,live3,pass3⟩ | ⟨reason,call3,bytes,denied⟩⟩ :=
    CopyTrace.checked_fresh b.fresh width ⟨live2,pass2⟩ args.len
  all_goals change plan.premises.TableBuffer.Blanket.fresh heap.Arg host s2 args.len = _ at call3
  case inr =>
    refine ⟨_,.append cost2 (.start b.itemSize),s3,.inr ⟨reason,h2,?_,ext2,hg2.2.1,?_⟩⟩
    · simp [call3,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rw [← List.append_assoc]
      rw [Slice.len_val] at denied
      rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
  have cost3 := cost2.append (.start b.itemSize)
  rw [Slice.len_val,List.append_assoc] at live3 pass3
  simp only [call3,uncurry,bind_ok]
  obtain ⟨w4,c4,s4,⟨call4,live4,pass4⟩ | ⟨reason,partialHeap,call4,ext,wf,stop⟩⟩ :=
    collect_arguments b width live3 pass3 prog (heapExtends_frame ext2 frame)
      elements (by omega) (Grew.refl hg2.2.1) rfl packed
  all_goals have cost4 := cost3.append (c4.mono (by unfold bound; omega))
  case inr =>
    refine ⟨_,cost4,s4,.inr ⟨reason,partialHeap,?_,heapExtends_trans ext2 ext,wf,
      by rwa [← List.append_assoc]⟩⟩
    simp [call4,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  rw [List.append_assoc] at live4 pass4
  simp only [call4,uncurry,bind_ok,
    steps.ApplicationBuffer.Blanket.instance,heap.Heap.try_instance]
  obtain ⟨w5,c5,s5,⟨call5,live5,pass5⟩ | ⟨reason,call5,stop⟩⟩ :=
    b.complete (bound := bound) (length := args.val.length)
      width live4 pass4 (by omega) (by unfold bound; omega)
      hg3.2.1.inv.few.2.2.2.2.1 (by simp [deref_val,len])
      (instance_payload f p2 arguments.deref) make
  case inr =>
    refine ⟨_,.append cost4 c5,s5,.inr ⟨reason,h3,?_,ext3,hg3.2.1,by rwa [← List.append_assoc]⟩⟩
    simp [call5,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  rw [List.append_assoc] at live5 pass5
  simp only [call5,uncurry,bind_ok,
    steps.ApplicationBuffer.Blanket.value,heap.Heap.try_inst]
  obtain ⟨w6,c6,s6,final⟩ :=
    b.single (d := .Inst made) (bound := bound) (length := args.val.length)
      width live5 pass5 trivial (by omega) (by unfold bound; omega) value
  refine ⟨_,.append (.append cost4 c5) c6,s6,?_⟩
  rw [← List.append_assoc]
  rcases final with ⟨call6,pass6⟩ | ⟨reason,call6,stop⟩
  · rw [plain] at ordinary
    cases ok_injective ordinary
    exact .inl ⟨by simp [call6,uncurry],pass6⟩
  · exact .inr ⟨reason,h4,by
      simp [call6,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],ext4,hg4.2.1,stop⟩

end Lemma.Ir.Execution
