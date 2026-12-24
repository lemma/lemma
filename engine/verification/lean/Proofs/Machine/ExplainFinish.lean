module
public import Proofs.Machine.ExplainOutput
public import Proofs.Machine.ExplainStorage
public import Proofs.Machine.VisitInstances
public import Proofs.Reasons.BinderHost

/-! The same ordering and read transfers serve both the ordinary and the
checked explanation. The caller observes every request in order. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Lemma.Ir.Execution Lemma.Machine.OrderKeys
open plan.premises

variable {ctx : eval.context.Ctx} {c : Ctx} {memo : eval.outcome.Memo}
    {es : List Entry} {h0 heap : eval.heap.Heap} {π : Place} {W : Nat}
    {named : NamedModel} {t : eval.machine.Trace}

theorem TraceValid.finish (F : WalkFix named ctx c memo es h0 W)
    (ext : HeapExtends h0 heap) (valid : TraceValid ctx c es π heap t) :
    ∃ (xs : alloc.vec.Vec eval.outcome.Explained) (answer : List Entry),
      xs.val.length = t.indices.val.length ∧
      List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val heap) xs.val answer ∧
      ExplainLaw c π answer ∧ answer.Sublist es ∧
      ∀ {M : Type} {log : CopyTrace M} {state : M} {prior : List Event} {word entry : Nat}
        {words : TableBuffer M Usize} {entries : TableBuffer M eval.outcome.Explained},
        log.Fresh words word → log.Fresh entries entry → log.live state prior →
        log.Returns (prior ++ explanationOutput t.indices.val.length word entry)
          (t.finish words entries memo state) xs := by
  obtain ⟨order, sort, perm, sorted⟩ := spec_imp_exists
    (order_by_keys_spec (alloc.vec.Vec.deref t.indices))
  rw [deref_val] at perm sorted
  have law := valid.law _ perm sorted
  obtain ⟨xs, build, count, result⟩ := spec_imp_exists
    (explain_out_spec F ext (alloc.vec.Vec.deref t.indices) t.reads
      (by rw [deref_val]) valid.reads
      (alloc.vec.Vec.deref order) (by rwa [deref_val, List.length_map]))
  rw [deref_val, deref_val] at result
  rw [List.length_map] at count
  refine ⟨xs,_,count,result,law.1,law.2,?_⟩
  intro M log state prior word entry words entries indices output here
  let n := alloc.vec.Vec.len t.indices
  have hn : n.val = t.indices.val.length := by simp [n]
  unfold eval.machine.Trace.finish explanationOutput
  simp only [← List.append_assoc, ← hn, show alloc.vec.Vec.len t.indices = n by rfl]
  have first := indices here n
  obtain ⟨s,⟨call,start⟩ | ⟨reason,refused,stop⟩⟩ := first
  · simp only [call, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
    by_cases large : n > 1#usize
    · have h : 1 < n.val := large
      simp only [large, h, ite_true]
      obtain ⟨u,⟨scratch,next⟩ | ⟨reason,refused,stop⟩⟩ := indices start n
      · simp only [scratch, bind_ok, uncurry, sort]
        apply (output next n).map
        · intro next called
          rw [called, bind_ok]
          simp only [uncurry, bind_ok, build]
        · intro next reason denied
          rw [denied, bind_ok]
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
      · refine ⟨u,.inr ⟨reason,?_,log.append stop _⟩⟩
        rw [refused, bind_ok]
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    · have h : ¬ 1 < n.val := large
      simp only [large,h,ite_false,List.append_nil,sort,bind_ok]
      apply (output start n).map
      · intro next called
        rw [called, bind_ok]
        simp only [uncurry, bind_ok, build]
      · intro next reason denied
        rw [denied, bind_ok]
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  · refine ⟨s,.inr ⟨reason,?_,log.append (log.append stop _) _⟩⟩
    simp [refused,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

abbrev ExplanationResult :=
  core.result.Result (alloc.vec.Vec eval.outcome.Explained) eval.storage.Stop

def outputCount : ExplanationResult → Nat
  | .Ok xs => xs.val.length
  | .Err _ => 0

theorem explain_place_spec (named : NamedModel)
    (F : WalkFix named ctx c memo es h0 W) (root : eval.outcome.Place)
    (hroot : PlaceRep ctx.program.exprs.nodes.val h0 root π) (hπ : HasEntry es π) :
    eval.explain ctx h0 memo root ⦃ r => WalkOut ctx c es h0 π W r ∧ outputCount r.1 ≤ es.length ⦄ := by
  obtain ⟨stack,fresh,_⟩ := spec_imp_exists stack_new
  obtain ⟨⟨out,h,final⟩,run,ext,wf,result⟩ := spec_imp_exists
    (trace_spec named F (directVisit F.work.len) stack trivial fresh root hroot hπ)
  unfold eval.explain
  rw [fresh, bind_ok]
  dsimp only at result
  cases out with
  | Err reason =>
    simpa [run, WalkOut, directVisit, outputCount, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] using And.intro ext (And.intro wf result)
  | Ok tr =>
    obtain ⟨_,small,valid⟩ := result
    obtain ⟨xs,answer,count,rep,law,sub,finish⟩ := valid.finish F ext
    have direct := finish (state := ()) (prior := [])
      (CopyTrace.direct_fresh _ 8) (CopyTrace.direct_fresh _ 56)
      trivial
    simp only [run, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      CopyTrace.direct_ok direct, uncurry, spec_ok]
    exact ⟨⟨ext,wf,small,answer,rep,law,sub⟩,count.le.trans valid.bound⟩

end Lemma.Machine
