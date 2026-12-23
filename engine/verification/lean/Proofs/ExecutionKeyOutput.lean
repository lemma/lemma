module
public import Proofs.ExecutionKeyDispatch
public import Proofs.Steps.StepKeyedOut

/-! The flat operands of a completed keyed evaluation determine the
rows, their order, and the storage charged by the two scans. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution
open Lemma.eval PlanRoom

abbrev checkedKeyOutput {M : Type} (host : storage.Storage M) :=
  keyed.try_keyed_out (table.IndexBuffer.Blanket host)
    (plan.premises.TableBuffer.Blanket U32 host) (plan.premises.TableBuffer.Blanket Usize host)
    (plan.premises.TableBuffer.Blanket Bool host) (plan.typing.Slot.Blanket Usize host)
    (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
    (keyed.IssueBuffer.Blanket host) (cells.OperandBuffer.Blanket host)
    (keyed.TableWriter.Blanket host) (plan.typing.Slot.Blanket heap.Row host)

theorem TableHost.output {M : Type} {host : storage.Storage M} {m : Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event}
    {ctx : context.Ctx} {h out : heap.Heap} {f : Usize} {index : Bool}
    {vs : Slice Usize} {c : Ctx} {Φ : Frame} {xs : List Value} {o : outcome.Outcome}
    (b : TableHost host m live) (buf : KeyRowsHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : PureEnvR ctx h c) (frame : FrameRep ctx.program.exprs.nodes.val h f.val Φ)
    (rep : ValuesRep ctx.program.exprs.nodes.val h vs xs) (values : xs.length ≤ heapRoom)
    (small : ∀ rl, c.prog.parseRows xs.length xs = some rl → rl.length ≤ stepRoom)
    (count : ∀ rl, c.prog.parseRows xs.length xs = some rl → (KdReqs index rl).length < Usize.max)
    (space : h.cells.val.length + Kd2OutGrowth c Φ index xs + 1 < Usize.max)
    (last : ∀ rl, c.prog.parseRows xs.length xs = some rl → RowsKeyParts rl)
    (plain : keyed.keyed_out ctx h f index vs = ok (some o,out)) :
    ∃ rl, c.prog.parseRows xs.length xs = some rl ∧
      KeyReturn m live prior ctx.program.exprs.nodes.val h out (some o)
        (KeyResultCost h.cells.val.length rl.length xs.length (Kd2Srcs c Φ index rl)
          (KdReqs index rl).length b.word.val)
        (checkedKeyOutput host ctx h f index vs state) := by
  have length : xs.length = vs.val.length := by simpa using rep.length_eq.symm
  obtain ⟨parsed,parse,info⟩ := kd_parse_rows_spec ctx h c.prog env.1 vs xs rep
  simp only [keyed.keyed_out,keyed.try_keyed_out,parse,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch] at plain
  cases parsed with
  | none => simp [plan.types.copied,uncurry] at plain
  | some rows =>
    cases pr : c.prog.parseRows xs.length xs with
    | none => rw [pr] at info; exact False.elim info
    | some rl =>
      rw [pr] at info
      have n := kd_rowsRep_length info.1
      have fit : (rl.map fun r => r.2.length + 1).sum ≤ vs.val.length := (kd_pr_length c.prog xs.length xs rl le_rfl pr).trans_le length.le
      unfold Kd2OutGrowth at space
      rw [pr] at space
      obtain ⟨result,dst,direct,-⟩ := kd2_keyed_rows_spec kdRaiseAllR_proof ctx h c f Φ
        index rows vs rl env frame info.1 info.2 (n.trans_le (small rl pr))
        (length.symm.trans_le values) fit space (count rl pr) (last rl pr)
      simp [direct,uncurry,plan.types.copied] at plain
      obtain ⟨rfl,rfl⟩ := plain
      refine ⟨rl,rfl,?_⟩
      rw [length,← n]
      obtain ⟨a,scan,s1,success | ⟨reason,fail,stop⟩⟩ := buf.parse width here paid parse
      case inr =>
        refine ⟨a,.parse scan,s1,.inr ⟨reason,h,?_,heapExtends_refl _,env.2.2.1,stop⟩⟩
        simp [checkedKeyOutput,keyed.try_keyed_out,fail,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      obtain ⟨run,alive,passed⟩ := success
      obtain ⟨writes,charge,next,ret⟩ := b.rows buf width alive passed scan env frame info.1 info.2
        (n.trans_le (small rl pr)) (length.symm.trans_le values) fit space (count rl pr) (last rl pr) direct
      refine ⟨writes,charge,next,?_⟩
      simp only [checkedRows] at ret
      simp only [checkedKeyOutput,keyed.try_keyed_out,run,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
      rcases ret with ⟨ok,ready,grants⟩ | ⟨reason,partialHeap,fail,ext,wf,denied⟩
      · exact .inl ⟨by simp [ok,uncurry],ready,grants⟩
      · refine .inr ⟨reason,partialHeap,?_,ext,wf,denied⟩
        simp [fail,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]

end Lemma.Ir.Execution
