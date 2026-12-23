module
public import Proofs.Steps.KeyIssueLoop

/-! A keyed step may already have allocated its rows. The incoming
heap needs room only for the subject, distinct causes and violation. -/
@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists

namespace Lemma.Proofs

open Lemma.Ir

/-- `PureEnv` without the room of the heap. -/
def PureEnvR (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) : Prop :=
  ProgramRep ctx.program c.prog ∧ WfProgram ctx.program ∧
    WfHeap ctx.program.exprs.nodes.val heap ∧ c.δ = δRust ∧ CellsSmall heap ∧
    TablesRep ctx.program ctx.annotations ctx.tables

theorem PureEnv.noRoom {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (h : PureEnv ctx heap c) : PureEnvR ctx heap c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem PureEnvR.grew {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap} {c : Ctx} {k : Nat}
    (h : PureEnvR ctx heap c) (hg : Grew ctx.program.exprs.nodes.val heap heap' k) :
    PureEnvR ctx heap' c :=
  ⟨h.1, h.2.1, hg.2.1, h.2.2.2.1, hg.2.2.2 h.2.2.2.2.1, h.2.2.2.2.2⟩


theorem IssueHost.run {M : Type} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {frame : Usize} {c : Ctx} {Φ : Frame} {rs : List Requirement} {s : M}
    {data : eval.keyed.KeyIssues} {bound values : Nat}
    (a : IssueHost M ctx heap frame bound values) (live : a.live s)
    (env : PureEnvR ctx heap c) (fr : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (input : KeyInputs ctx.program.exprs.nodes.val heap data rs)
    (sizes : ∀ q ∈ rs, HeapSpec.ReqSmall q)
    (nonempty : rs ≠ []) (count : rs.length ≤ Usize.max)
    (budget : heap.cells.val.length + 1 + KrD c Φ rs rs.length ≤ bound)
    (space : heap.cells.val.length + 2 + KrD c Φ rs rs.length < Usize.max)
    (payload : data.values.val.length ≤ values) (capacity : rs.length ≤ values) :
    eval.keyed.try_key_issues a.table a.issues ctx heap frame data s
      ⦃ r => a.Post c Φ rs data r ⦄ := by
  obtain ⟨hp,wp,wf,_,small,tables⟩ := env
  obtain ⟨owner,h,read,d,created,tiny,subject⟩ := s1_spec_exists_pair
    (s1_subject hp tables rfl wf wp.1 (by omega) fr)
  have init : KrPrefix ctx.program.exprs.nodes.val heap c Φ rs owner h [] 0 := by
    refine ⟨⟨created.1,created.2.1,?_,fun hs => s1_small_of_interned hs created tiny⟩,
      subject,?_,List.nodup_nil⟩
    · have := created.2.2.2.1
      omega
    · simp [KrSources,Sources.dedup_nil]
      exact .nil
  unfold eval.keyed.try_key_issues
  obtain ⟨t,⟨call,there⟩ | ⟨reason,call,stop⟩⟩ := a.owner live read
  case inr =>
    simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,IssueHost.Post]
    exact ⟨stop,HeapSpec.heapExtends_refl _,wf⟩
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨seen,get,fresh⟩ := spec_imp_exists s1_seen_new
  obtain ⟨u,⟨start,ready⟩ | ⟨reason,start,stop⟩⟩ := a.start there get
  case inr =>
    simp [start,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,IssueHost.Post]
    exact ⟨stop,created.1,created.2.1⟩
  simp only [start,uncurry,bind_ok]
  have len := input.count
  step as ⟨n,hn⟩
  exact a.scan input small sizes nonempty n (by simpa using hn.trans (by simpa using len))
    budget space payload capacity ready fresh read init

def KdRaiseAllR : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (data : eval.keyed.KeyIssues) (rs : List Requirement), PureEnvR ctx heap c →
    FrameRep ctx.program.exprs.nodes.val heap frame.val Φ →
    KeyInputs ctx.program.exprs.nodes.val heap data rs →
    (∀ q ∈ rs, HeapSpec.ReqSmall q) → rs ≠ [] → rs.length ≤ Usize.max →
    heap.cells.val.length + 2 + KrD c Φ rs rs.length < Usize.max →
    ∃ o out, eval.keyed.try_key_issues directSources
      plan.occurrences.Direct.Insts.Lemma_irEvalKeyedIssueBuffer ctx heap frame data () =
        ok (.Ok o,out,()) ∧ Grew ctx.program.exprs.nodes.val heap out (2 + KrD c Φ rs rs.length) ∧
        OptOutcomeRep ctx.program.exprs.nodes.val out (some o) (c.raiseAll Φ rs)

theorem kdRaiseAllR_proof : KdRaiseAllR := by
  intro ctx heap c frame Φ data rs env fr input sizes nonempty count space
  let a := IssueHost.direct ctx heap frame Usize.max (max data.values.val.length rs.length)
  obtain ⟨⟨res,out,t⟩,call,post⟩ := spec_imp_exists
    (a.run (s := ()) trivial env fr input sizes nonempty count (by omega) space
      (le_max_left ..) (le_max_right ..))
  cases res with
  | Err reason => exact False.elim post.1
  | Ok o => exact ⟨o,out,call,post.2.2⟩

end Lemma.Proofs
