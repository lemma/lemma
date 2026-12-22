module
public import Proofs.ExecutionVeto
public import Proofs.Steps.ListsMemo
public import Proofs.Steps.CursorBase

/-! The suspension, optional explanation read and checked Boolean write of
one inspection step, starting from the caller's prior storage decisions. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {word cell place : Usize} {g : Growth} {capacity : Nat}
  {h : heap.Heap} {nodes : List ir.program.Node} {p : outcome.Place}
  {π : Place} {es : List Entry} {memo : outcome.Memo} {keep : Bool}

def inspectionReads (keep : Bool) (place : Usize) : List Event :=
  if keep then freshEvents 1 place.val else []

noncomputable def inspectionStepEvents (capacity : Nat) (g : Growth) (cell word place : Usize)
    (h : heap.Heap) (keep : Bool) (answer : Option Outcome) : List Event :=
  match answer with
  | none => []
  | some O => inspectionReads keep place ++ inspectionEvents capacity g cell word h O

/-- The caller needs no buffer contracts for an absent operand. With a
memo hit, observe cell capacity only after the optional explanation read. -/
structure InspectionStepRoom (capacity : Nat) (g : Growth) (cell word place : Usize)
    (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (state : M) (prior : List Event) (h : heap.Heap) (keep : Bool) (answer : Option Outcome) : Prop where
  reads : ∀ O, answer = some O → keep = true →
    AtCapacity 0 host m live place state prior (alloc.vec.Vec.new outcome.Place)
  result : ∀ O, answer = some O → ∀ t, live t (prior ++ inspectionReads keep place) →
    InspectionRoom capacity g cell word host m live t (prior ++ inspectionReads keep place) h O

/-- The abstract read is present even when ordinary execution omits the
physical vector. On replay it is exactly the original operand. -/
def InspectionStepResult (nodes : List ir.program.Node) (h : heap.Heap) (es : List Entry)
    (p : outcome.Place) (π : Place) (keep : Bool) (state : M) (step : outcome.Stepped)
    (out : heap.Heap) (next : M) : Prop :=
  match step with
  | .Need q cursor => Memo.ofEntries es π = none ∧ q = p ∧ cursor = 0#usize ∧ out = h ∧ next = state
  | .Done reads result =>
    ∃ rs r, InspectsVeto (Memo.ofEntries es) π rs r ∧
      DoneRep nodes out reads result (if keep then rs else []) r ∧
      HeapExtends h out ∧ WfHeap nodes out ∧ out.cells.val.length ≤ h.cells.val.length + 1

theorem inspection_step_layout {bits : Nat} {answer : Option Outcome}
    (room : (h.cells.val.length + 1) * 96 < 2 ^ (bits - 1))
    (cellSize : cell.val ≤ 96) (wordSize : word.val ≤ 8) (placeSize : place.val ≤ 16) :
    Addressable bits (inspectionStepEvents capacity g cell word place h keep answer) := by
  cases answer with
  | none => simp [inspectionStepEvents,Addressable]
  | some O =>
    apply Addressable.append _ (inspection_layout room cellSize wordSize)
    have small : place.val < 2 ^ (bits - 1) := by omega
    cases keep <;> simp [inspectionReads,freshEvents,Addressable,small]

/-- Every retained read needs at most one allocation. There is at most
one cell growth and one index growth, independently of the source count. -/
theorem inspection_step_allocations (answer : Option Outcome) :
    (inspectionStepEvents capacity g cell word place h keep answer).length ≤
      (if keep then 3 else 2) := by
  cases answer with
  | none => simp [inspectionStepEvents]
  | some O =>
    have reads : (inspectionReads keep place).length ≤ (if keep then 1 else 0) := by
      cases keep <;> simp [inspectionReads, freshEvents]
    have write : (inspectionEvents capacity g cell word h O).length ≤ 2 := by
      unfold inspectionEvents
      split
      · simp
      · unfold bareEvents cellStorage Growth.push appendEvents bufferEvents
        split_ifs <;> simp
    rw [inspectionStepEvents, List.length_append]
    cases keep <;> simp only [Bool.false_eq_true, ↓reduceIte] at reads ⊢ <;> omega

private theorem inspection_append
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    (physical : AtCapacity 0 host m live place state prior (alloc.vec.Vec.new outcome.Place))
    (p : outcome.Place) (suffix : List Event) :
    let history := prior ++ inspectionReads true place
    ∃ next, (∃ i reads,
       storage.append host state (alloc.vec.Vec.new _) p = ok (.Ok i,next,reads) ∧
       reads.val = [p] ∧ live next history ∧ Passed m history) ∨
      ∃ reason reads, storage.append host state (alloc.vec.Vec.new _) p = ok (.Err reason,next,reads) ∧
        GrowthStop m (history ++ suffix) reason := by
  have small : (alloc.vec.Vec.new outcome.Place).val.length < Usize.max := by simp; scalar_tac
  obtain ⟨⟨decision,next,reads⟩,call,status⟩ :=
    spec_imp_exists (physical.append_checked p here passed width small)
  refine ⟨next, ?_⟩
  cases decision with
  | Ok i =>
    obtain ⟨_, pushed, alive, pass, _⟩ := status
    obtain ⟨result,eq,contents⟩ := spec_imp_exists (alloc.vec.Vec.push_spec _ p small)
    rw [pushed,ok.injEq] at eq
    subst result
    exact .inl ⟨i, reads, call, by simpa using contents, alive, pass⟩
  | Err reason =>
    exact .inr ⟨reason, reads, call, growthStop_of status.1 (status.2.2 suffix)⟩

private theorem inspection_done {o r : outcome.Outcome} {O : Outcome} {t next : M}
    {out : heap.Heap} {reads : alloc.vec.Vec outcome.Place}
    (operand : PlaceRep nodes h p π) (found : Memo.ofEntries es π = some O)
    (kept : reads.val = if keep then [p] else [])
    (result : InspectionResult nodes h o O t r out next) :
    InspectionStepResult nodes h es p π keep state (.Done reads r) out next := by
  refine ⟨[π], O.inspectVeto, ⟨rfl,O,found,rfl⟩,⟨?_,result.1⟩,result.2.1,
    result.2.2.1,result.2.2.2.1⟩
  rw [kept]
  cases keep
  · exact .nil
  · exact .cons (heapExtends_place result.2.1 operand) .nil

/-- The checked call returning successfully agrees with the ordinary step,
including the exact heap, cursor, read vector and result id. -/
def InspectionStepAgrees (h : heap.Heap) (memo : outcome.Memo) (p : outcome.Place)
    (keep : Bool) (step : outcome.Stepped) (out : heap.Heap) : Prop :=
  ∀ (ctx : context.Ctx) (q : outcome.Place) (k : Usize), q.frame = p.frame →
    ctx.program.exprs.nodes.val[q.expr.val]? = some (.IsVeto p.expr) →
    steps.step_with_reads ctx h memo q k keep = ok (step,out)

private theorem inspection_agrees {o r : outcome.Outcome} {O : Outcome} {t next : M}
    {out : heap.Heap} {rs : alloc.vec.Vec outcome.Place}
    (get : reads.get memo p = ok (some o)) (rep : OutcomeRep nodes h o O)
    (kept : rs.val = if keep then [p] else [])
    (result : InspectionResult nodes h o O t r out next) :
    InspectionStepAgrees h memo p keep (.Done rs r) out := by
  intro ctx q k frame node
  have pass : reads.pass_with_reads memo p keep = ok (.Done rs o) := by
    unfold reads.pass_with_reads
    rw [get,bind_ok]
    cases keep with
    | false =>
      have empty : rs = alloc.vec.Vec.new _ := alloc.vec.Vec.ext _ _ kept
      rw [empty]
      rfl
    | true =>
      obtain ⟨v,hv,len⟩ := spec_imp_exists (s1_one_place p)
      have same : rs = v := alloc.vec.Vec.ext _ _ (by rw [len]; exact kept)
      simp [hv,same]
  unfold steps.step_with_reads
  rw [vec_index_ok node,bind_ok]
  have operand : {q with expr := p.expr} = p := by cases p; cases q; simp_all only
  simp only [operand,pass,bind_ok,veto_status_spec rep]
  have agree := result.2.2.2.2.2
  cases b : O.vetoStatus <;> rw [b] at agree
  · obtain ⟨rfl,rfl⟩ := agree
    rfl
  · obtain ⟨i,call,rfl⟩ := agree
    simp [cells.value_bool,call]

/-- A missing memo entry suspends before any storage request. On a hit,
the read and result share one history, including on a refused write. -/
theorem inspect_veto_step_checked
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    (valid : WfHeap nodes h) (program : WfExprs nodes) (hmemo : Lists.MemoReads nodes h memo es)
    (operand : PlaceRep nodes h p π)
    (room : InspectionStepRoom capacity g cell word place host m live state prior h keep
      (Memo.ofEntries es π)) :
    let history := prior ++ inspectionStepEvents capacity g cell word place h keep (Memo.ofEntries es π)
    ∃ next, (∃ step out, steps.try_step_veto host h memo p keep state = ok (.Ok step,out,next) ∧
      InspectionStepResult nodes h es p π keep state step out next ∧
      InspectionStepAgrees h memo p keep step out ∧
      live next history ∧ Passed m history) ∨
      ∃ reason, steps.try_step_veto host h memo p keep state = ok (.Err reason,h,next) ∧
        GrowthStop m history reason := by
  dsimp only
  obtain ⟨hit,get,rep⟩ := spec_imp_exists (Lists.get_spec memo es hmemo valid program p π operand)
  unfold steps.try_step_veto
  rw [get,bind_ok]
  cases found : Memo.ofEntries es π <;> rw [found] at rep
  · cases hit with
    | some => contradiction
    | none =>
      refine ⟨state,.inl ⟨.Need p 0#usize,h,rfl,⟨found,rfl,rfl,rfl,rfl⟩,?_,
        by simpa [inspectionStepEvents] using here,by simpa [inspectionStepEvents] using passed⟩⟩
      intro ctx q k frame node
      unfold steps.step_with_reads
      rw [vec_index_ok node,bind_ok]
      have operand : {q with expr := p.expr} = p := by cases p; cases q; simp_all only
      simp only [operand,reads.pass_with_reads,get,bind_ok]
  rename_i O
  cases hit with
  | none => contradiction
  | some o =>
    change OutcomeRep nodes h o O at rep
    rw [inspectionStepEvents,← List.append_assoc]
    cases keep with
    | false =>
      have alive : live state (prior ++ inspectionReads false place) := by
        simpa [inspectionReads] using here
      have pass : Passed m (prior ++ inspectionReads false place) := by
        simpa [inspectionReads] using passed
      obtain ⟨next, ⟨r,out,run,result,hist,fits⟩ | ⟨reason,run,fail⟩⟩ :=
        inspect_veto_checked width alive pass valid rep (room.result O found state alive)
      · refine ⟨next,.inl ⟨.Done (alloc.vec.Vec.new _) r,out,?_,
          inspection_done operand found rfl result,inspection_agrees get rep rfl result,hist,fits⟩⟩
        simp [run,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · refine ⟨next,.inr ⟨reason,?_,fail⟩⟩
        simp [run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    | true =>
      obtain ⟨t, ⟨i,rs,app,contents,alive,pass⟩ | ⟨reason,rs,app,fail⟩⟩ :=
        inspection_append width here passed (room.reads O found rfl) p
          (inspectionEvents capacity g cell word h O)
      · obtain ⟨next, ⟨r,out,run,result,hist,fits⟩ | ⟨reason,run,fail⟩⟩ :=
          inspect_veto_checked width alive pass valid rep (room.result O found t alive)
        · refine ⟨next,.inl ⟨.Done rs r,out,?_,
            inspection_done operand found contents result,inspection_agrees get rep contents result,hist,fits⟩⟩
          simp [app,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        · refine ⟨next,.inr ⟨reason,?_,fail⟩⟩
          simp [app,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
      · refine ⟨t,.inr ⟨reason,?_,fail⟩⟩
        simp [app,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]

theorem inspect_veto_step_granted
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    (valid : WfHeap nodes h) (program : WfExprs nodes) (hmemo : Lists.MemoReads nodes h memo es)
    (operand : PlaceRep nodes h p π)
    (room : InspectionStepRoom capacity g cell word place host m live state prior h keep
      (Memo.ofEntries es π))
    (size : (h.cells.val.length + 1) * 96 < 2 ^ (m.bits - 1))
    (cellSize : cell.val ≤ 96) (wordSize : word.val ≤ 8) (placeSize : place.val ≤ 16)
    (grants : Granted (m.after prior)
      (inspectionStepEvents capacity g cell word place h keep (Memo.ofEntries es π))) :
    let history := prior ++ inspectionStepEvents capacity g cell word place h keep (Memo.ofEntries es π)
    ∃ next step out, steps.try_step_veto host h memo p keep state = ok (.Ok step,out,next) ∧
      InspectionStepResult nodes h es p π keep state step out next ∧
      InspectionStepAgrees h memo p keep step out ∧
      live next history ∧ Passed m history := by
  obtain ⟨next, result | ⟨reason, _, failed⟩⟩ :=
    inspect_veto_step_checked width here passed valid program hmemo operand room
  · exact ⟨next,result⟩
  · obtain ⟨_,before,n,after,split,denied⟩ :=
      failed.denied passed (inspection_step_layout size cellSize wordSize placeSize)
    have yes : m.grants (prior ++ before) n = true := grants _ _ _ split
    simp [yes] at denied

/-- Replay for an explanation on a later heap and memo. No index or
cell headroom is needed. The only possible request is the one read that
identifies the operand in its original frame. -/
theorem InspectionStepResult.replay {first last : M} {out later : heap.Heap}
    {old : alloc.vec.Vec outcome.Place} {r : outcome.Outcome} {entries : List Entry}
    (checked : InspectionStepResult nodes h es p π keep first (.Done old r) out last)
    (extended : HeapExtends out later) (earlier : es <+: entries)
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    (valid : WfHeap nodes later) (program : WfExprs nodes)
    (hmemo : Lists.MemoReads nodes later memo entries) (operand : PlaceRep nodes h p π)
    (physical : AtCapacity 0 host m live place state prior (alloc.vec.Vec.new outcome.Place)) :
    let history := prior ++ inspectionReads true place
    ∃ next, (∃ reads, steps.try_step_veto host later memo p true state =
        ok (.Ok (.Done reads r),later,next) ∧ reads.val = [p] ∧
        live next history ∧ Passed m history) ∨
      ∃ reason, steps.try_step_veto host later memo p true state = ok (.Err reason,later,next) ∧
        GrowthStop m history reason := by
  obtain ⟨rs,answer,⟨_,O,found,rfl⟩,done,grew,_⟩ := checked
  have present := Cursor.ofEntries_prefix earlier found
  have same := heapExtends_place (heapExtends_trans grew extended) operand
  obtain ⟨hit,get,input⟩ := spec_imp_exists (Lists.get_spec memo entries hmemo valid program p π same)
  rw [present] at input
  cases hit with
  | none => contradiction
  | some o =>
    change OutcomeRep nodes later o O at input
    have result := heapExtends_outcome extended done.2
    obtain ⟨next, ⟨i,rs,app,contents,alive,pass⟩ | ⟨reason,rs,app,fail⟩⟩ :=
      inspection_append width here passed physical p []
    · have again := inspect_veto_replay valid input result host next
      refine ⟨next,.inl ⟨rs,?_,contents,alive,pass⟩⟩
      simp [steps.try_step_veto,get,app,again,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · refine ⟨next,.inr ⟨reason,?_,by simpa using fail⟩⟩
      simp [steps.try_step_veto,get,app,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

end Lemma.Ir.Execution
