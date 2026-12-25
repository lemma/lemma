module
public import Proofs.Query.InspectionFront
public import Proofs.ExecutionWrites
public import Proofs.Steps.GivenPathReadAtBase

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Inspection

open Lemma.eval PlanRoom query.inspection query.machine plan.occurrences.Direct.Insts QueryRequired

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {ctx : eval.context.Ctx} {memo : outcome.Memo}
    {scan : Scan} {h : heap.Heap} {n : Usize}

abbrev Answer (α M : Type) := core.result.Result α storage.Stop × heap.Heap × M

abbrev Output := Answer query.machine.RequiredKeys
abbrev ScanOutput := Answer query.table.IdSet

/-- The scan retains the index. The public inspection projects the same set to its items. -/
def Completed {α : Type} (project : query.table.IdSet → α)
    (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (keys : Set Key) (direct : Result (Answer α Unit)) (r : Answer α M) : Prop :=
  ∃ writes, Addressable m.bits writes ∧
    ((live r.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
      direct = ok (r.1,r.2.1,()) ∧ ∃ ids : query.table.IdSet, r.1 = .Ok (project ids) ∧
        KSet r.2.1 (.Keys ids) keys) ∨
    ∃ reason, r.1 = .Err reason ∧ GrowthStop m (prior ++ writes) reason)

abbrev Complete := Completed (M := M) (fun ids => RequiredKeys.Keys ids.items)
abbrev ScanComplete := Completed (M := M) (fun ids => ids)

theorem Completed.prepend {α : Type} {project : query.table.IdSet → α}
    {keys : Set Key} {direct : Result (Answer α Unit)}
    {r : Answer α M} {writes : List Event}
    (result : Completed project m live (prior ++ writes) keys direct r)
    (fits : Addressable m.bits writes) :
    Completed project m live prior keys direct r := by
  obtain ⟨more,space,answer⟩ := result
  rw [List.append_assoc] at answer
  exact ⟨_,fits.append space,answer⟩

theorem Complete.prepend {keys : Set Key} {direct : Result (Output Unit)}
    {r : Output M} {writes : List Event}
    (result : Complete m live (prior ++ writes) keys direct r)
    (fits : Addressable m.bits writes) :
    Complete m live prior keys direct r :=
  Completed.prepend result fits

abbrev StepResult (M : Type) := core.result.Result Unit storage.Stop × Scan × heap.Heap × M

def Advanced (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (valid : Scan → heap.Heap → Prop) (checked : Result (StepResult M))
    (direct : Result (StepResult Unit)) : Prop :=
    ∃ writes, Addressable m.bits writes ∧ ∃ dst out next,
      ((checked = ok (.Ok (),dst,out,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes) ∧ valid dst out ∧ direct = ok (.Ok (),dst,out,())) ∨
       ∃ reason, checked = ok (.Err reason,dst,out,next) ∧ GrowthStop m (prior ++ writes) reason)

/-- Only marked entries perform a visit. Both executions see the same
entry, and the checked execution must carry its previous request prefix. -/
structure Visits (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (ctx : eval.context.Ctx) (memo : outcome.Memo) (keys : Set Key)
    (ready : Nat → Scan → heap.Heap → Prop) : Prop where
  size : ∀ {i a g}, ready i a g → i ≤ a.marks.val.length ∧ i ≤ memo.entries.val.length
  finish : ∀ {a g}, ready 0 a g → KSet g (.Keys a.keys) keys
  skip : ∀ {i a g}, ready (i+1) a g → a.marks.val[i]? = some false → ready i a g
  step : ∀ {i a g e state prior}, ready (i+1) a g → a.marks.val[i]? = some true →
    memo.entries.val[i]? = some e → live state prior → Passed m prior →
    Advanced m live prior (ready i)
      (Scan.visit (table.IndexBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
        (steps.ApplicationBuffer.Blanket host) a ctx g memo e.place state)
      (Scan.visit Lemma_irEvalTableIndexBuffer Lemma_irEvalCellsFrameBuffer
        Lemma_irEvalStepsApplicationBuffer a ctx g memo e.place ())

theorem Visits.run {keys : Set Key} {ready : Nat → Scan → heap.Heap → Prop}
    {state : M} {prior : List Event} {scan : Scan} {h : heap.Heap} {n : Usize}
    (b : Visits host m live ctx memo keys ready) (valid : ready n.val scan h)
    (active : live state prior) (paid : Passed m prior) :
    try_scan_loop (table.IndexBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
      (steps.ApplicationBuffer.Blanket host) ctx.program ctx.annotations ctx.tables ctx.request
      h memo state n scan ⦃ ScanComplete m live prior keys
        (try_scan_loop Lemma_irEvalTableIndexBuffer Lemma_irEvalCellsFrameBuffer
          Lemma_irEvalStepsApplicationBuffer ctx.program ctx.annotations ctx.tables ctx.request
          h memo () n scan) ⦄ := by
  unfold try_scan_loop
  conv in (loop _ (h,(),n,scan)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases positive : n > 0#usize
  case neg =>
    have zero : n.val = 0 := by scalar_tac
    rw [zero] at valid
    simp only [try_scan_loop.body,positive,↓reduceIte,bind_ok,spec_ok]
    exact ⟨[],by simp [Addressable],.inl ⟨by simpa using active,by simpa using paid,rfl,
      scan.keys,rfl,b.finish valid⟩⟩
  have pos : 1 ≤ n.val := by scalar_tac
  obtain ⟨j,sub,eq⟩ := gv_sub1 n pos
  have lower : j.val < n.val := by omega
  rw [show n.val = j.val + 1 by omega] at valid
  obtain ⟨index,entry⟩ := b.size valid
  have mark := List.getElem?_eq_getElem (show j.val < scan.marks.val.length from index)
  have read := List.getElem?_eq_getElem (show j.val < memo.entries.val.length from entry)
  simp only [try_scan_loop.body,positive,↓reduceIte,sub,bind_ok,vec_index_ok mark]
  cases flag : scan.marks.val[j.val]
  case false =>
    rw [flag] at mark
    simp only [Bool.false_eq_true,↓reduceIte,bind_ok]
    exact Visits.run (n := j) b (b.skip valid mark) active paid
  case true =>
    rw [flag] at mark
    obtain ⟨writes,space,dst,out,next,step⟩ := b.step valid mark read active paid
    simp only [↓reduceIte,vec_index_ok read,bind_ok]
    rcases step with ⟨run,here,pass,valid',direct⟩ | ⟨reason,run,stop⟩
    · simp only [run,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      refine spec_mono (Visits.run (n := j) b valid' here pass) ?_
      exact fun _ endCall => endCall.prepend space
    · simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact ⟨writes,space,.inr ⟨reason,rfl,stop⟩⟩
termination_by n.val

end Lemma.Ir.Execution.Inspection
