module
public import Proofs.Bounds.StorageLimit
public import Proofs.Query.HostSpaceChecked
public import Proofs.ExecutionIntake
public import Proofs.ExecutionRoots

/-! Address space for intake, the root reservation and evaluation.
The request can contain paths that are unused or shared. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom PathsSpec Lemma.Machine Lemma.eval

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {ctx : context.Ctx} {h : heap.Heap} {c : Ctx}
    {es : List Entry} {bits cells : Nat}

private theorem intake_action {b : IntakeHost host m live} {next : M} {events : List Event} {result}
    (action : PathAction cells b state prior next events result) (le : cells ≤ Usize.max) :
    IntakeAction b state prior next events result := by
  cases action with
  | climb few seen call => exact .climb (few.trans_le le) seen call
  | store few sizes seen table writes call =>
    exact .store (few.trans_le le) sizes seen table writes call

/-- A physical path count bounds every ascent and cache insertion. Successful
    histories retain the same actions when the limit is widened. -/
theorem intake_history {b : IntakeHost host m live} {next : M} {events : List Event}
    (hist : PathHistory cells b state prior next events) (le : cells ≤ Usize.max) :
    IntakeHistory b state prior next events := by
  induction hist with
  | startAt active paid => exact .startAt active paid
  | write _ action here paid ih =>
    exact .write ih (intake_action action le) here paid

/-- Only writes made by the translated intake matter. The bound does not
    quantify over unrelated requests accepted by the same allocator. -/
theorem intake_bounded (b : IntakeHost host m live) (sizes : PathSizes b)
    (here : live state prior) (paid : Passed m prior)
    (rep : CtxRep ctx h c) (wf : WfCtx ctx h) (plan : Planned c.prog c.ann)
    (space : (h.cells.val.length + 3) * 96 < 2 ^ (m.bits - 1)) :
    eval.try_intake host ctx h state ⦃ r => match r.1 with
      | .Err reason => IntakeStop b state prior r.2 reason ∧ TotalRefused m prior reason
      | .Ok accepted => (accepted = true ↔ c.Intake) ∧
          ∃ writes, IntakeHistory b state prior r.2 (prior ++ writes) ∧
            PathWrites h.cells.val.length writes ∧ Addressable m.bits writes ⦄ := by
  obtain ⟨prog,_,req,_⟩ := rep
  obtain ⟨code,_,valid,_,tables⟩ := wf
  have agree : Encode.CtxAgree ctx c.prog c.ann :=
    ⟨prog,tables,plan.hshaped,plan.hscope.1,Encode.partsBelow_of_wf code.1⟩
  refine spec_mono (Encode.check_spec_bounded (checkedPaths b state prior h.cells.val.length)
    (state := state) ⟨prior,.startAt here paid⟩ ctx h (c := c) ⟨valid,agree,req⟩ le_rfl) ?_
  rintro ⟨decision,next⟩ result
  cases decision with
  | Ok accepted =>
    obtain ⟨⟨history,hist⟩,ok⟩ := result
    obtain ⟨writes,tracked,rfl⟩ := hist.writes sizes
    exact ⟨ok,writes,intake_history hist h.cells.property,tracked,tracked.layout le_rfl space⟩
  | Err reason =>
    have stopped : PathStop h.cells.val.length b state prior next reason := result
    obtain ⟨writes,tracked,stop⟩ := stopped.writes sizes
    obtain ⟨eq,before,n,after,_,met,size,deny⟩ := stop.first paid (tracked.layout le_rfl space)
    refine ⟨?_,eq,_,n,List.prefix_append prior before,met,size,deny⟩
    obtain ⟨s,xs,events,hist,action,failed⟩ := stopped
    exact ⟨s,xs,events,intake_history hist h.cells.property,intake_action action h.cells.property,failed⟩

private theorem space_parts {work members : Nat}
    (cap : (5 * work + 5) * 96 < 2 ^ (bits - 1)) (charge : cells + members + 1 ≤ work) :
    (cells + 3) * 96 < 2 ^ (bits - 1) ∧ (cells + members + 1) * 96 < 2 ^ (bits - 1) ∧
    64 * work < 2 ^ bits := by
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le bits 1)
  omega

/-- One per-vector byte test pays for all evaluation steps, the root
    cells and the intake cache. The caller retains any extra path cells. -/
theorem evaluation_room (setup : Setup c c.ann) (law : EvalLaw c es)
    (space : programStepBytes c.prog (initialBound c cells) < 2 ^ (bits - 1)) :
    (cells + 3) * 96 < 2 ^ (bits - 1) ∧
    (cells + rootMembers c + 1) * 96 < 2 ^ (bits - 1) ∧
    StepLayout bits es (workFromCells c es cells) ∧
    64 * workFromCells c es cells < 2 ^ bits := by
  have bytes := (eval_storage_bound setup law cells).trans_lt space
  have charge : cells + rootMembers c + 1 ≤ workFromCells c es cells := by
    unfold workFromCells machineWork Lemma.Machine.answerWork
    omega
  have cap := (max_lt_iff.mp (max_lt_iff.mp (max_lt_iff.mp (max_lt_iff.mp bytes).2).2).2).1
  obtain ⟨intake,roots,work⟩ := space_parts cap charge
  exact ⟨intake,roots,stepBytes_sufficient bytes,work⟩

/-- Empty request argument storage forces zero header capacity. The index
    capacity is observed only after the actual earlier reservations. -/
theorem StrictVectors.root_buffers {s : InferenceLayout} {a : StrictAbi s}
    (v : StrictVectors host m live a) (paths : RequestPaths h)
    (here : live state prior) (n : Nat) :
    ∃ slots : RootBuffers, slots.At host m live state prior h n := by
  obtain ⟨count,cells⟩ := v.heapStorage.cells.batch here h.cells (h.cells.val.length + n)
  let xs := prior ++ appendEvents count a.cell.val (h.cells.val.length + n)
  let ys := xs ++ appendEvents 0 s.row.val 0
  have observed : ∃ capacity, h.index.slots.val.length ≤ capacity ∧
      ∀ u, live u ys → AtCapacity capacity host m live s.word u ys h.index.slots
        (rootSlots h.index.slots.val.length (h.cells.val.length + n + 1) - 1) := by
    by_cases active : ∃ u, live u ys
    · obtain ⟨u,alive⟩ := active
      obtain ⟨capacity,lower,_,atIndex⟩ := v.heapStorage.words.observe alive h.index.slots
      exact ⟨capacity,lower,fun _ valid => v.heapStorage.words.transfer
        (v.heapStorage.slotLayout h) alive valid (atIndex _)⟩
    · exact ⟨_,le_rfl,fun _ valid => (active ⟨_,valid⟩).elim⟩
  obtain ⟨capacity,lower,index⟩ := observed
  refine ⟨⟨a.cell,s.word,s.row,count,0,capacity,v.heapStorage.cellSize,
    a.native.wordSize,a.native.rowSize⟩,lower,cells,?_,index⟩
  intro t alive
  obtain ⟨k,_,empty,headers⟩ := v.argHeaders.observe alive h.args
  obtain rfl := empty (by simp [paths.args])
  exact headers 0

end Lemma.Ir.Execution
