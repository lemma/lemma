module
public import Proofs.ExecutionCells
public import Proofs.Steps.PureIntern
public import Proofs.Steps.Veto
public import Proofs.Steps.Replay

/-! Inspect a memoised outcome. Unresolved comparisons and hits in
the Boolean cell table require neither new ids nor host calls. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lemma.Bytes

variable {M : Type} {host : storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {word cell : Usize} {g : Growth} {capacity : Nat}
  {h : heap.Heap} {nodes : List ir.program.Node} {o : outcome.Outcome} {O : Outcome}

noncomputable def inspectionEvents (capacity : Nat) (g : Growth) (cell word : Usize)
    (h : heap.Heap) (O : Outcome) : List Event :=
  match O.vetoStatus with
  | none => []
  | some b => bareEvents capacity [] g cell word h (.Bool b)

theorem inspection_layout {bits : Nat}
    (room : (h.cells.val.length + 1) * 96 < 2 ^ (bits - 1))
    (cellSize : cell.val ≤ 96) (wordSize : word.val ≤ 8) :
    Addressable bits (inspectionEvents capacity g cell word h O) := by
  unfold inspectionEvents
  split
  · simp [Addressable]
  · exact bare_layout room cellSize wordSize

/-- At most one new cell. A hit returns the original heap, even if a
new cell would exceed the available space. -/
theorem inspection_cell (valid : WfHeap nodes h) (b : Bool)
    (room : h.find (.Bool b) = ok none → h.cells.val.length + 2 ≤ Usize.max) :
    ∃ id out, h.intern (.Bool b) = ok (id,out) ∧ HeapExtends h out ∧ WfHeap nodes out ∧
      out.cells.val.length ≤ h.cells.val.length + 1 ∧ ValueRep nodes out id.val (.bool b) := by
  obtain ⟨hit, find, spec⟩ := spec_imp_exists (find_spec h (.Bool b) valid.inv.index)
  cases hit with
  | some id =>
    obtain ⟨cell, get, view⟩ := spec
    refine ⟨id, h, ?_, heapExtends_refl _, valid, by omega, (valueRep_iff_view get view).mpr rfl⟩
    simp [heap.Heap.intern, find]
  | none =>
    obtain ⟨id, out, run, ext, value⟩ := s1_value_bool valid (room find) b
    exact ⟨id, out, run, ext.1, ext.2.1, ext.2.2.2.1, value⟩

/-- Only a newly required Boolean needs a physical representation of
the two possible reservations. The second observes the result of the first. -/
structure InspectionRoom (capacity : Nat) (g : Growth) (cell word : Usize)
    (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (state : M) (prior : List Event) (h : heap.Heap) (O : Outcome) : Prop where
  indices : ∀ b, O.vetoStatus = some b → h.find (.Bool b) = ok none →
    h.cells.val.length + 2 ≤ Usize.max
  cells : ∀ b, O.vetoStatus = some b → h.find (.Bool b) = ok none →
    g.At host m live cell state prior h.cells
  slots : ∀ b, O.vetoStatus = some b → h.find (.Bool b) = ok none →
    IndexCapacity capacity host m live word h (prior ++ g.push cell.val h.cells.val.length)

/-- A decision may intern one Boolean. The unresolved case returns the same
id and host state. Both paths preserve the entire operand for explanations. -/
def InspectionResult (nodes : List ir.program.Node) (h : heap.Heap)
    (o : outcome.Outcome) (O : Outcome) (state : M) (r : outcome.Outcome)
    (out : heap.Heap) (next : M) : Prop :=
  OutcomeRep nodes out r O.inspectVeto ∧ HeapExtends h out ∧ WfHeap nodes out ∧
  out.cells.val.length ≤ h.cells.val.length + 1 ∧
  (O.HasPresent → r = o ∧ out = h ∧ next = state) ∧
  (match O.vetoStatus with
   | none => r = o ∧ out = h
   | some b => ∃ id, h.intern (.Bool b) = ok (id,out) ∧ r = .Val id)

theorem inspect_veto_checked
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    (valid : WfHeap nodes h) (operand : OutcomeRep nodes h o O)
    (room : InspectionRoom capacity g cell word host m live state prior h O) :
    let history := prior ++ inspectionEvents capacity g cell word h O
    ∃ next, (∃ r out, outcomes.try_inspect_veto host h o state = ok (.Ok r,out,next) ∧
      InspectionResult nodes h o O state r out next ∧ live next history ∧ Passed m history) ∨
      ∃ reason, outcomes.try_inspect_veto host h o state = ok (.Err reason,h,next) ∧
        GrowthStop m history reason := by
  dsimp only
  unfold outcomes.try_inspect_veto inspectionEvents
  rw [veto_status_spec operand,bind_ok]
  cases decision : O.vetoStatus with
  | none =>
    refine ⟨state,.inl ⟨o,h,rfl,?_,by simpa using here,by simpa using passed⟩⟩
    refine ⟨?_,heapExtends_refl _,valid,by omega,fun _ => ⟨rfl,rfl,rfl⟩,by simp [decision]⟩
    simpa [Outcome.inspectVeto, decision] using operand
  | some b =>
    obtain ⟨id,out,run,ext,wf,bound,value⟩ := inspection_cell valid b (room.indices b decision)
    obtain ⟨next,ok | ⟨reason,fail,stop⟩⟩ := bare_same (d := .Bool b) width here passed trivial run
      (room.slots b decision) (room.cells b decision)
    · obtain ⟨call,alive,pass⟩ := ok
      refine ⟨next,.inl ⟨.Val id,out,?_,?_,alive,pass⟩⟩
      · simp [heap.Heap.try_bool,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · refine ⟨?_,ext,wf,bound,?_,?_⟩
        · rw [Outcome.inspectVeto_bool.mpr decision]
          exact .val value
        · intro pending
          rw [Outcome.vetoStatus_none.mpr pending] at decision
          contradiction
        · rw [decision]; exact ⟨id,run,rfl⟩
    · refine ⟨next,.inr ⟨reason,?_,stop⟩⟩
      simp [heap.Heap.try_bool,fail,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

/-- At the verified layouts, granting the requests at their actual prefixes
suffices for a result. This includes arbitrary spare capacity on each vector. -/
theorem inspect_veto_granted
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    (valid : WfHeap nodes h) (operand : OutcomeRep nodes h o O)
    (room : InspectionRoom capacity g cell word host m live state prior h O)
    (size : (h.cells.val.length + 1) * 96 < 2 ^ (m.bits - 1))
    (cellSize : cell.val ≤ 96) (wordSize : word.val ≤ 8)
    (grants : Granted (m.after prior) (inspectionEvents capacity g cell word h O)) :
    let history := prior ++ inspectionEvents capacity g cell word h O
    ∃ next r out, outcomes.try_inspect_veto host h o state = ok (.Ok r,out,next) ∧
      InspectionResult nodes h o O state r out next ∧ live next history ∧ Passed m history := by
  obtain ⟨next, result | ⟨reason, _, failed⟩⟩ :=
    inspect_veto_checked width here passed valid operand room
  · exact ⟨next,result⟩
  · obtain ⟨_,before,n,after,split,denied⟩ :=
      failed.denied passed (inspection_layout size cellSize wordSize)
    have yes : m.grants (prior ++ before) n = true := grants _ _ _ split
    simp [yes] at denied

/-- With both the operand and its inspection already represented, replay
returns the same physical id. It cannot grow either heap vector, even when
the host grants nothing. -/
theorem inspect_veto_replay {r : outcome.Outcome} (valid : WfHeap nodes h)
    (input : OutcomeRep nodes h o O) (recorded : OutcomeRep nodes h r O.inspectVeto)
    (host : storage.Storage M) (state : M) :
    outcomes.try_inspect_veto host h o state = ok (.Ok r,h,state) := by
  unfold outcomes.try_inspect_veto
  rw [veto_status_spec input,bind_ok]
  cases decision : O.vetoStatus with
  | none =>
    have pending := Outcome.vetoStatus_none.mp decision
    rw [Outcome.inspectVeto_unresolved (O.hasPresent_iff_not_allFinal.mp pending)] at recorded
    cases input with
    | val => cases decision
    | @violation v ss ne before =>
      cases recorded with
      | @violation w _ _ after =>
        have same : v = w := UScalar.eq_of_val_eq (valid.inv.sources _ _ _ before after)
        rw [same]
  | some b =>
    rw [Outcome.inspectVeto_bool.mpr decision] at recorded
    cases recorded with
    | @val i _ cell =>
      cases cell with
      | bool stored =>
        have hit := Replay.find_existing (d := .Bool b) (i := i) valid stored rfl
        simp [heap.Heap.try_bool,heap.Heap.try_bare,hit,uncurry,core.result.Result.Insts.CoreOpsTry.branch]

end Lemma.Ir.Execution
