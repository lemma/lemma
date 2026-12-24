module
public import Proofs.Admission.Dimensions
public import Proofs.Plan.IndexStorage
public import Proofs.Plan.ExpressionStorage
public import Proofs.Plan.TypeStart
public import Proofs.ExecutionFresh
public import Proofs.ExecutionInputPath
public import Proofs.Table.Insert

/-! The host of structural validation on one machine and one history, the shape of a checked
call that returns, and the host calls that every stage of `plan::admission::validate` makes. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.Admission
open HeapSpec PlanRoom

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {s : InferenceLayout} {entry : Usize} {g : Growth}

/-- One machine and one history answer for every vector that validation reserves: the vectors of
the dimension computation and of the limbs, the entries and the slots of the key tables, the
sizes and the marks of the targets. -/
structure ValidationHost (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (s : InferenceLayout) (entry : Usize) (g : Growth) : Prop where
  observed : ObservedHost host m live s
  index : IndexHost host m live s.word entry g
  wide : FreshHost U64 host m live 8#usize
  flags : FreshHost Bool host m live 1#usize

/-- The end of a checked call that started at the history `prior`. A granted result is at a
live state whose history extends `prior` by the requests of the call, the machine passed that
history, and `post` holds of the value. A stop is a request that the machine does not pass. -/
def EndsAt (m : Machine) (live : M → List Event → Prop) (prior : List Event) {α : Type}
    (result : core.result.Result α eval.storage.Stop) (state : M) (post : α → Prop) : Prop :=
  ∃ events : List Event,
    (∀ value, result = .Ok value →
      live state (prior ++ events) ∧ Passed m (prior ++ events) ∧ post value) ∧
    ∀ reason, result = .Err reason → GrowthStop m (prior ++ events) reason

theorem EndsAt.granted {α : Type} {value : α} {events : List Event} {post : α → Prop}
    (alive : live state (prior ++ events)) (passed : Passed m (prior ++ events))
    (holds : post value) : EndsAt m live prior (.Ok value) state post :=
  ⟨events,fun _ eq => (by cases eq; exact ⟨alive,passed,holds⟩),fun _ eq => (by cases eq)⟩

/-- A call that makes no request ends where it started. -/
theorem EndsAt.here {α : Type} {value : α} {post : α → Prop}
    (alive : live state prior) (passed : Passed m prior) (holds : post value) :
    EndsAt m live prior (.Ok value) state post :=
  EndsAt.granted (events := []) (by simpa using alive) (by simpa using passed) holds

theorem EndsAt.opened {α : Type} {value : α} {post : α → Prop}
    (h : EndsAt m live prior (.Ok value) state post) :
    ∃ events, live state (prior ++ events) ∧ Passed m (prior ++ events) ∧ post value := by
  obtain ⟨events,granted,_⟩ := h
  exact ⟨events,granted value rfl⟩

/-- A granted call keeps its end when another value is returned at the same state. -/
theorem EndsAt.kept {α β : Type} {value : α} {other : β} {post : α → Prop} {after : β → Prop}
    (h : EndsAt m live prior (.Ok value) state post) (holds : post value → after other) :
    EndsAt m live prior (.Ok other) state after := by
  obtain ⟨events,alive,passed,was⟩ := h.opened
  exact EndsAt.granted alive passed (holds was)

/-- A stop is passed on: neither the state nor the type of the value matters. -/
theorem EndsAt.stopped {α β : Type} {reason : eval.storage.Stop} {other : M}
    {post : α → Prop} {after : β → Prop}
    (h : EndsAt m live prior (.Err reason : core.result.Result α eval.storage.Stop) state post) :
    EndsAt m live prior (.Err reason : core.result.Result β eval.storage.Stop) other after := by
  obtain ⟨events,_,stop⟩ := h
  exact ⟨events,fun _ eq => (by cases eq),fun _ eq => (by cases eq; exact stop _ rfl)⟩

/-- The end of a call that started later is an end from the earlier history. -/
theorem EndsAt.extend {α : Type} {result : core.result.Result α eval.storage.Stop}
    {events : List Event} {post : α → Prop}
    (h : EndsAt m live (prior ++ events) result state post) :
    EndsAt m live prior result state post := by
  obtain ⟨more,granted,stop⟩ := h
  have eq : prior ++ (events ++ more) = prior ++ events ++ more :=
    (List.append_assoc prior events more).symm
  refine ⟨events ++ more,?_,?_⟩
  · intro value yes
    rw [eq]
    exact granted value yes
  · intro reason err
    rw [eq]
    exact stop reason err

theorem EndsAt.mono {α : Type} {result : core.result.Result α eval.storage.Stop}
    {post after : α → Prop} (h : EndsAt m live prior result state post)
    (holds : ∀ value, result = .Ok value → post value → after value) :
    EndsAt m live prior result state after := by
  obtain ⟨events,granted,stop⟩ := h
  refine ⟨events,?_,stop⟩
  intro value yes
  obtain ⟨alive,passed,was⟩ := granted value yes
  exact ⟨alive,passed,holds value yes was⟩

/-- A loop of host calls ends as its last step does. Each step that continues does so at a live
state of the history that its requests extend, keeps `inv`, and makes `measure` smaller. -/
theorem host_loop {S R α : Type} {body : S → Result (ControlFlow S R)} (at_ : S → M)
    (measure : S → Nat) (inv : S → Prop) (answer : R → core.result.Result α eval.storage.Stop)
    (last : R → M) (post : R → α → Prop)
    (advance : ∀ (s : S) (prior : List Event), live (at_ s) prior → Passed m prior → inv s →
      body s ⦃ flow => match flow with
        | .cont t => ∃ events, live (at_ t) (prior ++ events) ∧ Passed m (prior ++ events) ∧
            inv t ∧ measure t < measure s
        | .done r => EndsAt m live prior (answer r) (last r) (post r) ⦄)
    {s : S} {prior : List Event} (here : live (at_ s) prior) (paid : Passed m prior)
    (start : inv s) :
    loop body s ⦃ r => EndsAt m live prior (answer r) (last r) (post r) ⦄ := by
  rw [loop]
  obtain ⟨flow,call,h⟩ := spec_imp_exists (advance s prior here paid start)
  rw [call,bind_ok]
  cases flow with
  | done r => rw [spec_ok]; exact h
  | cont t =>
    obtain ⟨events,alive,passed,kept,less⟩ := h
    exact spec_mono (host_loop at_ measure inv answer last post advance alive passed kept)
      fun _ ended => EndsAt.extend ended
termination_by measure s

/-- The `?` operator goes on with an answer. -/
theorem branch_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok x : core.result.Result α eval.storage.Stop) =
      ok (.Continue x) := rfl

theorem branch_err {α : Type} (reason : eval.storage.Stop) :
    core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Err reason : core.result.Result α eval.storage.Stop) =
      ok (.Break (.Err reason)) := rfl

/-- The `?` operator returns the reason of a stop unchanged. -/
theorem residual_err (α : Type) (reason : eval.storage.Stop) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame eval.storage.Stop) (.Err reason) = ok (.Err reason) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

theorem growthStop_of_write {history : List Event} {reason : eval.storage.Stop}
    (stop : SC.WriteStop m history reason) : GrowthStop m history reason := by
  obtain ⟨bytes,⟨rfl,failed⟩ | ⟨rfl,failed⟩⟩ := stop <;> exact ⟨bytes,failed⟩

/-- A reservation of a new vector returns. A granted request for at least one element is below
half of the address space. -/
theorem reserve_ends {T : Type} {stride : Usize} (fresh : FreshHost T host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (count : Usize) :
    eval.storage.reserve host state (alloc.vec.Vec.new T) count ⦃ r =>
      r.2.2 = alloc.vec.Vec.new T ∧
      EndsAt m live prior r.1 r.2.1
        (fun _ => count.val ≠ 0 → count.val * stride.val < 2 ^ (m.bits - 1)) ⦄ := by
  obtain ⟨⟨out,next,v⟩,call,same,status⟩ := spec_imp_exists
    (fresh_reserve_checked fresh count here paid width)
  rw [call,spec_ok]
  refine ⟨same,freshEvents count.val stride.val,?_,?_⟩
  · intro value granted
    cases out with
    | Err reason => simp at granted
    | Ok u =>
      obtain ⟨alive,passed,_⟩ := status
      exact ⟨alive,passed,fun positive =>
        Passed.layout passed (n := count.val * stride.val) (by simp [freshEvents,positive])⟩
  · intro reason stopped
    cases out with
    | Ok u => simp at stopped
    | Err why =>
      obtain rfl : why = reason := by simpa using stopped
      exact growthStop_of status.1 (by simpa using status.2 [])

/-- The sizes of a table of `count` entries. After a grant four times the count is a word. -/
theorem reserve_sizes (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) (count : Usize) :
    eval.storage.reserve host state (alloc.vec.Vec.new U64) count ⦃ r =>
      r.2.2 = alloc.vec.Vec.new U64 ∧
      EndsAt m live prior r.1 r.2.1 (fun _ => 4 * count.val ≤ Usize.max) ⦄ := by
  have width := physical.observed.width
  refine spec_mono (reserve_ends physical.wide width here paid count) ?_
  rintro ⟨out,next,v⟩ ⟨same,ended⟩
  refine ⟨same,ended.mono ?_⟩
  intro _ _ room
  by_cases zero : count.val = 0
  · omega
  have fits := room zero
  have lim : Usize.max = 2 ^ m.bits - 1 := by simp [width,Usize.max,Usize.numBits]
  have bits : m.bits = 32 ∨ m.bits = 64 := by
    rw [width,Usize.numBits,UScalarTy.Usize_numBits_eq]
    exact System.Platform.numBits_eq
  change count.val * 8 < 2 ^ (m.bits - 1) at fits
  rcases bits with eq | eq <;> rw [eq] at fits lim <;> omega

theorem reserve_flags (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) (count : Usize) :
    eval.storage.reserve host state (alloc.vec.Vec.new Bool) count ⦃ r =>
      r.2.2 = alloc.vec.Vec.new Bool ∧ EndsAt m live prior r.1 r.2.1 (fun _ => True) ⦄ := by
  refine spec_mono (reserve_ends physical.flags physical.observed.width here paid count) ?_
  rintro ⟨out,next,v⟩ ⟨same,ended⟩
  exact ⟨same,ended.mono fun _ _ _ => trivial⟩

theorem reserve_words (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) (count : Usize) :
    eval.storage.reserve host state (alloc.vec.Vec.new Usize) count ⦃ r =>
      r.2.2 = alloc.vec.Vec.new Usize ∧ EndsAt m live prior r.1 r.2.1 (fun _ => True) ⦄ := by
  refine spec_mono (reserve_ends physical.observed.words physical.observed.width here paid count) ?_
  rintro ⟨out,next,v⟩ ⟨same,ended⟩
  exact ⟨same,ended.mono fun _ _ _ => trivial⟩

/-- A new key table returns: the table of `KeyTable::new`, or a stop. -/
theorem try_new_ends (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) :
    eval.table.KeyTable.try_new host state ⦃ r =>
      EndsAt m live prior r.1 r.2 (fun t => eval.table.KeyTable.new = ok t) ⦄ := by
  obtain ⟨table,direct,_⟩ := spec_imp_exists TableSpec.new_spec
  obtain ⟨next,⟨call,alive,passed⟩ | ⟨reason,call,stop⟩⟩ :=
    checked_new_index physical.observed.words here paid physical.observed.width direct
  · rw [call,spec_ok]
    refine ⟨typeStart s.word.val,?_,?_⟩
    · intro t eq
      obtain rfl : table = t := by simpa using eq
      exact ⟨alive,passed,direct⟩
    · intro why eq
      simp at eq
  · rw [call,spec_ok]
    refine ⟨typeStart s.word.val,?_,?_⟩
    · intro t eq
      simp at eq
    · intro why eq
      obtain rfl : reason = why := by simpa using eq
      exact growthStop_of_write stop

/-- An insert into a well formed table returns: the table of `KeyTable::insert`, or a stop.
A new key needs one more entry than there are to be counted. -/
theorem try_insert_ends (physical : ValidationHost host m live s entry g)
    (here : live state prior) (paid : Passed m prior) {e : eval.table.KeyTable}
    (wf : WfKeyTable e) (key : Usize × Usize × Usize) (value : Usize)
    (room : (∀ x ∈ e.entries.val, x.key ≠ key) → e.entries.val.length + 1 ≤ Usize.max) :
    eval.table.KeyTable.try_insert host e key value state ⦃ r =>
      EndsAt m live prior r.1 r.2.2 (fun added =>
        TableSpec.Inserted e key value (added,r.2.1) ∧ WfKeyTable r.2.1) ⦄ := by
  obtain ⟨⟨added,out⟩,ordinary,effect,valid⟩ := spec_imp_exists
    (TableSpec.insert_spec' e key value wf room)
  obtain ⟨next,⟨call,alive,passed⟩ | ⟨reason,call,stop⟩⟩ :=
    try_insert_same physical.index here paid ordinary
  · rw [call,spec_ok]
    refine ⟨keyInsertEvents g entry s.word e key,?_,?_⟩
    · intro b eq
      obtain rfl : added = b := by simpa using eq
      exact ⟨alive,passed,effect,valid⟩
    · intro why eq
      simp at eq
  · rw [call,spec_ok]
    refine ⟨keyInsertEvents g entry s.word e key,?_,?_⟩
    · intro b eq
      simp at eq
    · intro why eq
      obtain rfl : reason = why := by simpa using eq
      exact stop

/-- The program with the same measures and nothing else. -/
def measuresOnly (p : ir.program.Program) : ir.program.Program :=
  { exprs := ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩,
    definitions := alloc.vec.Vec.new _, measures := p.measures, root := 0#usize }

/-- The dimension of a measure reads the measures only. -/
theorem try_dim_measures
    (a : plan.premises.TableBuffer M (alloc.vec.Vec (Usize × plan.measures.Wide)))
    (b : plan.reports.MeasureBuffer M) (c : plan.premises.TableBuffer M (Usize × I64))
    (state : M) (p : ir.program.Program) (i : Usize) :
    plan.measures.try_dim a b c state (measuresOnly p) i = plan.measures.try_dim a b c state p i :=
  rfl

/-- A program with valid factors has a representation of its measures. -/
theorem measures_rep {p : ir.program.Program} {ms : List MeasureDecl}
    (rep : List.Forall₂ MeasureDeclRep p.measures.val ms) :
    ProgramRep (measuresOnly p) (Program.mk [] ms 0) := by
  refine ⟨?_, rep, rfl, by show (0 : Nat) < nameLimit; unfold nameLimit; omega⟩
  simp [measuresOnly]

end Lemma.Link.Admission
