module
public import Proofs.Plan.CheckedStorage

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec plan.typing

variable {M T : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {s : InferenceLayout} {stride : Usize}

/-- A physical capacity observed at a single write. Each of these vectors
starts empty and grows by appending. Popping a frame leaves its slot in the vector. -/
def BufferAt (host : eval.storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (stride : Usize) (state : M) (prior : List Event) (v : alloc.vec.Vec T) : Prop :=
  ∃ n, v.val.length ≤ n ∧ (v.val.length = 0 → n = 0) ∧
    AtCapacity n host m live stride state prior v

/-- Only the capacity at the observed length is used. This schedule gives
that capacity even if a different vector of the same length has no spare slots. -/
private def atWrite (n : Nat) : Growth where
  capacity k := if k = 0 then 0 else max k n
  fresh := rfl
  enough k := by split <;> omega
  reuse k := by split <;> split <;> omega

theorem BufferAt.schedule {prior : List Event} {v : alloc.vec.Vec T}
    (unique : ∀ {a b}, live a prior → live b prior → a = b)
    (observed : ∀ {state}, live state prior → BufferAt host m live stride state prior v) :
    ∃ g : Growth, ∀ {state}, live state prior → g.At host m live stride state prior v := by
  by_cases active : ∃ state, live state prior
  · obtain ⟨state,here⟩ := active
    obtain ⟨n,enough,fresh,write⟩ := observed here
    refine ⟨atWrite n,?_⟩
    intro next alive
    have eq : (atWrite n).capacity v.val.length = n := by
      simp only [atWrite]
      split
      · exact (fresh (by assumption)).symm
      · exact max_eq_right enough
    unfold Growth.At
    rw [eq,unique alive here]
    exact write
  exact ⟨atWrite 0,fun h => False.elim (active ⟨_,h⟩)⟩

theorem BufferAt.of_schedule {state : M} {prior : List Event} {v : alloc.vec.Vec T}
    {g : Growth} (write : g.At host m live stride state prior v) :
    BufferAt host m live stride state prior v :=
  ⟨_,g.enough _,fun empty => by rw [empty,g.fresh],write⟩

/-- Inference needs no growth policy shared by all frames or memo rows.
A lookup that finds a row observes only that row. -/
structure TurnBuffers (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (s : InferenceLayout) : Prop extends StepHost host m live s where
  frames : ∀ {state prior} stack, live state prior →
    BufferAt (T := plan.typing.Frame) host m live s.frame state prior stack
  operands : ∀ {state prior} (parent : plan.typing.Frame), live state prior →
    BufferAt host m live s.operand state prior parent.kids
  results : ∀ {state prior} (memo : TypeMemo) (x : Usize), live state prior →
    match keyGet memo.index x.val 0 0 with
    | none => BufferAt host m live s.result state prior
        (alloc.vec.Vec.new (Usize × Option ir.syntax.Ty))
    | some i => ∀ v, memo.rows.val[i]? = some v → BufferAt host m live s.result state prior v
  rows : ∀ {state prior} (memo : TypeMemo), live state prior →
    BufferAt host m live s.row state prior memo.rows
  entries : ∀ {state prior} (memo : TypeMemo), live state prior →
    BufferAt host m live s.entry state prior memo.index.entries

theorem TurnBuffers.turn (physical : TurnBuffers host m live s)
    (unique : ∀ {prior a b}, live a prior → live b prior → a = b) :
    TurnHost host m live s := by
  refine ⟨physical.toStepHost,fun _ stack => BufferAt.schedule unique (physical.frames stack),
    fun _ parent => BufferAt.schedule unique (physical.operands parent),?_,
    fun _ memo => BufferAt.schedule unique (physical.rows memo),
    fun _ memo => BufferAt.schedule unique (physical.entries memo)⟩
  intro prior memo x
  have observed := fun {state} (alive : live state prior) => physical.results memo x alive
  unfold resultSpace
  cases key : keyGet memo.index x.val 0 0 with
  | none =>
    rw [key] at observed
    obtain ⟨g,fits⟩ := BufferAt.schedule unique observed
    exact ⟨{s.memo with results := fun _ => g},fits⟩
  | some i =>
    rw [key] at observed
    cases slot : memo.rows.val[i]? with
    | none =>
      refine ⟨s.memo,?_⟩
      intro state alive v atRow
      rw [slot] at atRow
      contradiction
    | some v =>
      obtain ⟨g,fits⟩ := BufferAt.schedule (v := v) (prior := prior) unique
        (fun h => observed h v slot)
      refine ⟨{s.memo with results := fun _ => g},?_⟩
      intro state alive row atRow
      rw [slot,Option.some.injEq] at atRow
      subst row
      exact fits alive

theorem TurnHost.buffers (physical : TurnHost host m live s) : TurnBuffers host m live s := by
  refine ⟨physical.toStepHost,?_,?_,?_,?_,?_⟩
  · intro state prior stack here
    obtain ⟨g,h⟩ := physical.frames prior stack
    exact BufferAt.of_schedule (g := g) (h here)
  · intro state prior parent here
    obtain ⟨g,h⟩ := physical.operands prior parent
    exact BufferAt.of_schedule (g := g) (h here)
  · intro state prior memo x here
    obtain ⟨g,h⟩ := physical.results prior memo x
    specialize h here
    unfold resultSpace at h
    cases key : keyGet memo.index x.val 0 0 with
    | none =>
      rw [key] at h
      exact BufferAt.of_schedule (g := g.results memo.rows.val.length) h
    | some i =>
      rw [key] at h
      intro v slot
      exact BufferAt.of_schedule (g := g.results i) (h v slot)
  · intro state prior memo here
    obtain ⟨g,h⟩ := physical.rows prior memo
    exact BufferAt.of_schedule (g := g) (h here)
  · intro state prior memo here
    obtain ⟨g,h⟩ := physical.entries prior memo
    exact BufferAt.of_schedule (g := g) (h here)

end Lemma.Link.PlanRoom
