module
public import Proofs.Query.DependencySpace
public import Proofs.Plan.TurnCapacity

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Proofs

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval

variable {M T : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {stride : Usize}

/-- The observations for one vector element type at the storage boundary.
    The host reports the capacity and stride before each reservation. Growth
    is required only for an addressable count above the observed capacity.
    The empty-vector condition applies to the append-only storage used here. -/
structure QueryVector (T : Type) (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (stride : Usize) : Prop where
  observe : ∀ {s prior}, live s prior → ∀ v : alloc.vec.Vec T, ∃ n,
    v.val.length ≤ n ∧ (v.val.length = 0 → n = 0) ∧
    ∀ index, AtCapacity n host m live stride s prior v index

theorem QueryVector.fresh (v : QueryVector T host m live stride) :
    FreshHost T host m live stride := by
  constructor
  · intro s prior here
    obtain ⟨n,_,zero,atN⟩ := v.observe here (alloc.vec.Vec.new _)
    obtain ⟨cap,eq,call⟩ := (atN 0).observed
    have same : cap = 0#usize := by have := zero rfl; scalar_tac
    rwa [same] at call
  · intro s prior here count pos room
    obtain ⟨n,_,zero,atN⟩ := v.observe here (alloc.vec.Vec.new _)
    rw [zero rfl] at atN
    exact (atN (count.val - 1)).grow count (by omega) pos room

theorem QueryVector.batch (v : QueryVector T host m live stride)
    {s : M} {prior : List Event} (here : live s prior) (dst : alloc.vec.Vec T) (index : Nat) :
    ∃ n, AtCapacity n host m live stride s prior dst index := by
  obtain ⟨n,_,_,atN⟩ := v.observe here dst
  exact ⟨n,atN index⟩

/-- Select the growth schedule for this invocation only. Equal event
    histories need not identify a unique allocator state. -/
theorem QueryVector.slots (v : QueryVector T host m live stride) :
    SlotsAt T host m live stride := by
  intro s prior dst here
  obtain ⟨n,enough,zero,atN⟩ := v.observe here dst
  let atState := fun a xs => live a xs ∧ (xs = prior → a = s)
  have obs : ∀ {a}, atState a prior → BufferAt host m atState stride a prior dst := by
    rintro a ⟨_,same⟩
    obtain rfl := same rfl
    have atWrite := atN dst.val.length
    refine ⟨n,enough,zero,atWrite.observed,?_⟩
    intro count eq lt fits
    obtain ⟨next,run,resume⟩ := atWrite.grow count eq lt fits
    refine ⟨next,run,fun paid => ⟨resume paid,?_⟩⟩
    intro bad
    have := congrArg List.length bad
    simp at this
  obtain ⟨g,good⟩ := BufferAt.schedule (live := atState)
    (fun ha hb => (ha.2 rfl).trans (hb.2 rfl).symm) obs
  have write := good (state := s) ⟨here,fun _ => rfl⟩
  refine ⟨g,write.observed,?_⟩
  intro count eq lt fits
  obtain ⟨next,run,resume⟩ := write.grow count eq lt fits
  exact ⟨next,run,fun paid => (resume paid).1⟩

end Lemma.Ir.Execution
