module
public import Proofs.Query.HostSpaceMachine

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval Lemma.Size QueryLists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {s : M} {prior : List Event} {h : heap.Heap}

/-- Forwarding may push several places. Capacities for these successive
    appends agree with a single growth schedule along that history.
    This condition concerns layout only, without prescribing grants. -/
def ForwardLayout (runtime : StrictHost host m live) : Prop :=
  ∀ {s prior}, live s prior → ∃ g : Growth, ∀ t (v : alloc.vec.Vec outcome.Place),
    live t (prior ++ forwardReads g runtime.place.val v.val.length) →
    ∃ cap : Usize, cap.val = g.capacity v.val.length ∧
      host.layout false t v = ok ((cap,runtime.place),v)

namespace StrictHost

variable (runtime : StrictHost host m live)
    (passes : ∀ {s prior}, live s prior → Passed m prior)

include passes in
theorem referenceBuffers (layout : ForwardLayout runtime) (here : live s prior)
    (room : h.cells.val.length + 2 ≤ Usize.max) : ReferenceSupply host m s prior h live := by
  constructor
  · intro d kind
    obtain ⟨g,cap,cell⟩ := runtime.collect.bare d here (passes here) room
    exact ⟨⟨live,here,g,cap,runtime.cell,runtime.word,runtime.collect.cellSize,
      runtime.collect.wordSize,cell⟩,fun h => h⟩
  · obtain ⟨g,schedule⟩ := layout here
    refine ⟨⟨live,here,g,runtime.place,runtime.placeSize,?_⟩,fun h => h⟩
    intro t v events alive
    obtain ⟨growth,seen⟩ := runtime.reads v alive
    obtain ⟨cap,eq,call⟩ := schedule t v alive
    obtain ⟨old,orig,run⟩ := seen.observed
    rw [call] at run
    have same : cap = old := by simpa using run
    change AtCapacity (g.capacity v.val.length) _ _ _ _ _ _ _
    rw [← eq,same,orig]
    exact seen

include runtime passes in
theorem literalBuffers (here : live s prior) (room : h.cells.val.length + 2 ≤ Usize.max)
    {d length limit} (shape : Literal d length limit) :
    ∃ b : LiteralBuffers host m s prior h d length, ∀ {t xs}, b.live t xs → live t xs := by
  have simple (draft : heap.Draft) : ∃ b : LiteralBuffers host m s prior h draft none, ∀ {t xs}, b.live t xs → live t xs := by
    obtain ⟨g,cap,cell⟩ := runtime.magnitudes.bare draft here (passes here) room
    exact ⟨⟨live,here,g,cap,0,0,runtime.cell,runtime.word,runtime.header,4#usize,
      runtime.magnitudes.cellSize,runtime.magnitudes.wordSize,runtime.magnitudes.headerSize,
      runtime.magnitudes.itemSize,by simp,cell⟩,fun h => h⟩
  cases shape with
  | boolean | small | ratio => exact simple _
  | words range bound =>
    obtain ⟨g,cap,a,b,chunk,cell⟩ :=
      runtime.magnitudes.payload (word_payload range) here (passes here) room
    exact ⟨⟨live,here,g,cap,a,b,runtime.cell,runtime.word,runtime.header,4#usize,
      runtime.magnitudes.cellSize,runtime.magnitudes.wordSize,runtime.magnitudes.headerSize,
      runtime.magnitudes.itemSize,fun miss _ eq => Option.some.inj eq ▸ chunk miss,cell⟩,fun h => h⟩

include runtime passes in
theorem inspectionBuffers (here : live s prior) (room : h.cells.val.length + 2 ≤ Usize.max)
    (keep : Bool) (answer : Option Outcome) :
    ∃ b : InspectionBuffers host m s prior h keep answer, ∀ {t xs}, b.live t xs → live t xs := by
  let events := prior ++ inspectionReads keep runtime.place
  have cell : ∃ g cap, ∀ O, answer = some O → ∀ t, live t events →
      InspectionRoom cap g runtime.cell runtime.word host m live t events h O := by
    by_cases active : ∃ t O b, live t events ∧ answer = some O ∧ O.vetoStatus = some b
    · obtain ⟨t,O,b,alive,eq,status⟩ := active
      obtain ⟨g,cap,physical⟩ := runtime.collect.bare (.Bool b) alive (passes alive) room
      refine ⟨g,cap,?_⟩
      intro A same u valid
      obtain rfl := Option.some.inj (same.symm.trans eq)
      refine ⟨fun _ _ _ => room,?_,?_⟩
      · intro k found miss
        obtain rfl := Option.some.inj (found.symm.trans status)
        simpa using physical.cells miss u (by simpa using valid)
      · intro k found miss
        obtain rfl := Option.some.inj (found.symm.trans status)
        simpa using physical.slots miss
    · obtain ⟨growth,observed⟩ := runtime.reads (alloc.vec.Vec.new _) here
      refine ⟨growth,0,?_⟩
      intro O eq t alive
      have impossible : ∀ b, O.vetoStatus ≠ some b :=
        fun b status => active ⟨t,O,b,alive,eq,status⟩
      exact ⟨fun b hit => (impossible b hit).elim,fun b hit => (impossible b hit).elim,
        fun b hit => (impossible b hit).elim⟩
  obtain ⟨g,cap,result⟩ := cell
  exact ⟨⟨live,here,cap,g,runtime.cell,runtime.word,runtime.place,runtime.collect.cellSize,
    runtime.collect.wordSize,runtime.placeSize,
    ⟨fun _ _ _ => ⟨⟨0#usize,rfl,runtime.places.layout here⟩,
      fun count _ => runtime.places.grow here count⟩,result⟩⟩,fun h => h⟩

end StrictHost

def DependencyMachine.ofStrict (width : m.bits = Usize.numBits)
    (runtime : StrictHost host m live) (keyed : KeyRowsHost host m live)
    (table : TableHost host m live) (passes : ∀ {s prior}, live s prior → Passed m prior)
    (layout : ForwardLayout runtime) : DependencyMachine host m live :=
  ⟨width,runtime,keyed,table,fun here _ => runtime.referenceBuffers passes layout here,
    (fun here _ => runtime.literalBuffers passes here),
    (fun here _ => runtime.inspectionBuffers passes here)⟩

end Lemma.Ir.Execution
