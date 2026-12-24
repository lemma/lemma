module
public import Proofs.Query.HostSpaceVector

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval Lemma.Size QueryLists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}

/-- Shared evaluator operations. A dependency step has no stack frame to
    resume, and returns ownership of its paid history to the visitor. -/
structure DependencyMachine (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) where
  width : m.bits = Usize.numBits
  strict : StrictHost host m live
  keyed : KeyRowsHost host m live
  table : TableHost host m live
  reference : ∀ {s prior}, live s prior → ∀ h : heap.Heap,
    h.cells.val.length + 2 ≤ Usize.max → ReferenceSupply host m s prior h live
  literal : ∀ {s prior}, live s prior → ∀ h : heap.Heap, h.cells.val.length + 2 ≤ Usize.max →
    ∀ {d length limit}, Literal d length limit → ∃ b : LiteralBuffers host m s prior h d length, ∀ {t xs}, b.live t xs → live t xs
  inspect : ∀ {s prior}, live s prior → ∀ h : heap.Heap, h.cells.val.length + 2 ≤ Usize.max →
    ∀ keep answer, ∃ b : InspectionBuffers host m s prior h keep answer, ∀ {t xs}, b.live t xs → live t xs

theorem DependencyMachine.steps (b : DependencyMachine host m live)
    (s : M) (xs : List Event) (here : live s xs) : StepSupply host m s xs live :=
  ⟨⟨live,_,_,_,_,here,fun h => h,b.strict.collect⟩,⟨live,here,fun h => h,⟨b.keyed⟩,⟨b.table⟩⟩,
    ⟨live,here,fun h => h,⟨b.strict⟩⟩,⟨live,_,_,_,_,here,fun h => h,b.strict.arguments⟩,
    b.reference here,b.literal here,b.inspect here⟩

/-- Element sizes are reported by the host. A vector header and its
    elements have separate strides. -/
structure DependencyAbi where
  record : Usize
  row : Usize
  reach : Usize
  pair : Usize
  way : Usize
  lane : Usize
  factor : Usize
  rep : Usize
  dense : Usize
  candidate : Usize
  key : Usize
  link : Usize
  laneSize : lane.val ≤ 96
  factorSize : factor.val ≤ 96

structure DependencyVectors (b : DependencyMachine host m live) (a : DependencyAbi) : Prop where
  places : QueryVector outcome.Place host m live b.strict.place
  flags : QueryVector Bool host m live 1#usize
  records : QueryVector query.table.Record host m live a.record
  headers : QueryVector (alloc.vec.Vec outcome.Place) host m live a.row
  reached : QueryVector query.world.Reached host m live a.reach
  pairs : QueryVector (Usize × Option outcome.Place) host m live a.pair
  ways : QueryVector query.ways.Way host m live a.way
  walks : QueryVector query.world.Walk host m live a.lane
  factors : QueryVector (Usize × Usize × Usize) host m live a.factor
  reps : QueryVector query.table.Rep host m live a.rep
  entries : QueryVector outcome.Entry host m live a.dense
  candidates : QueryVector Candidate host m live a.candidate
  keys : QueryVector query.machine.KeySet host m live a.key
  links : QueryVector (Option query.ways.Link) host m live a.link

namespace DependencyVectors
variable {b : DependencyMachine host m live} {a : DependencyAbi}

theorem recordsHost (v : DependencyVectors b a) :
    RecordHost host m live b.strict.word b.strict.entry b.strict.place 1#usize a.record a.row :=
  ⟨b.width,b.strict.merge,b.strict.reads,v.flags.slots,v.records.slots,v.headers.slots⟩

def walk (v : DependencyVectors b a) :
    WalkHost host m live b.strict.word b.strict.entry b.strict.place 1#usize a.record a.row
      a.reach a.pair a.way :=
  ⟨v.recordsHost,b.strict,v.reached.slots,v.pairs.slots,v.ways.slots⟩

theorem retry (v : DependencyVectors b a) :
    RetryHost host m live b.strict.word b.strict.entry b.strict.place 1#usize a.record a.row a.rep :=
  ⟨v.recordsHost,v.reps.slots,b.strict.places,fun here dst src => v.places.batch here dst (dst.val.length + src.val.length - 1)⟩

def lists (v : DependencyVectors b a) :
    ListHost host m live b.strict.word b.strict.place a.dense b.strict.value :=
  ⟨b.strict.cell,b.strict.header,b.strict.stride,a.rep,1#usize,a.candidate,
    b.strict.collect,b.strict.places,b.strict.reads,v.reps.slots,v.flags.slots,
    v.candidates.slots,b.strict.outcomes,v.entries.slots,b.strict.magnitudes.fresh⟩

def dispatch (v : DependencyVectors b a) (π : Place) :
    DispatchHost host m live b.strict.word b.strict.place a.dense b.strict.value b.strict.entry π :=
  ⟨⟨b.strict.idSlots,b.strict.reads,v.entries.slots,b.strict.merge.slots,b.strict.outcomes⟩,
    b.strict,b.strict.merge,v.entries.fresh,b.width,b.steps⟩

end DependencyVectors
end Lemma.Ir.Execution
