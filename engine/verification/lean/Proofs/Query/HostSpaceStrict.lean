module
public import Proofs.Query.HostSpaceCollector
public import Proofs.Query.HostSpaceMeasure

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval Lemma.Size QueryLists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}

    {s : InferenceLayout}

/-- The evaluator shares the planner's words, entries, headers, dimensions
    and types. Strict type writes require the tighter type size. -/
structure StrictAbi (s : InferenceLayout) where
  native : s.Native
  expected : s.copies.sizes.binder ≤ 96
  cell : Usize
  place : Usize
  value : Usize
  enclosing : Usize
  argument : Usize
  rational : Usize
  wide : Usize
  known : Usize
  found : Usize
  step : Usize
  fact : Usize
  placeSize : place.val ≤ 16
  valueSize : value.val ≤ 16
  enclosingSize : enclosing.val ≤ 16
  argumentSize : argument.val ≤ 16
  rationalSize : rational.val ≤ 64
  wideSize : wide.val ≤ 32
  knownSize : known.val ≤ 96
  foundSize : found.val ≤ 96
  stepSize : step.val ≤ 96
  factSize : fact.val ≤ 96

structure StrictVectors (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (a : StrictAbi s) : Prop extends InferenceVectors host m live s where
  width : m.bits = Usize.numBits
  heapStorage : HeapVectors host m live a.cell s.word
  pairs : QueryVector (Usize × Usize) host m live s.rankPair
  wide : QueryVector (Usize × I128) host m live a.wide
  words : QueryVector U32 host m live 4#usize
  entries : QueryVector table.KeyEntry host m live s.entry
  steps : QueryVector (Usize × Usize × heap.Seg) host m live a.step
  facts : QueryVector paths.PathFacts host m live a.fact
  places : QueryVector outcome.Place host m live a.place
  values : QueryVector outcome.Outcome host m live a.value
  known : QueryVector given.KnownPath host m live a.known
  found : QueryVector paths.Found host m live a.found
  args : QueryVector heap.Arg host m live a.argument
  enclosing : QueryVector heap.Enclosing host m live a.enclosing
  exponents : QueryVector I64 host m live 8#usize
  rationals : QueryVector math.rationals.Rational host m live a.rational
  idHeaders : QueryVector (alloc.vec.Vec Usize) host m live s.row
  argHeaders : QueryVector (alloc.vec.Vec heap.Arg) host m live s.row
  wordHeaders : QueryVector (alloc.vec.Vec U32) host m live s.row
  dimHeaders : QueryVector (alloc.vec.Vec (Usize × I64)) host m live s.row
  enclosingHeaders : QueryVector (alloc.vec.Vec heap.Enclosing) host m live s.row

namespace StrictVectors
variable {a : StrictAbi s}

def intake (v : StrictVectors host m live a) : PathsSpec.IntakeHost host m live :=
  ⟨s.word,a.step,a.fact,s.entry,v.width,v.heapStorage.words.fresh,
    fun dst here => v.steps.batch here dst dst.val.length,
    fun dst here => v.facts.batch here dst dst.val.length,
    fun t here => v.entries.slots t.entries here⟩

theorem dimension (v : StrictVectors host m live a) : F1.DimensionHost host m live :=
  ⟨⟨s,a.native,v.toInferenceVectors.observed v.width v.heapStorage.words v.words.fresh v.pairs.fresh⟩,
    ⟨a.wide,a.wideSize,v.wide.fresh⟩⟩

def junction (v : StrictVectors host m live a) : JunctionHost host m live :=
  let ids := v.heapStorage.words
  ⟨a.place,a.value,a.cell,s.word,s.row,s.word,s.entry,a.placeSize,a.valueSize,
    v.places.slots,v.values.slots,
    ⟨a.native.wordSize,a.native.entrySize,ids.fresh,v.entries.slots,ids.slots⟩,
    v.heapStorage.collector heap.Heap.ids v.idHeaders ids a.native.rowSize a.native.wordSize⟩

noncomputable def strict (v : StrictVectors host m live a) : StrictHost host m live :=
  let caps := v.heapStorage
  let row := a.native.rowSize
  let dims := v.dimensions.choose_spec
  let ty := v.binders.choose_spec
  ⟨v.junction,a.enclosing,v.dimension,v.intake,
    ⟨a.native.wordSize,a.native.entrySize,a.stepSize,a.factSize⟩,
    a.known,a.knownSize,v.known.slots,a.found,a.foundSize,v.found.slots,
    a.argument,caps.collector heap.Heap.args v.argHeaders v.args row a.argumentSize,
    caps.collector heap.Heap.words v.wordHeaders v.words row (by decide),
    a.rational,a.rationalSize,v.exponents.fresh,v.rationals.fresh,
    v.dimensions.choose,le_trans (le_of_eq dims.1) s.copies.dimension,
    fun h count here _ => dims.2.chunks v.dimHeaders here h.dims count,
    caps.words.slots,v.binders.choose,le_trans (le_of_eq ty.1) a.expected,ty.2.slots,
    v.places.fresh,v.values.fresh,v.enclosing.slots,
    caps.collector heap.Heap.enclosings v.enclosingHeaders v.enclosing row a.enclosingSize⟩

end StrictVectors
end Lemma.Ir.Execution
