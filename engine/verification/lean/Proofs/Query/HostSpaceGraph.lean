module
public import Proofs.Query.HostSpaceArrays

@[expose] public section

open Aeneas Aeneas.Std Lemma.Link Lemma.Proofs

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval Lemma.Size
open Lemma.Machine (maxOf le_maxOf)

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {b : DependencyMachine host m live} {a : DependencyAbi} {bound : Nat}

structure GraphAbi where
  givenAt : Usize
  sets : Usize
  step : Usize
  pat : Usize
  index : Usize
  out : Usize
  siteEdge : Usize
  pair : Usize
  edgeBytes : siteEdge.val ≤ 3 * (Usize.numBits / 8)

def GraphAbi.strides (g : GraphAbi) : List Nat :=
  [96,g.givenAt.val,g.sets.val,g.step.val,g.pat.val,g.index.val,g.out.val,g.pair.val]

def graphBytes (g : GraphAbi) (bound : Nat) := (bound + 4) * maxOf g.strides

/-- Adjacency, global reads and both passes of graph pruning use the
    evaluator's word, entry and vector-header sizes. -/
structure GraphVectors (b : DependencyMachine host m live) (g : GraphAbi) : Prop where
  entrySize : b.strict.entry.val ≤ 4 * b.strict.word.val
  keys : QueryVector eval.table.KeyEntry host m live b.strict.entry
  givens : QueryVector query.machine.GivenAt host m live g.givenAt
  sets : QueryVector query.table.IdSet host m live g.sets
  edges : QueryVector Globals.StepE host m live g.step
  pats : QueryVector query.graph.SegPat host m live g.pat
  headers : QueryVector (alloc.vec.Vec Usize) host m live b.strict.header
  numbers : QueryVector (Option Usize) host m live g.index
  output : QueryVector (Usize × query.graph.SegPat × Usize) host m live g.out
  siteHeaders : QueryVector (alloc.vec.Vec SiteEdgeData) host m live b.strict.header
  siteRows : QueryVector SiteEdgeData host m live g.siteEdge
  stack : QueryVector (Usize × Usize) host m live g.pair

namespace GraphVectors
variable {g : GraphAbi}

abbrev Room (m : Machine) (g : GraphAbi) (bound : Nat) := ArraySpace m bound (maxOf g.strides)

theorem room (b : DependencyMachine host m live) (fit : graphBytes g bound < 2 ^ (m.bits - 1)) :
    Room m g bound := ⟨b.width,le_maxOf (by simp [GraphAbi.strides]),fit⟩

theorem sites (h : GraphVectors b g) (v : DependencyVectors b a) :
    SiteHost host m live b.strict.word b.strict.entry b.strict.header g.siteEdge :=
  ⟨⟨b.width,b.strict.merge.wordSize,h.entrySize,b.strict.merge.slots,h.keys.fresh⟩,
    h.siteHeaders.fresh,h.siteRows.fresh,v.flags.fresh,b.strict.collect.headerSize,g.edgeBytes⟩

def closure (h : GraphVectors b g) (v : DependencyVectors b a)
    (r : Room m g bound) (s : DependencyVectors.Room m a bound) :
    ClosureHost host m live b.strict.word b.strict.entry b.strict.place 1#usize
      a.record a.row g.givenAt bound :=
  ⟨v.recordsHost,(DependencyVectors.walkLayout b s).arrays,b.strict,h.givens.slots,
    r.fit (by omega) (le_maxOf (by simp [GraphAbi.strides])),
    r.fit (by omega) r.base,(DependencyVectors.walkLayout b s).items⟩

theorem candidates (v : DependencyVectors b a) (r : Room m g bound) :
    CandidateHost host m live b.strict.word b.strict.entry a.factor bound :=
  ⟨b.width,b.strict.merge,v.factors.slots,r.fit (by omega) r.base,r.start,
    by have := r.index.2.2.2; omega,r.fit (by omega) (a.factorSize.trans r.base)⟩

def buffers (h : GraphVectors b g) (v : DependencyVectors b a) (r : Room m g bound) :
    OutputStorage host m live bound := by
  have fits : ∀ k ∈ g.strides, bound * k < 2 ^ (m.bits - 1) :=
    fun _ h => r.fit (by omega) (le_maxOf h)
  have size : bound + 2 ≤ Usize.max := by have := r.index.2.2.2; omega
  have factor := r.fit (n := bound) (by omega) (a.factorSize.trans r.base)
  refine ⟨b.strict.word,b.strict.entry,g.pat,a.factor,b.strict.header,1#usize,g.index,g.out,
    g.pair,b.strict.header,g.siteEdge,g.sets,?_,?_,h.sites v,
    ⟨h.stack.slots,fits _ (by simp [GraphAbi.strides])⟩,b.strict,h.sets.slots,
    fits _ (by simp [GraphAbi.strides]),r.cells,r.index.2.2.1,r.index.2.1⟩
  · exact ⟨b.width,b.strict.merge,h.pats.slots,v.factors.slots,size,r.fit (by omega) r.base,
      r.start,fits _ (by simp [GraphAbi.strides]),factor⟩
  · exact ⟨b.width,h.headers.fresh,v.flags.fresh,b.strict.merge.slots,h.numbers.fresh,
      b.strict.merge.ids,h.output.slots,size,
      r.fit (by omega) (b.strict.collect.headerSize.trans (le_trans (by decide) r.base)),
      r.fit (by omega) (le_trans (by decide) r.base),
      r.fit (by omega) (b.strict.merge.wordSize.trans (le_trans (by decide) r.base)),
      fits _ (by simp [GraphAbi.strides]),fits _ (by simp [GraphAbi.strides])⟩

end GraphVectors
end Lemma.Ir.Execution
