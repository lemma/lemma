module
public import Proofs.Query.HostSpaceRuntime

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval Lemma.Size QueryLists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}


/-- The selected tail determines the capacity of an extended chunk.
    A new chunk starts at zero and grows independently of the outer vector. -/
theorem QueryVector.chunks {T : Type} {header stride : Usize} {s : M} {prior : List Event}
    (items : QueryVector T host m live stride)
    (outer : QueryVector (alloc.vec.Vec T) host m live header)
    (here : live s prior) (chunks : alloc.vec.Vec (alloc.vec.Vec T)) (count : Usize) :
    ∃ a b, ChunkHost a b header stride host m live s prior chunks count := by
  obtain ⟨a,rows⟩ := outer.batch here chunks chunks.val.length
  by_cases tail : ∃ v, UsesTail chunks count v
  · obtain ⟨v,selected⟩ := tail
    obtain ⟨b,last⟩ := items.batch here v (v.val.length + count.val - 1)
    refine ⟨a,b,⟨?_,fun _ => rows,items.fresh⟩⟩
    intro w used
    obtain rfl := Option.some.inj (selected.1.symm.trans used.1)
    exact last
  · exact ⟨a,0,⟨fun v used => (tail ⟨v,used⟩).elim,fun _ => rows,items.fresh⟩⟩

structure TableAbi where
  item : Usize
  row : Usize
  link : Usize
  pair : Usize
  registry : Usize
  itemSize : item.val ≤ 64
  rowSize : row.val ≤ 24
  linkSize : link.val ≤ 16
  pairSize : pair.val ≤ 16
  registrySize : registry.val ≤ 168

structure TableVectors (runtime : StrictHost host m live) (a : TableAbi) : Prop where
  items : QueryVector steps_lists.Item host m live a.item
  rows : QueryVector heap.Row host m live a.row
  rowHeaders : QueryVector (alloc.vec.Vec heap.Row) host m live runtime.header
  words : QueryVector Usize host m live runtime.word
  groups : QueryVector (alloc.vec.Vec Usize) host m live runtime.header
  links : QueryVector (Option Usize) host m live a.link
  flags : QueryVector Bool host m live 1#usize
  pairs : QueryVector (Usize × Usize) host m live a.pair
  indexes : QueryVector keyed.KeyedIndex host m live a.registry

namespace TableVectors

variable {runtime : StrictHost host m live} {a : TableAbi}

def keyed (v : TableVectors runtime a) : KeyRowsHost host m live :=
  ⟨⟨runtime,a.item,a.itemSize,v.items.slots⟩,a.row,a.rowSize,v.rows.slots⟩

def table (v : TableVectors runtime a) : TableHost host m live :=
  ⟨⟨runtime.word,runtime.entry,runtime.header,a.link,runtime.collect.headerSize,a.linkSize,
    runtime.merge,v.groups.slots,v.links.slots,v.flags.fresh,runtime.magnitudes.fresh⟩,
    a.pair,a.pairSize,v.pairs.slots,a.registry,a.registrySize,v.indexes.slots,
    runtime.header,runtime.collect.headerSize,a.row,a.rowSize,
    fun h count here _ => v.rows.chunks v.rowHeaders here h.rows count,
    fun h count here _ => v.words.chunks v.groups here h.ids count⟩

/-- All per-step storage other than shared evaluator operations follows
    from the reported vector layouts and actual growth calls. -/
def machine (v : TableVectors runtime a) (width : m.bits = Usize.numBits)
    (passes : ∀ {s prior}, live s prior → Passed m prior)
    (layout : ForwardLayout runtime) : DependencyMachine host m live :=
  DependencyMachine.ofStrict width runtime v.keyed v.table passes layout

end TableVectors
end Lemma.Ir.Execution
