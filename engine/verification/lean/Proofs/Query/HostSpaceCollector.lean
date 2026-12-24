module
public import Proofs.Query.HostSpaceTable

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval Lemma.Bytes

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}

    {T : Type} {cell word header stride : Usize} {s : M} {prior : List Event}

/-- Extra host condition for heap storage whose reservation spans
    several writes. At a fixed history the same buffer has the same
    layout in all live states. No capacity is fixed between histories. -/
def SameLayout (host : storage.Storage M) (live : M → List Event → Prop)
    (v : alloc.vec.Vec T) : Prop :=
  ∀ {s t prior}, live s prior → live t prior → host.layout false s v = host.layout false t v

theorem SameLayout.of_unique (unique : ∀ {s t prior}, live s prior → live t prior → s = t)
    (v : alloc.vec.Vec T) : SameLayout host live v := by
  intro s t prior a b
  rw [unique a b]

/-- Transferring a capacity uses layout agreement only. Growth, its
    returned state and the continuation all come from the target state. -/
theorem QueryVector.transfer {t : M} {dst : alloc.vec.Vec T} {n i : Nat}
    (v : QueryVector T host m live stride) (same : SameLayout host live dst)
    (source : live s prior) (target : live t prior)
    (observed : AtCapacity n host m live stride s prior dst i) :
    AtCapacity n host m live stride t prior dst i := by
  obtain ⟨k,actual⟩ := v.batch target dst i
  obtain ⟨cap,eq,call⟩ := actual.observed
  obtain ⟨old,orig,run⟩ := observed.observed
  rw [same source target,call] at run
  have equality : cap = old := by simpa using run
  rw [← orig,← equality,eq]
  exact actual

structure HeapVectors (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (cell word : Usize) : Prop where
  cellSize : cell.val ≤ 96
  wordSize : word.val ≤ 8
  cells : QueryVector heap.Cell host m live cell
  words : QueryVector Usize host m live word
  cellLayout : ∀ h : heap.Heap, SameLayout host live h.cells
  slotLayout : ∀ h : heap.Heap, SameLayout host live h.index.slots

namespace HeapVectors

theorem reservations (v : HeapVectors host m live cell word) (here : live s prior)
    (h : heap.Heap) (d : heap.Draft) (writes : List Event) :
    ∃ g cap, CellRoom cap g cell word host m live s prior h d writes := by
  have first : ∃ g : Growth, ∀ t, live t (prior ++ writes) →
      g.At host m live cell t (prior ++ writes) h.cells := by
    by_cases active : ∃ t, live t (prior ++ writes)
    · obtain ⟨t,alive⟩ := active
      obtain ⟨g,observed⟩ := v.cells.slots h.cells alive
      exact ⟨g,fun _ valid => v.cells.transfer (v.cellLayout h) alive valid observed⟩
    · obtain ⟨g,observed⟩ := v.cells.slots h.cells here
      exact ⟨g,fun t valid => (active ⟨t,valid⟩).elim⟩
  obtain ⟨g,first⟩ := first
  let next := prior ++ writes ++ g.push cell.val h.cells.val.length
  have index : ∃ cap, IndexCapacity cap host m live word h next := by
    by_cases active : ∃ t, live t next
    · obtain ⟨t,alive⟩ := active
      obtain ⟨cap,observed⟩ := v.words.batch alive h.index.slots (grownSlots h.index.slots.val.length - 1)
      exact ⟨cap,fun _ valid => v.words.transfer (v.slotLayout h) alive valid observed⟩
    · exact ⟨0,fun t valid => (active ⟨t,valid⟩).elim⟩
  obtain ⟨cap,second⟩ := index
  exact ⟨g,cap,⟨fun _ => first,fun _ => second⟩⟩

theorem collector (v : HeapVectors host m live cell word)
    (region : heap.Heap → alloc.vec.Vec (alloc.vec.Vec T))
    (outer : QueryVector (alloc.vec.Vec T) host m live header)
    (inner : QueryVector T host m live stride)
    {size : Nat} (headers : header.val ≤ 24) (items : stride.val ≤ size) :
    Collector T host m live region cell word header stride size := by
  refine ⟨v.cellSize,v.wordSize,headers,items,inner.fresh,
    fun d here _ _ => v.reservations here _ d [],?_⟩
  intro s prior h d count ops law here paid room
  obtain ⟨a,b,chunk⟩ := inner.chunks outer here (region h) count
  obtain ⟨g,cap,physical⟩ := v.reservations here h d (rangeWrites a b header stride (region h) count)
  exact ⟨g,cap,a,b,fun _ => chunk,physical⟩

end HeapVectors
end Lemma.Ir.Execution
