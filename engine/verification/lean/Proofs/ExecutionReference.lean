module
public import Proofs.ExecutionPass
public import Proofs.ExecutionChoose

/-! A freshly interned frame has no memo entry yet. Consequently, a
name or projection can either grow the heap or record a read, never both. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {state : M}
    {prior : List Event} {h : heap.Heap} {expr : Expr} {d : heap.Draft}

structure ReferenceCell (host : storage.Storage M) (m : Machine) (state : M)
    (prior : List Event) (h : heap.Heap) (d : heap.Draft) where
  live : M → List Event → Prop
  here : live state prior
  growth : Growth
  capacity : Nat
  cell : Usize
  word : Usize
  cellSize : cell.val ≤ 96
  wordSize : word.val ≤ 8
  physical : CellRoom capacity growth cell word host m live state prior h d []

noncomputable def ReferenceCell.events (b : ReferenceCell host m state prior h d) :=
  bareEvents b.capacity [] b.growth b.cell b.word h d

theorem ReferenceCell.checked {id out} (b : ReferenceCell host m state prior h d)
    (width : m.bits = Usize.numBits) (paid : Passed m prior)
    (kind : (∃ i, d = .Inst i) ∨ ∃ j l, d = .FrameRoot j (some l))
    (ordinary : h.intern d = ok (id,out)) :
    ∃ next, (h.try_bare host d state = ok (.Ok id,out,next) ∧
        b.live next (prior ++ b.events) ∧ Passed m (prior ++ b.events)) ∨
      ∃ reason, h.try_bare host d state = ok (.Err reason,h,next) ∧
        GrowthStop m (prior ++ b.events) reason := by
  have cells := b.physical.cells
  have slots := b.physical.slots
  simp only [List.append_nil] at cells slots
  obtain ⟨next,⟨run,paid⟩ | refusal⟩ :=
    bare_same (g := b.growth) (cell := b.cell) (word := b.word) (capacity := b.capacity)
      width b.here paid (d := d) (by rcases kind with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ <;> trivial)
        ordinary slots (fun miss => cells miss state b.here)
  · exact ⟨next,.inl ⟨run,paid⟩⟩
  · exact ⟨next,.inr refusal⟩

structure ReferenceHost (host : storage.Storage M) (m : Machine) (state : M)
    (prior : List Event) (h : heap.Heap) : Prop where
  cell : ∀ d : heap.Draft, ((∃ i, d = .Inst i) ∨ ∃ j l, d = .FrameRoot j (some l)) →
    Nonempty (ReferenceCell host m state prior h d)
  reads : Nonempty (ForwardBuffer host m state prior)

/-- Each private buffer invariant returns ownership of the successful
    continuation to the caller. -/
structure ReferenceSupply (host : storage.Storage M) (m : Machine) (state : M)
    (prior : List Event) (h : heap.Heap) (resume : M → List Event → Prop) : Prop where
  cell : ∀ d : heap.Draft, ((∃ i, d = .Inst i) ∨ ∃ j l, d = .FrameRoot j (some l)) →
    ∃ b : ReferenceCell host m state prior h d, ∀ {t xs}, b.live t xs → resume t xs
  reads : ∃ b : ForwardBuffer host m state prior, ∀ {t xs}, b.live t xs → resume t xs

theorem ReferenceHost.supply (b : ReferenceHost host m state prior h) :
    ReferenceSupply host m state prior h (fun _ _ => True) := by
  constructor
  · intro d kind
    obtain ⟨cell⟩ := b.cell d kind
    exact ⟨cell,fun _ => trivial⟩
  · obtain ⟨buf⟩ := b.reads
    exact ⟨buf,fun _ => trivial⟩

inductive ReferenceWrites (host : storage.Storage M) (m : Machine) (state : M)
    (prior : List Event) (h : heap.Heap) (expr : Expr) : List Event → Prop where
  | address {d : heap.Draft} (step : expr = .self ∨ (∃ l, expr = .name l) ∨
      (∃ x l ds ty, expr = .project x l ds ty))
      (b : ReferenceCell host m state prior h d) :
      ReferenceWrites host m state prior h expr b.events
  | reads {limit count} (step : forwardLimit expr = some limit)
      (b : ForwardBuffer host m state prior) (le : count ≤ limit) :
      ReferenceWrites host m state prior h expr (forwardReads b.growth b.stride.val count)

theorem ReferenceWrites.layout {writes : List Event} {W : Nat} {E : List Entry} {e : Entry}
    (record : ReferenceWrites host m state prior h expr writes)
    (fits : ReferenceLayout m.bits E W) (mem : e ∈ E) (he : e.place.expr = expr)
    (le : h.cells.val.length ≤ W) : Addressable m.bits writes := by
  obtain ⟨cells,reads⟩ := fits e mem
  rw [he] at cells reads
  cases record with
  | address kind b =>
    have := cells kind
    exact bare_layout (by omega) b.cellSize b.wordSize
  | reads step b bound =>
    apply Growth.writes_layout
    rw [Nat.zero_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul bound b.size) (reads _ step)

end Lemma.Ir.Execution
