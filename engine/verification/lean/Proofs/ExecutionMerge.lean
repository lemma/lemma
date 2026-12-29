module
public import Specification.Ir.JunctionStorage
public import Proofs.ExecutionSourceRange
public import Proofs.Plan.TypeStart
public import Proofs.Plan.IndexStorage

/-! A junction builds parallel sequences of reads and outcomes. Only an
unresolved junction needs a set of source ids. Each entry in that set
names a source that already exists in the heap. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lemma.Bytes

variable {M T : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {stride : Usize}

def SlotsAt (T : Type) (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (stride : Usize) : Prop :=
  ∀ {s events} (v : alloc.vec.Vec T), live s events →
    ∃ g : Growth, g.At host m live stride s events v

theorem SlotsAt.write (b : SlotsAt T host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {v : alloc.vec.Vec T} (x : T) (small : v.val.length < Usize.max) :
    ∃ g : Growth, ∃ next,
      let events := prior ++ g.push stride.val v.val.length
      (∃ dst, plan.typing.Slot.Blanket.store host state v x = ok (.Ok (),next,dst) ∧
        v.push x = ok dst ∧ live next events ∧ Passed m events) ∨
      ∃ reason, plan.typing.Slot.Blanket.store host state v x = ok (.Err reason,next,v) ∧
        GrowthStop m events reason := by
  obtain ⟨g,observed⟩ := b v here
  obtain ⟨⟨decision,next,row⟩,call,status⟩ :=
    spec_imp_exists (Growth.append_checked observed x here paid width small)
  refine ⟨g,next,?_⟩
  dsimp only at status ⊢
  cases decision with
  | Ok i =>
    obtain ⟨_,pushed,alive,pass,_⟩ := status
    exact .inl ⟨row,by simp [plan.typing.Slot.Blanket.store,call,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch],pushed,alive,pass⟩
  | Err reason =>
    obtain ⟨kind,rfl,failed⟩ := status
    have denial := failed []
    rw [List.append_nil] at denial
    exact .inr ⟨reason,by simp [plan.typing.Slot.Blanket.store,call,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from],growthStop_of kind denial⟩

structure MergeHost (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (word entry : Usize) : Prop where
  wordSize : word.val ≤ 8
  entrySize : entry.val ≤ 32
  slots : FreshHost Usize host m live word
  entries : SlotsAt table.KeyEntry host m live entry
  ids : SlotsAt Usize host m live word

inductive MergeWrites (bound : Nat) : List Event → Prop where
  | empty : MergeWrites bound []
  | reserve {word n} (small : word ≤ 8) (few : n ≤ bound) :
      MergeWrites bound (freshEvents n word)
  | start {word} (small : word ≤ 8) : MergeWrites bound (typeStart word)
  | mark {word entry : Usize} {t : table.KeyTable} {g key}
      (ws : word.val ≤ 8) (es : entry.val ≤ 32) (few : t.entries.val.length < bound) :
      MergeWrites bound (keyInsertEvents g entry word t key)
  | push {word k} {g : Growth} (small : word ≤ 8) (few : k < bound) :
      MergeWrites bound (g.push word k)
  | append {xs ys} : MergeWrites bound xs → MergeWrites bound ys → MergeWrites bound (xs ++ ys)

theorem MergeWrites.layout {bits bound events}
    (record : MergeWrites bound events)
    (cells : (bound + 1) * 96 < 2 ^ (bits - 1))
    (start : 16 * 8 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  induction record with
  | empty => simp [Addressable]
  | @reserve word n small few =>
    have room := Nat.lt_of_le_of_lt (Nat.mul_le_mul few small)
      (show bound * 8 < 2 ^ (bits - 1) by omega)
    unfold freshEvents
    split <;> simp [Addressable, room]
  | start small =>
    have room := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 16 small) start
    simpa [typeStart,freshEvents,Addressable] using room
  | push small few =>
    exact Growth.push_layout _ (lt_of_le_of_lt (Nat.mul_le_mul (by omega) (small.trans (by decide))) cells)
  | @mark word entry t g key ws es few =>
    unfold keyInsertEvents indexedEvents
    split
    · simp [Addressable]
    apply Addressable.append (Growth.push_layout _
      (lt_of_le_of_lt (Nat.mul_le_mul (by omega) (es.trans (by decide))) cells))
    split
    · have h := grownSlots_le t.slots.val.length
      have := Nat.mul_le_mul_left (grownSlots t.slots.val.length) ws
      have ok : grownSlots t.slots.val.length * word.val < 2 ^ (bits - 1) := by omega
      unfold freshEvents
      split <;> simp [Addressable,ok]
    · simp [Addressable]
  | append _ _ left right => exact Addressable.append left right

theorem MergeHost.mark {word entry : Usize} (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {t out : table.KeyTable} {key : Usize × Usize × Usize} {value : Usize} {added : Bool} {bound : Nat}
    (few : t.entries.val.length < bound)
    (ordinary : t.insert key value = ok (added,out)) :
    ∃ writes, MergeWrites bound writes ∧ ∃ next,
      (table.KeyTable.try_insert host t key value state = ok (.Ok added,out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, table.KeyTable.try_insert host t key value state = ok (.Err reason,t,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  obtain ⟨g,observed⟩ := b.entries t.entries here
  exact ⟨_,.mark (g := g) (key := key) b.wordSize b.entrySize few,
    insert_at width b.slots here paid (fun _ => observed) ordinary⟩

structure JunctionHost (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) where
  place : Usize
  value : Usize
  cell : Usize
  word : Usize
  header : Usize
  stride : Usize
  entry : Usize
  placeSize : place.val ≤ 16
  valueSize : value.val ≤ 16
  reads : SlotsAt outcome.Place host m live place
  outcomes : SlotsAt outcome.Outcome host m live value
  merge : MergeHost host m live word entry
  collect : Collector Usize host m live heap.Heap.ids cell word header stride 8

inductive JunctionWrites (bound count : Nat) : List Event → Prop where
  | empty : JunctionWrites bound count []
  | push {stride k} {g : Growth} (small : stride ≤ 16) (few : k < count) :
      JunctionWrites bound count (g.push stride k)
  | sources {writes} : MergeWrites bound writes → JunctionWrites bound count writes
  | cell {n writes} : n ≤ bound → Collection bound n 8 writes → JunctionWrites bound count writes
  | append {xs ys} : JunctionWrites bound count xs → JunctionWrites bound count ys →
      JunctionWrites bound count (xs ++ ys)

theorem JunctionWrites.layout {bits bound count events work}
    (record : JunctionWrites bound count events) (le : bound ≤ work)
    (reads : count * 16 < 2 ^ (bits - 1))
    (cells : (work + 1) * 96 < 2 ^ (bits - 1))
    (items : max 65536 work * 8 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  induction record with
  | empty => simp [Addressable]
  | push small few => exact Growth.push_layout _ (lt_of_le_of_lt (Nat.mul_le_mul few small) reads)
  | sources marks => exact marks.layout (by omega) (by omega)
  | cell fits range => exact range.layout (by omega) (by omega)
  | append _ _ left right => exact Addressable.append left right

end Lemma.Ir.Execution
