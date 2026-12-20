module
public import Proofs.Plan.Room
public import Proofs.Table.Slots
public import Proofs.Machine.History

/-! Required byte layouts before the planner has finished counting the expanded trees. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP ControlFlow Lemma.Proofs Lemma.Ir Lemma.Bytes

namespace Lemma.Link.PlanRoom
open HeapSpec TableSpec

/-- Prefixes of the member index, including insertions that find a duplicate label. -/
def IndexPrefix (ra : ir.annotations.Annotations) (t : eval.table.KeyTable) (i : Usize) : Prop :=
  WfKeyTable t ∧ i.val ≤ ra.members.val.length ∧ t.entries.val.length ≤ i.val ∧
  t.slots.val.length ≤ max 16 (4 * t.entries.val.length)

variable {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
  {table : eval.table.KeyTable} {i : Usize}

/-- Room for the stored items follows from the actual first check, even if the expanded
trees would exhaust the indices later. -/
theorem counted_data (rep : ProgramRep rp P) (wf : WfProgram rp) (hp : P.Representable)
    {n : Usize} (counted : plan.room.count_items rp ra = ok (.Ok n)) :
    DataRoom rp ra := by
  obtain ⟨k, largest, spec⟩ := items_spec rep ra
  rw [counted, spec_ok] at spec
  exact (items_fit rep wf hp largest (spec.1 ▸ spec.2)).2

def IndexTrace (ra : ir.annotations.Annotations) (law : Nat → Nat → Prop)
    (start result : eval.table.KeyTable) : Prop :=
  Lemma.Machine.History
    (fun q : eval.table.KeyTable × Usize => eval.context.index_members_loop.body ra q.1 q.2)
    (fun q _ => WfKeyTable q.1 ∧ q.2.val ≤ ra.members.val.length ∧
      q.1.entries.val.length ≤ q.2.val ∧ law q.1.entries.val.length q.1.slots.val.length)
    (start,0#usize) result

theorem index_trace (data : DataRoom rp ra) (law : Nat → Nat → Prop)
    (start : eval.table.KeyTable) (wf : WfKeyTable start) (empty : start.entries.val.length = 0)
    (initial : law 0 start.slots.val.length)
    (advance : ∀ {n s t}, n < ra.members.val.length → law n s → SlotsAdd n s t → law (n+1) t) :
    eval.context.index_members ra start ⦃ result => IndexTrace ra law start result ⦄ := by
  unfold IndexTrace
  unfold eval.context.index_members eval.context.index_members_loop
  refine spec_mono (QueryWorld.invariantHistory
    (fun q : eval.table.KeyTable × Usize => ra.members.val.length - q.2.val)
    (fun q => WfKeyTable q.1 ∧ q.2.val ≤ ra.members.val.length ∧
      q.1.entries.val.length ≤ q.2.val ∧ law q.1.entries.val.length q.1.slots.val.length) (fun _ => True) _ _ ?_ ?_) ?_
  · rintro ⟨t,j⟩ ⟨valid,_,size,upper⟩
    dsimp only at valid size upper ⊢
    unfold eval.context.index_members_loop.body
    by_cases active : j < alloc.vec.Vec.len ra.members
    · have lt : j.val < ra.members.val.length := by scalar_tac
      have get := List.getElem?_eq_getElem lt
      simp only [active, ↓reduceIte, vec_index_ok get, bind_ok]
      have bound : 64 * ra.members.val.length ≤ Usize.max := by unfold DataRoom at data; omega
      let x := ra.members.val[j.val]
      obtain ⟨⟨added,u⟩,call,ins,valid',growth⟩ := spec_imp_exists
        (insert_slots_spec t (x.definition,x.label,0#usize) j valid (fun _ => by omega))
      obtain ⟨k,inc,eq⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
      unfold x at call
      simp only [call, bind_ok, inc]
      apply (spec_ok _).mpr
      dsimp only
      have hj : k.val = j.val + 1 := by simpa using eq
      refine ⟨⟨valid', by omega, ?_⟩, by omega⟩
      rcases ins with ⟨rfl,_,entries⟩ | ⟨_,_,same⟩
      · rw [entries,List.length_append,List.length_singleton]
        exact ⟨by omega, advance (by omega) upper (growth rfl)⟩
      · subst t
        exact ⟨by omega, upper⟩
    · simp [active]
  · exact ⟨wf, by simp [empty,initial]⟩
  · exact fun _ h => h.1

/-- The actual index loop visits only bounded prefixes. A growing insertion installs
the replacement slots before adding the entry. Both buffers are bounded by the
state after that insertion. -/
theorem member_index_history (data : DataRoom rp ra) :
    eval.context.member_ann_table ra ⦃ result =>
      ∃ start, eval.table.KeyTable.new = ok start ∧
        Lemma.Machine.History
          (fun q : eval.table.KeyTable × Usize => eval.context.index_members_loop.body ra q.1 q.2)
          (fun q _ => IndexPrefix ra q.1 q.2) (start,0#usize) result ⦄ := by
  obtain ⟨start, fresh, empty, wf, slots⟩ := spec_imp_exists table_new_slots_spec
  unfold eval.context.member_ann_table
  rw [fresh, bind_ok]
  refine spec_mono (index_trace data (fun n s => s ≤ max 16 (4 * n)) start wf
    (by simp [empty]) (by simp [slots]) (fun _ upper growth => growth.up upper)) ?_
  exact fun _ h => ⟨start,rfl,h⟩

/-- Preallocated slots remain unchanged in number even if every key is distinct. -/
theorem reserved_index_history (data : DataRoom rp ra) (start : eval.table.KeyTable)
    (wf : WfKeyTable start) (empty : start.entries.val.length = 0)
    (slots : start.slots.val.length = 2 * ra.members.val.length + 1) :
    eval.context.index_members ra start ⦃ result =>
      IndexTrace ra (fun _ s => s = 2 * ra.members.val.length + 1) start result ⦄ := by
  apply index_trace data _ start wf empty slots
  intro n s t lt eq growth
  unfold SlotsAdd at growth
  omega

/-- Signed byte limit for an array of machine words, including the first 16 slots
of an empty index. A table entry holds four words. -/
theorem words_layout {n stride : Nat} (space : 64 * n ≤ Usize.max)
    (small : stride ≤ 8) :
    max 16 (4 * n) * stride < 2 ^ (Usize.numBits - 1) := by
  have bound := Nat.mul_le_mul_left (max 16 (4 * n)) small
  have limit : Usize.max + 1 = 2 ^ Usize.numBits := by simp [Usize.max, Usize.numBits]
  have width : Usize.numBits = System.Platform.numBits := by simp [Usize.numBits]
  rw [width] at limit ⊢
  rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] at limit ⊢ <;>
    norm_num at limit ⊢ <;> omega

/-- All three layouts used by the room check fit after the first count.
The member table may be partway through its loop, before any decision on
the size of the expanded trees. -/
theorem IndexPrefix.layouts (history : IndexPrefix ra table i) (rep : ProgramRep rp P)
    (wf : WfProgram rp) (hp : P.Representable)
    {n : Usize} (counted : plan.room.count_items rp ra = ok (.Ok n))
    {word entry : Nat} (wordSize : word ≤ 8) (entrySize : entry ≤ 4 * word) :
    ra.nodes.val.length * word < 2 ^ (Usize.numBits - 1) ∧
    table.entries.val.length * entry < 2 ^ (Usize.numBits - 1) ∧
    table.slots.val.length * word < 2 ^ (Usize.numBits - 1) := by
  have data := counted_data rep wf hp counted
  obtain ⟨_,cursor,num,slots⟩ := history
  unfold DataRoom at data
  have nodes := words_layout (n := ra.nodes.val.length) (by omega) wordSize
  have index := words_layout (n := table.entries.val.length) (by omega) wordSize
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_right word (by omega)) nodes, ?_,
    lt_of_le_of_lt (Nat.mul_le_mul_right word slots) index⟩
  apply lt_of_le_of_lt _ index
  refine (Nat.mul_le_mul_left _ entrySize).trans ?_
  rw [← Nat.mul_assoc, Nat.mul_comm _ 4]
  exact Nat.mul_le_mul_right word (Nat.le_max_right _ _)

end Lemma.Link.PlanRoom
