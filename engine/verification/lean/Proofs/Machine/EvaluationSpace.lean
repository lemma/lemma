module
public import Proofs.ExecutionSchedule
public import Proofs.Machine.TotalRoom

@[expose] public section

namespace Lemma.Ir.Execution

open Lemma.Machine Lemma.Link

/-- Space that depends on the expression itself, separate from list rows
and accumulated cells. Each literal payload has four bytes per word. -/
def exprPayload (x : Expr) : Nat :=
  max ((literalWords x).getD 0 * 4)
    (max ((forwardLimit x).getD 0 * 16)
      (max ((strictArity x).getD 0 * 16) ((junctionLength x).getD 0 * 16)))

def entryPayload (e : Entry) : Nat := exprPayload e.place.expr

noncomputable def entryWidth (e : Entry) : Nat := max (shapeCost e.place) e.place.expr.parts.length

/-- A sufficient per-vector byte bound, independent of the order of the
memo. Heap growth for append can add four cells per row. The largest
keyed temporary has a stride of 168 bytes. -/
def byteLimit (payload width work : Nat) : Nat :=
  max payload
    (max (max 65536 (3 * work + 1) * 24)
      (max ((2 * work + 1) * 168)
        (max ((5 * work + 5) * 96) ((work + width + 4) * 96))))

noncomputable def stepBytes (E : List Entry) (work : Nat) : Nat :=
  byteLimit (maxOf (E.map entryPayload)) (maxOf (E.map entryWidth)) work

private theorem chunkBytes {n stride limit : Nat} (floor : 65536 * 24 < limit)
    (small : stride ≤ 24) (bytes : n * stride < limit) :
    max 65536 n * stride < limit := by
  rcases le_total 65536 n with h | h
  · rw [max_eq_right h]; exact bytes
  · rw [max_eq_left h]; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ small) floor

private theorem withinBytes {n stride count size cap : Nat} (fits : count * size < cap)
    (len : n ≤ count) (width : stride ≤ size) : n * stride < cap :=
  lt_of_le_of_lt (Nat.mul_le_mul len width) fits

set_option maxHeartbeats 350000 in
theorem stepBytes_sufficient {E : List Entry} {bits work : Nat}
    (room : stepBytes E work < 2 ^ (bits - 1)) : StepLayout bits E work := by
  obtain ⟨payload,rest⟩ := max_lt_iff.mp room
  obtain ⟨chunks,rest⟩ := max_lt_iff.mp rest
  obtain ⟨keyed,rest⟩ := max_lt_iff.mp rest
  obtain ⟨cells,wide⟩ := max_lt_iff.mp rest
  have limits : ∀ e ∈ E, entryPayload e < 2 ^ (bits - 1) :=
    fun _ h => lt_of_le_of_lt (le_maxOf_map h) payload
  have width : ∀ e ∈ E, ∀ n ≤ entryWidth e, (work + n + 4) * 96 < 2 ^ (bits - 1) := by
    intro e h n hn
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.add_le_add_left (hn.trans (le_maxOf_map (f := entryWidth) h)) _) _)) wide
  have big : 65536 * 24 < 2 ^ (bits - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right 24 (le_max_left _ _)) chunks
  clear room wide payload
  have small : (work + 1) * 96 < 2 ^ (bits - 1) := withinBytes cells (by omega) (by decide)
  constructor
  · exact fun _ _ _ _ => small
  · intro e he n h
    have bound := (max_lt_iff.mp (limits e he)).1
    rw [h] at bound
    exact ⟨small,chunkBytes big (by decide) bound⟩
  · intro e he
    refine ⟨fun _ => small,fun n h => ?_⟩
    have bound := (max_lt_iff.mp (max_lt_iff.mp (limits e he)).2).1
    rw [h] at bound
    exact bound
  · intro e he xs ty h
    have size := width e he xs.length (le_trans (by rw [h]; exact le_rfl) (le_max_right _ e.place.expr.parts.length))
    exact ⟨withinBytes size (by omega) (by decide),chunkBytes big (by decide) (withinBytes size (by omega) (by decide))⟩
  · intro e he f n args h
    have size := width e he (args.length + e.place.frame.positions.length)
      (le_trans (by simp only [shapeCost,h,le_refl]) (le_max_left (shapeCost e.place) _))
    exact ⟨withinBytes size (by omega) (by decide),chunkBytes big (by decide) (withinBytes size (by omega) (by decide))⟩
  · intro e he n h
    have bound := (max_lt_iff.mp (max_lt_iff.mp (max_lt_iff.mp (limits e he)).2).2).2
    rw [h] at bound
    exact ⟨bound,small,chunkBytes big (by decide) (withinBytes cells (by omega) (by decide))⟩
  · intro e he n h
    have bound := (max_lt_iff.mp (max_lt_iff.mp (max_lt_iff.mp (limits e he)).2).2).1
    rw [h] at bound
    exact ⟨bound,withinBytes cells (by omega) (by decide),chunkBytes big (by decide) (withinBytes cells (by omega) (by decide))⟩
  · intro e he op args h arity different; exact withinBytes cells (by omega) (by decide)
  · intro e he factors h
    have size := width e he factors.length
      (le_trans (by simp only [shapeCost,h,le_refl]) (le_max_left (shapeCost e.place) _))
    exact ⟨size,chunkBytes big (by decide) (withinBytes size (by omega) (by decide))⟩
  · intro e he a b h
    exact ⟨withinBytes cells (by omega) (by decide),chunkBytes big (by decide) (withinBytes cells (by omega) (by decide))⟩
  case keyed =>
    intro e he index x h
    exact ⟨withinBytes cells (by omega) (by decide),keyed,chunks⟩
  all_goals
    intro e he a b h
    exact ⟨withinBytes cells (by omega) (by decide),chunkBytes big (by decide) (withinBytes cells (by omega) (by decide))⟩

end Lemma.Ir.Execution

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Lemma.Ir.Execution Lemma.Link.PlanRoom

/-- Sufficient address space for the total traversal. The byte bound for
individual step vectors also covers the memo, stack and heap index work. -/
theorem TotalRoom.of_stepBytes {M : Type} {host : eval.storage.Storage M}
    {m : Execution.Machine} {c : Ctx} {E : List Entry} {start : Nat}
    (bytes : stepBytes E (workFromCells c E start) < 2 ^ (m.bits - 1))
    (stride : ∀ {s prior state stack events} {b : Buffer},
      StackHistory host (m.after prior) s true state stack events →
      b.At host state stack.items stack.top (m.after prior) events → b.stride.val ≤ 24) :
    TotalRoom host m c E (workFromCells c E start) := by
  refine ⟨Nat.le_add_right _ _,?_,?_,stepBytes_sufficient bytes,stride⟩
  all_goals
    have cap := (max_lt_iff.mp (max_lt_iff.mp (max_lt_iff.mp (max_lt_iff.mp bytes).2).2).2).1
    clear bytes
    have exponent : 2 ^ (m.bits - 1) ≤ (2 : Nat) ^ m.bits :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    omega

end Lemma.Machine
