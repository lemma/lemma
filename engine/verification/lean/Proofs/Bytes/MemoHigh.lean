module
public import Proofs.Bytes.MemoSlots
public import Proofs.Query.RustSearchMemo
public import Specification.Ir.Room

/-! The memo of the search after `Memo::pop` (`eval/query/astep.rs`): `pop` keeps the slots and the
buffer of the entries (`Vec::resize` to a shorter length frees nothing), so what a memo of the
search has asked for is bounded by the most entries it has had, not by those it has. `MemoHigh m H`
says that a memo has at most `H` entries and at most 16 slots or four times `H`: a push raises `H`
to the entries after it when they pass it (`MemoHigh.push`), a pop keeps `H` (`MemoHigh.pop`), and
a memo of `H` at most `2 ^ 56` fits in bytes at `H` entries (`MemoHigh.bytes`). -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Bytes

open Lemma.Link

/-- A memo whose entries have been at most `H`: at most `H` entries now, and at most 16 slots or
four times `H` (the index grows only on a push, and a pop keeps its slots). -/
def MemoHigh (m : eval.outcome.Memo) (H : Nat) : Prop :=
  m.entries.val.length ≤ H ∧ m.slots.val.length ≤ max 16 (4 * H)

/-- A memo whose index is `Doubled` has had at most its entries. -/
theorem MemoDoubled.high {m : eval.outcome.Memo} (hd : MemoDoubled m) :
    MemoHigh m m.entries.val.length :=
  ⟨le_rfl, hd.2⟩

/-- A higher mark is a mark. -/
theorem MemoHigh.mono {m : eval.outcome.Memo} {H H' : Nat} (h : MemoHigh m H) (hH : H ≤ H') :
    MemoHigh m H' :=
  ⟨le_trans h.1 hH, by have := h.2; omega⟩

/-- A push (`push_slots_spec`) raises the mark to the entries after it when they pass it. -/
theorem MemoHigh.push {m m' : eval.outcome.Memo} {entry : eval.outcome.Entry} {H : Nat}
    (h : MemoHigh m H) (he : m'.entries.val = m.entries.val ++ [entry])
    (hs : SlotsAdd m.entries.val.length m.slots.val.length m'.slots.val.length) :
    MemoHigh m' (max H (m.entries.val.length + 1)) := by
  have h1 := h.1
  have h2 := h.2
  have hup := hs.le_max
  refine ⟨?_, ?_⟩
  · rw [he, List.length_append, List.length_singleton]; omega
  · omega

/-- A pop (`MemoSpec.pop_spec`) keeps the mark: one entry fewer, the same slots. -/
theorem MemoHigh.pop {m m' : eval.outcome.Memo} {entry : eval.outcome.Entry} {H : Nat}
    (h : MemoHigh m H) (he : m.entries.val = m'.entries.val ++ [entry])
    (hs : m'.slots.val.length = m.slots.val.length) : MemoHigh m' H := by
  have h1 := h.1
  rw [he, List.length_append, List.length_singleton] at h1
  exact ⟨by omega, by rw [hs]; exact h.2⟩

/-- `Memo::pop` keeps the mark of a memo of the search. -/
theorem pop_high_spec (m : eval.outcome.Memo) (hx : MemoSpec.MemoOrd m) (hne : m.entries.val ≠ [])
    {H : Nat} (h : MemoHigh m H) :
    eval.outcome.Memo.pop m ⦃ r => m.entries.val = r.2.entries.val ++ [r.1] ∧ MemoSpec.MemoOrd r.2 ∧
      MemoHigh r.2 H ⦄ :=
  spec_mono (MemoSpec.pop_spec m hx hne) fun _ hr => ⟨hr.1, hr.2.1, h.pop hr.1 hr.2.2⟩

/-- A memo that has had at most `H ≤ 2 ^ 56` entries fits in bytes: the entries that its buffer
has asked for, at most `H`, and its slots. -/
theorem MemoHigh.bytes {m : eval.outcome.Memo} {H : Nat} (h : MemoHigh m H) (hn : H ≤ 2 ^ 56) :
    VecFits H entryBytes ∧ VecFits m.entries.val.length entryBytes ∧
      VecFits m.slots.val.length slotBytes := by
  have h1 := h.1
  have h2 := h.2
  unfold VecFits entryBytes slotBytes isizeMax
  omega

/-- An element of a list is at most the largest of the list. -/
theorem le_foldr_max_of_mem {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.foldr max 0
  | [], h => by simp at h
  | a :: l, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max_of_mem h') (le_max_right _ _)

/-- The memo of a search has room for `rdmax + 1` entries (`Program.queryRoom`): within the room cap
`2 ^ 61` bytes, at `bEntry` bytes an entry, that is at most `2 ^ 56` entries. -/
theorem rdmax_succ_le {P : Ir.Program} {A : Ir.Annotations} {N : Nat}
    (hroom : P.queryRoom A N ≤ Ir.Room.roomCap) : Ir.Room.rdmax P A N + 1 ≤ 2 ^ 56 := by
  have h : (Ir.Room.rdmax P A N + 1) * Ir.Room.bEntry ≤ P.queryRoom A N := by
    unfold Ir.Program.queryRoom
    exact le_foldr_max_of_mem (by simp)
  have h2 := le_trans h hroom
  unfold Ir.Room.bEntry Ir.Room.roomCap at h2
  omega

/-- The memo of a search of a planned program, whose entries have been at most `rdmax + 1` (the
high-water mark that the query state keeps, `MemoHigh.push`, `pop_high_spec`), fits in bytes: the
buffer of its entries, its entries and its slots. -/
theorem MemoHigh.bytes_of_room {m : eval.outcome.Memo} {P : Ir.Program} {A : Ir.Annotations}
    {N : Nat} (h : MemoHigh m (Ir.Room.rdmax P A N + 1))
    (hroom : P.queryRoom A N ≤ Ir.Room.roomCap) :
    VecFits (Ir.Room.rdmax P A N + 1) entryBytes ∧ VecFits m.entries.val.length entryBytes ∧
      VecFits m.slots.val.length slotBytes :=
  h.bytes (rdmax_succ_le hroom)

end Lemma.Bytes
