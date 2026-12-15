module
public import Proofs.Machine.BytesStep
public import Proofs.Machine.Bytes
public import Proofs.Query.RustSearchLoop

/-! Package M (the machine): the call of `step` that the query makes (`search`, astep.rs:431), in the
form of `StepStatesFit`. Every state of the loop of `search` that still searches (`LoopInv`) holds a
well formed heap with small cells (`WfHeap`, `CellsSmall`) and at most
`heap0 + T * (Cost + 5)` cells besides the objects of `Ob` not held at the start (`Grow`), at most
the room `Lim` of the search (`LoopRoom.lim`, `cells_le_lim`); so the heap
fits in bytes (`heapBytes_of_cells`) once `Lim` cells fit at the bytes of a `KeyedIndex`, and at the
call of `step` on it (`StepEnv`) the states of `step` fit (`stepStatesBytes`).

What the query parts give at that call (`c9_split.md`, "For C10a"): `LoopHyp L Lim ..` of the search
(its fields `wit` and `room`), `StepEnv` at every node (`node_env`), and the room in bytes
`VecFits Lim keyedIndexBytes`.

The memo of the search (`search_memoHigh`, `searchMemo_fits`): in every state of the loop it has had
at most `|fixedR| + D` entries; within `rdmax + 1` it fits in bytes. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Lemma.Link.QuerySearch

/-- **The heap of a state of `search` that still searches fits in bytes**, when the room `Lim` of
the search does at the bytes of a `KeyedIndex`. -/
theorem search_heapBytes {L : LoopEnv} {Lim : Nat} {p : ir.program.Program}
    {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request}
    {place : eval.outcome.Place} {mode : eval.query.astep.Mode} {reps : eval.query.astep.ReadReps}
    {limit : Usize} (H : LoopHyp L Lim p a t r place mode reps limit) (st : LState)
    (hinv : LoopInv L st) (hs : st.2.2.2.2.2.2.2 = true) (hroom : VecFits Lim keyedIndexBytes) :
    HeapBytes st.1 := by
  obtain ⟨heap, depths, memo, choices, g, missing, seen, searching⟩ := st
  simp only at hs
  subst hs
  obtain ⟨-, hw, hcs, -, hlv, -⟩ := hinv
  obtain ⟨fsR, lfs, hlive, -, hcells⟩ := hlv rfl
  obtain ⟨-, -, -, -, ⟨-, hlt, -⟩, -⟩ := live_facts H.wit hlive
  have hc : heap.cells.val.length ≤ Lim := cells_le_lim H.room (le_of_lt hlt) hcells
  exact heapBytes_of_cells hw hcs (VecFits.mono hroom hc le_rfl)

/-- **The call of `step` in `search`** (astep.rs:431), in the form of `StepStatesFit`: at every
state of the loop that still searches, on its heap, with `StepEnv` at the call, the chains of
earlier cells and the vectors of `unique` and `index` fit, when the room `Lim` of the search fits
at the bytes of a `KeyedIndex`. -/
theorem searchStep_fits {L : LoopEnv} {Lim : Nat} {p : ir.program.Program}
    {a : ir.annotations.Annotations} {t : eval.context.Tables} {r : eval.request.Request}
    {place : eval.outcome.Place} {mode : eval.query.astep.Mode} {reps : eval.query.astep.ReadReps}
    {limit : Usize} (H : LoopHyp L Lim p a t r place mode reps limit) (st : LState)
    (hinv : LoopInv L st) (hs : st.2.2.2.2.2.2.2 = true) (hroom : VecFits Lim keyedIndexBytes)
    {ctx : eval.context.Ctx} {LL : Limits} {memo : eval.outcome.Memo} {es : List Entry}
    (hE : StepEnv ctx st.1 L.c LL memo es) : StepStatesFit ctx st.1 L.c :=
  stepStatesBytes ctx st.1 L.c LL memo es hE (search_heapBytes H st hinv hs hroom)

/-- **The memo of `search` in every state of its loop** (`LoopInv`, searching or not): it has had
at most the fixed entries and one entry per place read (`MemoHigh memo (|fixedR| + D)`, kept by
`Memo::push` and `Memo::pop`). -/
theorem search_memoHigh {L : LoopEnv} (st : LState) (hinv : LoopInv L st) :
    Lemma.Bytes.MemoHigh st.2.2.1 (L.fixedR.length + L.D) := by
  obtain ⟨heap, depths, memo, choices, g, missing, seen, searching⟩ := st
  exact hinv.2.2.2.2.2.2

/-- **The memo of `search` fits in bytes in every state of its loop**, when the fixed entries and
the places read are at most `rdmax + 1` (the room of the plan charges `(rdmax + 1) * bEntry` for
the memo of a search, `Program.queryRoom`): the buffer of its entries that `Memo::pop` keeps, its
entries and its slots (`MemoHigh.bytes_of_room`). -/
theorem searchMemo_fits {L : LoopEnv} {P : Ir.Program} {A : Ir.Annotations} {N : Nat}
    (st : LState) (hinv : LoopInv L st) (hR : L.fixedR.length + L.D ≤ Ir.Room.rdmax P A N + 1)
    (hroom : P.queryRoom A N ≤ Ir.Room.roomCap) :
    VecFits (Ir.Room.rdmax P A N + 1) entryBytes ∧ VecFits st.2.2.1.entries.val.length entryBytes ∧
      VecFits st.2.2.1.slots.val.length slotBytes :=
  ((search_memoHigh st hinv).mono hR).bytes_of_room hroom

end Lemma.Machine
