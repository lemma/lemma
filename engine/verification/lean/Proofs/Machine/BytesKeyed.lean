module
public import Proofs.Machine.BytesChains
public import Proofs.Steps.StepKeyed
public import Proofs.Steps.KeyedOut
public import Proofs.Steps.KeyedSweep
public import Proofs.Steps.StepKeyedItems

/-! Package M (the machine): the vectors of the loops of `unique` and `index` (the kind K3 of the
classification in the notes: `engine/src/core/eval/keyed.rs` and `item_outcomes` of
`engine/src/core/eval/steps_lists.rs`), each from the invariant of its loop, with the bounds that the run
gives at the call:

- the operand is a list of at most `2 ^ 30` elements (`ListRoom.asList_len`, from `CellsSmall`);
- each element reads its instance and at most `largest` parts of its key (`Program.KeyOk` of a
  planned program, `keys_os_len_largest`), so the outcomes and values are at most `2 ^ 51`;
- the rows and the parts of their keys are the values (`kd_pr_length`), so every vector of the
  table, of rows, parts, requirements, groups or marks, has at most `2 ^ 51` items, or `2 ^ 52`
  for a part of a key pushed after the parts found so far. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.Lists

namespace Lemma.Machine

open Lemma.Link Lemma.Ir

/-- The size in bytes of a `Requirement` (Rust `size_of::<Requirement>()`, pinned by the size test
of the heap). -/
def requirementBytes : Nat := 80

/-- The size in bytes of an `Outcome` (Rust `size_of::<Outcome>()`, pinned by the size test of the
heap). -/
def outcomeBytes : Nat := 16

/-- A vector of at most `2 ^ 52` items no larger than a cell fits in bytes. -/
theorem keyed_vec_fits {n b : Nat} (hn : n ≤ 2 ^ 52) (hb : b ≤ cellBytes) : VecFits n b := by
  unfold VecFits isizeMax
  unfold cellBytes at hb
  have : (2 * n + 4) * b ≤ (2 * 2 ^ 52 + 4) * 96 := Nat.mul_le_mul (by omega) hb
  omega

/-! ## The bounds at the call -/

/-- The rows of a table and the parts of their keys are its values. -/
theorem rows_flat_eq (P : Program) (xs : List Value) (rl : List (Instance × List Value))
    (h : P.parseRows xs.length xs = some rl) :
    rl.length + (rl.flatMap (·.2)).length = xs.length := by
  have hs := kd_pr_length P xs.length xs rl (le_refl _) h
  rw [← hs]
  clear hs h
  induction rl with
  | nil => simp
  | cons r rl ih => simp only [List.length_cons, List.flatMap_cons, List.length_append,
      List.map_cons, List.sum_cons]; omega

/-- **The link of K3**: the operand of `unique` or `index` is a list of at most `2 ^ 30` elements
(`CellsSmall`, through `ListRoom`); the outcomes that the rule reads are at most `2 ^ 51` (each
element its instance and the parts of its key, at most `largest`: `Program.KeyOk` and `TooLarge`
of the planned program); the values are the outcomes; the rows of the table and the parts of
their keys are the values; the requirements are at most the empty parts and the rows. -/
theorem keyed_link {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    {nodes : List ir.program.Node} {vv : Nat} {x : Value} (hx : ValueRep nodes heap vv x)
    {ts : List Thunk} (hts : x.asList? = some ts) {M : Memo} {rs : List Place}
    {os : List Outcome} (hk : Keys c M ts rs os) :
    ts.length ≤ 2 ^ 30 ∧ os.length ≤ 2 ^ 51 ∧
      ∀ xs, os.mapM Outcome.value? = some xs → xs.length = os.length ∧
        ∀ rl, c.prog.parseRows xs.length xs = some rl →
          rl.length + (rl.flatMap (·.2)).length = xs.length ∧
          ∀ index, (KdReqs index rl).length ≤ xs.length := by
  have hn30 : ts.length ≤ 2 ^ 30 := (listRoom_of_env hE).asList_len hx hts
  have hos : os.length ≤ 2 ^ 51 := by
    have h1 := keys_os_len_largest hE hk
    have h2 : ts.length * (1 + largest) ≤ 2 ^ 30 * (1 + largest) := Nat.mul_le_mul hn30 le_rfl
    unfold largest at h1 h2
    omega
  refine ⟨hn30, hos, fun xs hxs => ⟨?_, fun rl hp => ⟨rows_flat_eq _ xs rl hp, fun index => ?_⟩⟩⟩
  · have := ListKeysProof.mapM_length_some hxs
    omega
  · have hrf := rows_flat_eq _ xs rl hp
    have hc := conflictKeys_length rl
    have he := emptyParts_length rl
    unfold KdReqs
    cases index <;> simp only [List.length_append, List.length_map] <;> split_ifs <;>
      simp only [List.length_map, List.length_nil] <;> omega

/-! ## Every state of every loop of K3 -/

/-- **`parse_rows`** (keyed.rs, its loop): in every state (`kd_parse_rows_loop_spec`: the rows are
those of `rl`, at most the values read), the rows fit. -/
theorem parseRowsLoop_fits {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {vs : Slice Usize} (hvs : vs.val.length ≤ 2 ^ 51) (rows : alloc.vec.Vec eval.heap.Row)
    (i : Usize) (rl : List (Instance × List Value)) (hi : i.val ≤ vs.val.length)
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl) (hrl : rl.length ≤ i.val) :
    VecFits rows.val.length rowBytes := by
  have := kd_rowsRep_length hrows
  exact keyed_vec_fits (by omega) (by simp [rowBytes, cellBytes])

/-- **`empty_parts`** (keyed.rs, the loop over the rows): in every state (`kd_empty_parts_loop_spec`
from no parts: the parts found and the empty parts of the rows left are the empty parts of all),
the parts fit. -/
theorem emptyPartsLoop_fits {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (rl : List (Instance × List Value)) (hfl : (rl.flatMap (·.2)).length ≤ 2 ^ 51)
    (parts : alloc.vec.Vec Usize) (i : Nat) (L' : List Value)
    (hp : List.Forall₂ (ValueRep nodes heap) (ids parts) L')
    (hL : L' ++ ((rl.drop i).flatMap (·.2)).filter KdEmptyB = ((rl.flatMap (·.2))).filter KdEmptyB) :
    parts.val.length ≤ (rl.flatMap (·.2)).length ∧ VecFits parts.val.length idBytes := by
  have h1 : parts.val.length = L'.length := by simpa [ids] using hp.length_eq
  have h2 := congrArg List.length hL
  simp only [List.length_append] at h2
  have h3 := List.length_filter_le KdEmptyB (rl.flatMap (·.2))
  have hle : parts.val.length ≤ (rl.flatMap (·.2)).length := by omega
  exact ⟨hle, keyed_vec_fits (by omega) (by simp [idBytes, cellBytes])⟩

/-- **`with_empty_parts`** (keyed.rs, the loop over the parts of one key): it starts from the parts
of the state of `empty_parts` and adds at most the parts of the key of a row
(`kd_with_empty_parts_loop_spec`: `r ≤ parts + (key - k)`), so every state fits. -/
theorem withEmptyPartsLoop_fits (rl : List (Instance × List Value)) (hfl : (rl.flatMap (·.2)).length ≤ 2 ^ 51)
    {I : Instance} {kvs : List Value} (hr : (I, kvs) ∈ rl) (key parts q : alloc.vec.Vec Usize)
    (k : Nat) (hparts : parts.val.length ≤ (rl.flatMap (·.2)).length)
    (hkey : key.val.length = kvs.length)
    (hq : q.val.length + (key.val.length - k) ≤ parts.val.length + key.val.length) :
    VecFits q.val.length idBytes := by
  have := kd_key_le_flat hr
  exact keyed_vec_fits (by simp only at this; omega) (by simp [idBytes, cellBytes])

/-- A group of rows: distinct rows of the table. -/
theorem members_length_le {members : List Nat} {n : Nat} (hnd : members.Nodup)
    (hlt : ∀ m ∈ members, m < n) : members.length ≤ n :=
  Lemma.Link.HeapSpec.nodup_length_le_of_lt hnd hlt

/-- **`sweep_group`, first loop** (keyed.rs): in every state (`kd_sweep_starts_spec`: one start per
member read), the starts fit: the members are distinct rows of the table (`KdRowAt`). -/
theorem sweepStartsLoop_fits (rows : Slice eval.heap.Row) (hrl : rows.val.length ≤ 2 ^ 51)
    (rl : List (Instance × List Value)) (members : Slice Usize) (p : Usize)
    (hnd : (members.val.map (·.val)).Nodup)
    (hms : ∀ m ∈ members.val, KdRowAt rows rl p.val m.val) (starts : alloc.vec.Vec Usize) (i : Usize)
    (hi : i.val ≤ members.val.length) (hl : starts.val.length = i.val) :
    VecFits starts.val.length idBytes := by
  have hm := members_length_le hnd (n := rows.val.length) (fun m hm => by
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
    exact (hms m' hm').1)
  simp only [List.length_map] at hm
  exact keyed_vec_fits (by omega) (by simp [idBytes, cellBytes])

/-- **`group_marks`, the rows of a kind** (keyed.rs): in every state (`kd_of_kind_spec`: the members
of the kind among those read), the rows of the kind fit. -/
theorem ofKindLoop_fits (rows : Slice eval.heap.Row) (hrl : rows.val.length ≤ 2 ^ 51)
    (rl : List (Instance × List Value)) (members : Slice Usize) (p : Usize)
    (hnd : (members.val.map (·.val)).Nodup)
    (hms : ∀ m ∈ members.val, KdRowAt rows rl p.val m.val) (ok : alloc.vec.Vec Usize) (i : Nat)
    (f : Usize → Bool) (hok : ok.val = (members.val.take i).filter f) :
    VecFits ok.val.length idBytes := by
  have hm := members_length_le hnd (n := rows.val.length) (fun m hm => by
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
    exact (hms m' hm').1)
  simp only [List.length_map] at hm
  have : ok.val.length ≤ members.val.length := by
    rw [hok]
    exact (List.length_filter_le _ _).trans (List.length_take_le' _ _)
  exact keyed_vec_fits (by omega) (by simp [idBytes, cellBytes])

/-- A group of `KdGroupsOk` and the rows of a kind of it are distinct rows of the table: what
`sweepStartsLoop_fits` and `ofKindLoop_fits` take of their members at the call of `group_marks`
from `conflict_rows` (`kd_marks_loop_spec`). -/
theorem groupsOk_members {rl : List (Instance × List Value)} {marks : eval.table.KeyTable}
    {K : List Nat} {gs : List (List Nat)} (H : KdGroupsOk rl marks K gs) {g : Nat}
    (f : Nat → Bool) :
    ((gs.getD g []).filter f).Nodup ∧ ∀ m ∈ (gs.getD g []).filter f, m < rl.length := by
  have hnd := (kd_groupsOk_disjoint H).1
  refine ⟨?_, fun m hm => ?_⟩
  · apply List.Nodup.filter
    by_cases hg : g < gs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some]
      exact hnd _ (List.getElem_mem hg)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
  · have hk := kd_groupsOk_mem H (List.mem_filter.mp hm).1
    unfold KdKept at hk
    exact hk.1

/-- **`conflict_rows`, first loop** (keyed.rs): in every state (`kd_keep_spec`: the kept rows among
those read, at most as many marks as rows read, and at most `max 16 (4 * entries)` slots of the
marks), the kept rows, the entries and the slots of the marks fit. -/
theorem keepLoop_fits (rows : Slice eval.heap.Row) (hrl : rows.val.length ≤ 2 ^ 51)
    (rl : List (Instance × List Value)) (kept : alloc.vec.Vec Usize) (marks : eval.table.KeyTable)
    (i : Usize) (hi : i.val ≤ rows.val.length)
    (hkept : kept.val.map (·.val) = (List.range i.val).filter (kdKeptB rl))
    (hne : marks.entries.val.length ≤ i.val)
    (hsl : marks.slots.val.length ≤ max 16 (4 * marks.entries.val.length)) :
    VecFits kept.val.length idBytes ∧ VecFits marks.entries.val.length keyEntryBytes ∧
      VecFits marks.slots.val.length slotBytes := by
  have h1 : kept.val.length ≤ i.val := by
    have := congrArg List.length hkept
    rw [List.length_map] at this
    rw [this]; exact (List.length_filter_le _ _).trans (by simp)
  exact ⟨keyed_vec_fits (by omega) (by simp [idBytes, cellBytes]),
    keyed_vec_fits (by omega) (by simp [keyEntryBytes, cellBytes]),
    Lemma.Bytes.vecFits_slots hsl (by omega)⟩

/-- **`conflict_rows`, second loop** (keyed.rs): in every state (`KdGroupsInv` of
`kd_groups_spec`: at most one group per kept row read, a next for each group, the members of the
groups the kept rows read, at most one first per group, and at most `max 16 (4 * entries)` slots
of the firsts), the groups, each group, the nexts and the entries and the slots of the firsts
fit. -/
theorem groupsLoop_fits {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (rows : Slice eval.heap.Row) (hrl : rows.val.length ≤ 2 ^ 51)
    (rl : List (Instance × List Value)) (marks : eval.table.KeyTable)
    (kept : alloc.vec.Vec Usize) (hK : kept.val.length ≤ rows.val.length)
    (groups : alloc.vec.Vec (alloc.vec.Vec Usize)) (next : alloc.vec.Vec (Option Usize))
    (firsts : eval.table.KeyTable) (i : Usize) (hi : i.val ≤ kept.val.length)
    (H : KdGroupsInv nodes heap rl marks (kept.val.map (·.val)) i.val (kdGs groups.val)
      (next.val.map (·.map (·.val))) firsts) :
    VecFits groups.val.length chunkBytes ∧ (∀ g ∈ groups.val, VecFits g.val.length idBytes) ∧
      VecFits next.val.length optUsizeBytes ∧ VecFits firsts.entries.val.length keyEntryBytes ∧
      VecFits firsts.slots.val.length slotBytes := by
  have hgl : (kdGs groups.val).length = groups.val.length := by simp [kdGs]
  have hnl : (next.val.map (·.map (·.val))).length = next.val.length := by simp
  have h1 := H.le
  have h2 := H.len_next
  have h3 := H.room
  have hfl : (kdGs groups.val).flatten.length ≤ i.val := by
    rw [H.perm.length_eq]; simp
  refine ⟨keyed_vec_fits (by omega) (by simp [chunkBytes, cellBytes]), fun g hg => ?_,
    keyed_vec_fits (by omega) (by simp [optUsizeBytes, cellBytes]),
    keyed_vec_fits (by omega) (by simp [keyEntryBytes, cellBytes]),
    Lemma.Bytes.vecFits_slots H.slots (by omega)⟩
  have hmem : g.val.map (·.val) ∈ kdGs groups.val := List.mem_map.mpr ⟨g, hg, rfl⟩
  have hle : (g.val.map (·.val)).length ≤ (kdGs groups.val).flatten.length :=
    (List.sublist_flatten_of_mem hmem).length_le
  simp only [List.length_map] at hle
  exact keyed_vec_fits (by omega) (by simp [idBytes, cellBytes])

/-- **`conflict_rows`, third and fourth loops** (keyed.rs): the marks of the rows, `false` for the
rows read (`kd_unmarked_spec`), then one per row while the groups are marked (`kd_marks_loop_spec`,
`KdSet` keeps the length), fit. -/
theorem markedLoop_fits (rows : Slice eval.heap.Row) (hrl : rows.val.length ≤ 2 ^ 51)
    (marked : alloc.vec.Vec Bool) (hm : marked.val.length ≤ rows.val.length) :
    VecFits marked.val.length 1 :=
  keyed_vec_fits (by omega) (by simp [cellBytes])

/-- **`conflict_rows`, last loop** (keyed.rs): in every state (`kd_collect_spec`: the marked rows
among those read), the conflicting rows fit. -/
theorem collectLoop_fits (marked : alloc.vec.Vec Bool) (hml : marked.val.length ≤ 2 ^ 51)
    (out : alloc.vec.Vec Usize) (i : Nat) (hi : i ≤ marked.val.length)
    (hout : out.val.map (·.val) = (List.range i).filter (fun j => marked.val[j]? == some true)) :
    VecFits out.val.length idBytes := by
  have : out.val.length ≤ i := by
    have := congrArg List.length hout
    rw [List.length_map] at this
    rw [this]; exact (List.length_filter_le _ _).trans (by simp)
  exact keyed_vec_fits (by omega) (by simp [idBytes, cellBytes])

/-- **`keyed_rows`, the requirements** (keyed.rs, both loops): in every state of the first
(`kd_req_empties_spec` from no requirement) and of the second (`kd_req_keys_spec` from the
requirements of the first), the requirements are at most the empty parts and the conflicting rows,
at most the values (`keyed_link`), so they fit at `requirementBytes`. -/
theorem reqsLoop_fits {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (R full rest : List Requirement) (q : alloc.vec.Vec eval.heap.Requirement)
    (R' : List Requirement) (hq : List.Forall₂ (RequirementRep nodes heap) q.val R')
    (hR : R' ++ rest = R ++ full) (hn : R.length + full.length ≤ 2 ^ 52) :
    VecFits q.val.length requirementBytes := by
  have h1 := hq.length_eq
  have h2 := congrArg List.length hR
  simp only [List.length_append] at h2
  exact keyed_vec_fits (by omega) (by simp [requirementBytes, cellBytes])

/-- The ids that a requirement `KeysDistinct` copies (`copy_ids` of the key of a conflicting row, a
part of the values) fit. -/
theorem keyCopy_fits (vs : Slice Usize) (hvs : vs.val.length ≤ 2 ^ 51) (copy : alloc.vec.Vec Usize)
    (key : Slice Usize) (hkey : key.val.length ≤ vs.val.length)
    (hc : copy.val.length ≤ key.val.length) :
    VecFits copy.val.length idBytes :=
  keyed_vec_fits (by omega) (by simp [idBytes, cellBytes])

/-- **`item_outcomes`** (steps_lists.rs, the loop over the items and its two inner loops): in every
state of the outer loop (`item_outcomes_loop_spec`: the outcomes of the items read) and of the inner
ones (`item_copy_loop_spec`: those and a prefix of the outcomes of the item), the outcomes are at
most all of them, at most `2 ^ 51` (`keyed_link`), so they fit. -/
theorem itemOutcomesLoop_fits (iss : List (List Outcome)) (hfl : iss.flatten.length ≤ 2 ^ 51)
    (os : alloc.vec.Vec eval.outcome.Outcome) (j : Nat) (outs : List Outcome)
    (hj : iss[j]? = some outs) (k : Nat)
    (hos : os.val.length ≤ (iss.take j).flatten.length + k) (hk : k ≤ outs.length) :
    VecFits os.val.length outcomeBytes := by
  have := flatten_take_succ_len iss j outs hj
  simp only [List.length_append] at this
  exact keyed_vec_fits (by omega) (by simp [outcomeBytes, cellBytes])

/-- The state of the outer loop of `item_outcomes` between two items. -/
theorem itemOutcomesOuter_fits {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (iss : List (List Outcome)) (hfl : iss.flatten.length ≤ 2 ^ 51)
    (os : alloc.vec.Vec eval.outcome.Outcome) (j : Nat)
    (hos : List.Forall₂ (OutcomeRep nodes heap) os.val (iss.take j).flatten) :
    VecFits os.val.length outcomeBytes := by
  have h1 := hos.length_eq
  have h2 : (iss.take j).flatten.length ≤ iss.flatten.length := by
    have : iss.flatten = (iss.take j).flatten ++ (iss.drop j).flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    rw [this, List.length_append]; omega
  exact keyed_vec_fits (by omega) (by simp [outcomeBytes, cellBytes])

end Lemma.Machine

namespace Lemma.Machine

open Lemma.Link Lemma.Ir

/-- **The premises of the loops of K3 at `keyed_out`**, from `keyed_link` (`xs ≤ 2 ^ 51`): the values,
the rows, the parts of the keys are at most `2 ^ 51`, and the requirements of both loops of
`keyed_rows` (the empty parts, then the conflicting rows, at most the rows) at most `2 ^ 52`. -/
theorem keyed_out_bounds {nodes : List ir.program.Node} {heap : eval.heap.Heap} (P : Program)
    {vs : Slice Usize} {xs : List Value} (hx51 : xs.length ≤ 2 ^ 51)
    (hvs : ValuesRep nodes heap vs xs) {rl : List (Instance × List Value)}
    (hp : P.parseRows xs.length xs = some rl) {rows : List eval.heap.Row}
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows rl) :
    vs.val.length ≤ 2 ^ 51 ∧ rows.length ≤ 2 ^ 51 ∧ (rl.flatMap (·.2)).length ≤ 2 ^ 51 ∧
      (emptyParts rl).length + rows.length ≤ 2 ^ 52 := by
  have hlen : xs.length = vs.val.length := by
    have := hvs.length_eq
    simpa using this.symm
  have hrf := rows_flat_eq P xs rl hp
  have hr := kd_rowsRep_length hrows
  have he := emptyParts_length rl
  refine ⟨by omega, by omega, by omega, by omega⟩

end Lemma.Machine
