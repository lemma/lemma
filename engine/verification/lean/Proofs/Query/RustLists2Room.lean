module
public import Proofs.Room.ReadMax

public import Proofs.Query.RustLists2Run
public import Proofs.Bytes.MemoHigh
public import Specification.Ir.Room
public import Proofs.Steps.ListsATop
public import Proofs.Steps.StepKeyedLoop

/-! **The rooms of `keyed` and `lookup` from the room of the query**
(`Program.queryRoom`, which planning checks: `Planned.hroom`, `queryRoom ≤ roomCap`).

What `keyed` makes at a place of `unique l` or `index l` grows with the elements of the list and,
per element, with the instance values of its place and their key places (`elemGrow`, `elemReads`,
`elemVals`). The planner counts exactly these at the occurrence of the place: the elements by the
length of the operand (`Room.len o.al`), the instances its elements may force to by
`(o.kidW P A N 0).ei`, the key places per instance by `Room.κ P`. All three meet in the reads of one
record (`Occ.rrOne`: `1 + (1 + κ) * len al + el + ei * κ`), which `rrmax` and the sets of a record
(`tableBytes recSet`) charge, so `queryRoom ≤ roomCap` bounds them by `2 ^ 56`. The heap is
charged by its first entry (`(H0 + Hq) * bCell`).

The link from the run to the count at the place (`KeyedCount`: an occurrence that covers the
place, the list at most its length, the instance values at most its `ei`) and the cells of the
heap at most `H0 + Hq` are the obligations O3, O4 and O12 of the room, stated
over the run that `QueryRun` models; they stay named premises here.

- `kappa_pos`: a key of `unique`/`index` (`KeyParts`) makes `κ ≥ 1`.
- `keyGrow_le`: an instance value has at most `κ` key places.
- `room_cells`, `rrOne_le_room`, `rrOne_keyed`: the terms of `queryRoom` above.
- `keyed_rooms`: the four rooms of the loop of `keys_of_list` (`elems_loop_spec`). -/

@[expose] public section

namespace Lemma.Link.QueryLists

open Aeneas Aeneas.Std Lemma.Ir

/-- **Premise (the count of the room at a `unique`/`index` place; obligations O3 and O4 of the room,
from `QueryRun`)**: some occurrence of the planner's count covers the place of
`unique l` or `index l`; the list `ts` there has at most the length the count gives its operand,
and the instance values of its elements (`elemVals` of the records `R` read) are at most the
instances the count gives its elements (`ei` of the operand); the occurrence has a frame at least
(`1 ≤ o.F`: the place is in one of its frames). -/
def KeyedCount (P : Program) (A : Annotations) (N : Nat) (l : Expr) (ts : List Thunk)
    (R : Place → ARep) : Prop :=
  ∃ o ∈ Room.occs P A N, (o.e = .unique l ∨ o.e = .index l) ∧ 1 ≤ o.F ∧ ts.length ≤ Room.len o.al ∧
    (ts.map fun t => (elemVals R t).length).sum ≤ (o.kidW P A N 0).ei

/-- The key of `unique` and `index` (`KeyParts`) makes `κ` positive. -/
theorem kappa_pos {P : Program} {s : Finset Nat} {ps : List KeyPart} (h : KeyParts P s ps) :
    1 ≤ Room.κ P := by
  obtain ⟨⟨d, hd⟩, hall⟩ := h
  obtain ⟨D, hD, hk, -⟩ := hall d hd
  have := key_le_kappa hD
  have : 0 < D.key.length := List.length_pos_iff.mpr hk
  omega

/-- The key places of an instance: at most `κ`. -/
theorem keyPlaces_len_le_kappa {P : Program} {j : Instance} {ps : List Place}
    (hk : keyPlaces P j = some ps) : ps.length ≤ Room.κ P := by
  have hl := keyLen_of_keyPlaces hk
  unfold Program.keyLen at hl
  cases hD : P.definitions[j.definition]? with
  | none => simp [hD] at hl
  | some D =>
    simp [hD] at hl
    rw [← hl]
    exact key_le_kappa hD

/-- An instance value has at most `κ` key places. -/
theorem keyGrow_le (P : Program) (u : Value) : keyGrow P u ≤ Room.κ P := by
  unfold keyGrow
  cases u with
  | inst j =>
    simp only
    cases hk : keyPlaces P j with
    | none => simp
    | some ps =>
      simp only [Option.map_some, Option.getD_some]
      have hl := keyLen_of_keyPlaces hk
      unfold Program.keyLen at hl
      cases hD : P.definitions[j.definition]? with
      | none => simp [hD] at hl
      | some D =>
        simp [hD] at hl
        rw [← hl]
        exact key_le_kappa hD
  | _ => simp

/-- The key places of values together: at most `κ` each. -/
theorem keyGrow_sum_le (P : Program) (vs : List Value) :
    (vs.map (keyGrow P)).sum ≤ Room.κ P * vs.length := by
  induction vs with
  | nil => simp
  | cons u vs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := keyGrow_le P u
    rw [Nat.mul_succ]
    omega

/-- The heap of the query in cells, `H0 + Hq`, is charged at `bCell` bytes a cell. -/
theorem room_cells {P : Program} {A : Annotations} {N : Nat}
    (hroom : P.queryRoom A N ≤ Room.roomCap) : Room.H0 P A N + Room.Hq P A N ≤ 2 ^ 55 := by
  have h : (Room.H0 P A N + Room.Hq P A N) * Room.bCell ≤ P.queryRoom A N := by
    unfold Program.queryRoom
    exact Lemma.Bytes.le_foldr_max_of_mem (by simp)
  have h2 := le_trans h hroom
  unfold Room.bCell Room.roomCap at h2
  omega

/-- The reads of one record are charged by the sets of a record (`tableBytes recSet`). -/
theorem rrmax_le_room {P : Program} {A : Annotations} {N : Nat}
    (hroom : P.queryRoom A N ≤ Room.roomCap) : Room.rrmax P A N ≤ 2 ^ 56 := by
  have h : Room.tableBytes (max (max (Room.rrmax P A N) (Room.elmax P A N))
      (max (Room.famax P A N) (Room.vmax P A N))) ≤ P.queryRoom A N := by
    unfold Program.queryRoom
    exact Lemma.Bytes.le_foldr_max_of_mem (by simp)
  have h2 := le_trans h hroom
  unfold Room.tableBytes Room.bUsize Room.roomCap at h2
  have : Room.rrmax P A N ≤ max (max (Room.rrmax P A N) (Room.elmax P A N))
      (max (Room.famax P A N) (Room.vmax P A N)) := le_max_of_le_left (le_max_left _ _)
  omega

/-- The reads of the record of an occurrence the planner counts: at most `2 ^ 56`. -/
theorem rrOne_le_room {P : Program} {A : Annotations} {N : Nat}
    (hroom : P.queryRoom A N ≤ Room.roomCap) {o : Room.Occ} (ho : o ∈ Room.occs P A N) :
    o.rrOne P A N ≤ 2 ^ 56 := by
  have h : o.rrOne P A N ≤ Room.rrmax P A N := Room.rrOne_le_rrmax ho
  exact le_trans h (rrmax_le_room hroom)

/-- The reads of the record of `unique l` or `index l`: the list, per element its place and the
places of a key, and per instance its key places. -/
theorem rrOne_keyed (P : Program) (A : Annotations) (N : Nat) {o : Room.Occ} {l : Expr}
    (hoe : o.e = .unique l ∨ o.e = .index l) :
    1 + (1 + Room.κ P) * Room.len o.al + (o.kidW P A N 0).ei * Room.κ P ≤ o.rrOne P A N := by
  unfold Room.Occ.rrOne Room.Occ.rdW
  rcases hoe with h | h <;>
  · simp only [h, Room.rd0, Room.rd1, Expr.bodyOp?]
    omega

/-- The key places of the instance values of elements together: at most `κ` each. -/
theorem keys_sum_le (P : Program) (R : Place → ARep) (ts : List Thunk) :
    (ts.map fun t => ((elemVals R t).map (keyGrow P)).sum).sum ≤
      Room.κ P * (ts.map fun t => (elemVals R t).length).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    have := keyGrow_sum_le P (elemVals R t)
    rw [Nat.mul_add]
    omega

theorem elemGrow_sum (P : Program) (R : Place → ARep) (ts : List Thunk) :
    (ts.map (elemGrow P R)).sum =
      2 * ts.length + (ts.map fun t => ((elemVals R t).map (keyGrow P)).sum).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, elemGrow]; ring

theorem elemReads_sum (P : Program) (R : Place → ARep) (ts : List Thunk) :
    (ts.map (elemReads P R)).sum =
      ts.length + (ts.map fun t => ((elemVals R t).map (keyGrow P)).sum).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, elemReads]; ring

/-- The four rooms of the loop of `keys_of_list` (`elems_loop_spec`), from the room of the query,
the count at the place (`KeyedCount`), the key of the operator (`κ ≥ 1`) and the heap within the
query's cells. -/
theorem keyed_rooms {P : Program} {A : Annotations} {N : Nat} {l : Expr} {ts : List Thunk}
    {R : Place → ARep} {cells : Nat}
    (hroom : P.queryRoom A N ≤ Room.roomCap) (hcount : KeyedCount P A N l ts R)
    (hκ : 1 ≤ Room.κ P) (hcells : cells ≤ Room.H0 P A N + Room.Hq P A N) :
    cells + (ts.map (elemGrow P R)).sum + 2 ^ 45 + 1 ≤ 2 ^ 64 - 1 ∧
      (ts.map (elemReads P R)).sum ≤ 2 ^ 64 - 1 ∧
      (ts.map fun t => (elemVals R t).length).sum < 2 ^ 64 - 1 ∧
      ts.length + 1 < 2 ^ 64 - 1 := by
  obtain ⟨o, ho, hoe, -, hlen, hei⟩ := hcount
  have hr := rrOne_le_room hroom ho
  have hk := rrOne_keyed P A N hoe
  have hc := room_cells hroom
  have hkeys := keys_sum_le P R ts
  rw [elemGrow_sum, elemReads_sum]
  have hVE := Nat.mul_le_mul_left (Room.κ P) hei
  have hVK := Nat.le_mul_of_pos_left (ts.map fun t => (elemVals R t).length).sum hκ
  have hL : ts.length ≤ (1 + Room.κ P) * Room.len o.al :=
    le_trans hlen (Nat.le_mul_of_pos_left _ (by omega))
  have hEK : Room.κ P * (o.kidW P A N 0).ei = (o.kidW P A N 0).ei * Room.κ P := Nat.mul_comm _ _
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- **The rooms of `keys_of_list` in numbers**: the heap within the query's cells and the cells
the loop makes within `2 ^ 58`, the reads and the pool within `2 ^ 56`. -/
theorem keyed_rooms_num {P : Program} {A : Annotations} {N : Nat} {l : Expr} {ts : List Thunk}
    {R : Place → ARep} {cells : Nat}
    (hroom : P.queryRoom A N ≤ Room.roomCap) (hcount : KeyedCount P A N l ts R)
    (hκ : 1 ≤ Room.κ P) (hcells : cells ≤ Room.H0 P A N + Room.Hq P A N) :
    cells + (ts.map (elemGrow P R)).sum ≤ 2 ^ 58 ∧
      (ts.map (elemReads P R)).sum ≤ 2 ^ 56 ∧
      (ts.map fun t => (elemVals R t).length).sum ≤ 2 ^ 56 := by
  obtain ⟨o, ho, hoe, -, hlen, hei⟩ := hcount
  have hr := rrOne_le_room hroom ho
  have hk := rrOne_keyed P A N hoe
  have hc := room_cells hroom
  have hkeys := keys_sum_le P R ts
  rw [elemGrow_sum, elemReads_sum]
  have hVE := Nat.mul_le_mul_left (Room.κ P) hei
  have hVK := Nat.le_mul_of_pos_left (ts.map fun t => (elemVals R t).length).sum hκ
  have hL : ts.length ≤ (1 + Room.κ P) * Room.len o.al :=
    le_trans hlen (Nat.le_mul_of_pos_left _ (by omega))
  have hEK : Room.κ P * (o.kidW P A N 0).ei = (o.kidW P A N 0).ei * Room.κ P := Nat.mul_comm _ _
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **The pool of `keyed`** (RI-c): at a place of a `unique`/`index` occurrence `o` with a frame
at least, the pool has at most `(o.kidW 0).ei` entries; their bytes (40 an entry) are within
`roomCap` for an accepted plan, by the cells of the key frames (`Occ.keyFrames`, in `Room.Hq0`). -/
theorem keyed_pool_bytes {P : Program} {A : Annotations} {N : Nat}
    (hroom : P.queryRoom A N ≤ Room.roomCap) {o : Room.Occ} (ho : o ∈ Room.occs P A N) {l : Expr}
    (he : o.e = .unique l ∨ o.e = .index l) (hF : 1 ≤ o.F) (hk : 1 ≤ Room.κ P) :
    40 * (o.kidW P A N 0).ei ≤ 2 ^ 61 := by
  have hc := room_cells hroom
  have hkf : o.keyFrames P A N = o.F * ((o.kidW P A N 0).ei * Room.κ P) := by
    unfold Room.Occ.keyFrames; rcases he with h | h <;> rw [h]
  have h1 : o.keyFrames P A N ≤ o.cells P A N false := by
    unfold Room.Occ.cells; omega
  have h2r : o.cells P A N false ≤ o.runs P A N * o.cells P A N false :=
    Nat.le_mul_of_pos_left _ (by unfold Room.Occ.runs; omega)
  have h2 : o.runs P A N * o.cells P A N false ≤
      ((Room.occs P A N).map fun o => o.runs P A N * o.cells P A N false).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨o, ho, rfl⟩)
  have h3 : 3 * ((Room.occs P A N).map fun o => o.runs P A N * o.cells P A N false).sum ≤
      Room.Hq P A N := by
    unfold Room.Hq Room.Hq0 Room.Cm; rw [Nat.mul_add]; omega
  have h4 : (o.kidW P A N 0).ei ≤ o.F * ((o.kidW P A N 0).ei * Room.κ P) :=
    le_trans (Nat.le_mul_of_pos_right _ hk) (Nat.le_mul_of_pos_left _ hF)
  omega

/-- **The pool and the reads of `keyed` from the count at the place**: the pool (40 bytes an entry,
at most the instance values of the elements) within `2 ^ 61` bytes, the reads (at most `rrOne`)
within `2 ^ 56`. -/
theorem keyed_pool_reads {P : Program} {A : Annotations} {N : Nat} {l : Expr} {ts : List Thunk}
    {R : Place → ARep} (hroom : P.queryRoom A N ≤ Room.roomCap) (hcount : KeyedCount P A N l ts R)
    (hκ : 1 ≤ Room.κ P) :
    40 * (ts.map fun t => (elemVals R t).length).sum ≤ 2 ^ 61 ∧
      (ts.map (elemReads P R)).sum ≤ 2 ^ 56 := by
  obtain ⟨o, ho, hoe, hF, hlen, hei⟩ := hcount
  have hp := keyed_pool_bytes hroom ho hoe hF hκ
  have hr := rrOne_le_room hroom ho
  have hk := rrOne_keyed P A N hoe
  have hkeys := keys_sum_le P R ts
  rw [elemReads_sum]
  have hVE := Nat.mul_le_mul_left (Room.κ P) hei
  have hL : ts.length ≤ (1 + Room.κ P) * Room.len o.al :=
    le_trans hlen (Nat.le_mul_of_pos_left _ (by omega))
  have hEK : Room.κ P * (o.kidW P A N 0).ei = (o.kidW P A N 0).ei * Room.κ P := Nat.mul_comm _ _
  refine ⟨by omega, by omega⟩

/-- The machine word: with room for `2 ^ 45` cells it has 64 bits. -/
theorem usize_max_eq (h : 2 ^ 45 ≤ Usize.max) : Usize.max = 2 ^ 64 - 1 := by
  have h64 := Lemma.Link.Lists.usize_numBits_64 h
  simp [Usize.max, Usize.numBits, h64]

/-- **The rooms of the loop of `keys_of_list`** in the form `elems_loop_spec` takes them. -/
theorem keyed_rooms_usize {P : Program} {A : Annotations} {N : Nat} {l : Expr} {ts : List Thunk}
    {R : Place → ARep} {cells : Nat} (hbig : 2 ^ 45 ≤ Usize.max)
    (hroom : P.queryRoom A N ≤ Room.roomCap) (hcount : KeyedCount P A N l ts R)
    (hκ : 1 ≤ Room.κ P) (hcells : cells ≤ Room.H0 P A N + Room.Hq P A N) :
    cells + (ts.map (elemGrow P R)).sum + 2 ^ 45 + 1 ≤ Usize.max ∧
      (ts.map (elemReads P R)).sum ≤ Usize.max ∧
      (ts.map fun t => (elemVals R t).length).sum < Usize.max ∧
      ts.length + 1 < Usize.max := by
  rw [usize_max_eq hbig]
  exact keyed_rooms hroom hcount hκ hcells

/-- The longest list of an occurrence is charged by the keyed values (`Lmax * (1 + κ)`). -/
theorem Lmax_le_room {P : Program} {A : Annotations} {N : Nat}
    (hroom : P.queryRoom A N ≤ Room.roomCap) : Room.Lmax P A N ≤ 2 ^ 57 := by
  have h : Room.Lmax P A N * (1 + Room.κ P) * Room.bOutcome ≤ P.queryRoom A N := by
    unfold Program.queryRoom
    exact Lemma.Bytes.le_foldr_max_of_mem (by simp)
  have h2 := le_trans h hroom
  unfold Room.bOutcome Room.roomCap at h2
  have : Room.Lmax P A N ≤ Room.Lmax P A N * (1 + Room.κ P) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- The reads of one run of `lookup t ks`: the table and the keys. -/
theorem rdW_lookup (P : Program) (A : Annotations) (N : Nat) {o : Room.Occ} {t : Expr}
    {ks : List Expr} (hoe : o.e = .lookup t ks) : 1 + ks.length ≤ o.rdW P A N := by
  unfold Room.Occ.rdW
  simp only [hoe, Room.rd0, Room.rd, Room.rd1]
  omega

/-- **Premise (the count of the room at a `lookup` place; obligations O3 of the room, from the
`QueryRun`)**: some occurrence of the planner's count covers the place of `lookup t ks`,
and a table the place of `t` may have holds at most the longest list of the count. -/
def LookupCount (P : Program) (A : Annotations) (N : Nat) (w : World) (Φ : Frame) (t : Expr)
    (ks : List Expr) : Prop :=
  (∃ o ∈ Room.occs P A N, o.e = .lookup t ks) ∧
    ∀ rows, MayOut w ⟨Φ, t⟩ (.val (.keyed rows)) → rows.length ≤ Room.Lmax P A N

/-- **The rooms of `lookup`** (`hroomR`, `hroomH`, `hks` of `lookup_read_spec`) from the room of
the query, the count at the place and the heap within the query's cells. -/
theorem lookup_rooms {P : Program} {A : Annotations} {N : Nat} {w : World} {Φ : Frame} {t : Expr}
    {ks : List Expr} {cells base cost : Nat}
    (hroom : P.queryRoom A N cost base ≤ Usize.max) (hcount : LookupCount P A N w Φ t ks)
    (hcells : cells ≤ base + Room.Hq P A N cost) :
    (∀ rows, MayOut w ⟨Φ, t⟩ (.val (.keyed rows)) → cells + rows.length + 8 ≤ Usize.max) ∧
      cells + 8 ≤ Usize.max ∧ ks.length + 4 ≤ Usize.max := by
  obtain ⟨⟨o, ho, hoe⟩, hrows⟩ := hcount
  have hc : (base + Room.Hq P A N cost) * Room.bCell ≤ Usize.max := by
    apply Nat.le_trans _ hroom
    unfold Program.queryRoom
    exact Lemma.Bytes.le_foldr_max_of_mem (by simp)
  have hL : Room.Lmax P A N * (1 + Room.κ P) * Room.bOutcome ≤ Usize.max := by
    apply Nat.le_trans _ hroom
    unfold Program.queryRoom
    exact Lemma.Bytes.le_foldr_max_of_mem (by simp)
  have rowsBound : Room.Lmax P A N ≤ Room.Lmax P A N * (1 + Room.κ P) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have word : 4294967295 ≤ Usize.max := by scalar_tac
  have hrd : o.rdW P A N ≤ Room.rdmax P A N := Room.rdW_le_rdmax ho
  have hrm : (Room.rdmax P A N + 1) * Room.bEntry ≤ Usize.max := by
    apply Nat.le_trans _ hroom
    unfold Program.queryRoom
    exact Lemma.Bytes.le_foldr_max_of_mem (by simp)
  unfold Room.bCell at hc
  unfold Room.bOutcome at hL
  unfold Room.bEntry at hrm
  have hk := rdW_lookup P A N hoe
  refine ⟨fun rows h => ?_, by omega, by omega⟩
  have := hrows rows h
  omega

end Lemma.Link.QueryLists
