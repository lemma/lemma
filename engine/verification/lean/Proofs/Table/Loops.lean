module
public import Proofs.Table.Insert

/-! The loops that make the tables of a context (`eval/context.rs`): a loop over the items of a
`Vec` that inserts a key of each with its position (`ins_loop_spec`), and a loop over the items of a
`Vec` that runs a step on each (`outer_loop_spec`). A table that holds the positions of the first
items of each key of a list holds `idxIn` (`insert_idx`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.TableSpec

open Lemma.Link Lemma.Link.HeapSpec

/-! ## The positions of the first items of each key -/

/-- The position of the first of the first `n` items of a list whose key is `(a, b, c)`. -/
def idxIn {α : Type} (l : List α) (κ : α → Option (Nat × Nat × Nat)) (n : Nat) (a b c : Nat) :
    Option Nat :=
  (l.take n).findIdx? fun x => κ x == some (a, b, c)

/-- The key of a triple of `usize`s. -/
def keyVal (k : Usize × Usize × Usize) : Nat × Nat × Nat := (k.1.val, k.2.1.val, k.2.2.val)

theorem idxIn_zero {α : Type} (l : List α) (κ : α → Option (Nat × Nat × Nat)) (a b c : Nat) :
    idxIn l κ 0 a b c = none := by
  simp [idxIn]

/-- One more item: its position, when it has the key and no earlier item has. -/
theorem idxIn_succ {α : Type} {l : List α} {κ : α → Option (Nat × Nat × Nat)} {i : Nat} {x : α}
    (hx : l[i]? = some x) (a b c : Nat) :
    idxIn l κ (i + 1) a b c =
      (idxIn l κ i a b c).or (if κ x = some (a, b, c) then some i else none) := by
  have hi := (List.getElem?_eq_some_iff.mp hx).1
  unfold idxIn
  rw [List.take_add_one, hx, Option.toList_some, List.findIdx?_append]
  congr 1
  rw [List.length_take_of_le (by omega)]
  by_cases h : κ x = some (a, b, c)
  · simp [h]
  · simp [h]

/-- All the items. -/
theorem idxIn_length {α : Type} (l : List α) (κ : α → Option (Nat × Nat × Nat)) (a b c : Nat) :
    idxIn l κ l.length a b c = l.findIdx? fun x => κ x == some (a, b, c) := by
  simp [idxIn]

/-- Inserting the key of the item `i` with its position into a table that holds the positions of the
first `i` items, after a function `base`, gives one that holds those of the first `i + 1`. -/
theorem insert_idx {α : Type} {l : List α} {κ : α → Usize × Usize × Usize}
    {base : Nat → Nat → Nat → Option Nat} {t : eval.table.KeyTable} {i : Nat} {x : α}
    {iu : Usize} (hiu : iu.val = i) (hx : l[i]? = some x)
    (ht : KeyTableRep t fun a b c => (base a b c).or (idxIn l (fun y => some (keyVal (κ y))) i a b c))
    (hroom : (∀ e ∈ t.entries.val, e.key ≠ κ x) → t.entries.val.length + 2 ≤ Usize.max) :
    eval.table.KeyTable.insert t (κ x) iu ⦃ p =>
      KeyTableRep p.2 (fun a b c =>
        (base a b c).or (idxIn l (fun y => some (keyVal (κ y))) (i + 1) a b c)) ∧
      p.2.entries.val.length ≤ t.entries.val.length + 1 ⦄ := by
  refine spec_mono (insert_spec t (κ x) iu ht.1 hroom) ?_
  rintro ⟨added, t'⟩ ⟨hins, hw⟩
  refine ⟨⟨hw, fun a b c => ?_⟩, ?_⟩
  · rw [keyGet_inserted hins, ht.2]
    dsimp only
    rw [idxIn_succ hx, Option.or_assoc]
    congr 2
    obtain ⟨k1, k2, k3⟩ := κ x
    simp only [keyVal, Option.some.injEq, Prod.mk.injEq, hiu]
  · rcases hins with ⟨-, -, he⟩ | ⟨-, -, he⟩
    · show t'.entries.val.length ≤ _
      rw [he]; simp
    · show t'.entries.val.length ≤ _
      rw [he]; omega

/-! ## A loop that inserts a key of each item -/

/-- The body of a loop over the items of `l` that inserts the key `κ x` of each item `x` with its
position. -/
def insBody {α : Type} (l : alloc.vec.Vec α) (κ : α → Usize × Usize × Usize)
    (table : eval.table.KeyTable) (i : Usize) :
    Result (ControlFlow (eval.table.KeyTable × Usize) eval.table.KeyTable) := do
  let i1 := alloc.vec.Vec.len l
  if i < i1
  then
    let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) l i
    let (_, table1) ← eval.table.KeyTable.insert table (κ x) i
    let i2 ← i + 1#usize
    ok (cont (table1, i2))
  else ok (done table)

/-- The loop of `insBody` gives a table that holds the positions of the first items of each key,
after a function `base` that the table held. -/
theorem ins_loop_spec {α : Type} (l : alloc.vec.Vec α) (κ : α → Usize × Usize × Usize)
    (base : Nat → Nat → Nat → Option Nat) (e0 : Nat) (t : eval.table.KeyTable) (i : Usize)
    (hi : i.val ≤ l.val.length)
    (ht : KeyTableRep t fun a b c =>
      (base a b c).or (idxIn l.val (fun y => some (keyVal (κ y))) i.val a b c))
    (he : t.entries.val.length ≤ e0 + i.val) (hroom : e0 + l.val.length + 1 ≤ Usize.max) :
    loop (fun (q : eval.table.KeyTable × Usize) => insBody l κ q.1 q.2) (t, i) ⦃ t' =>
      KeyTableRep t' (fun a b c =>
        (base a b c).or (idxIn l.val (fun y => some (keyVal (κ y))) l.val.length a b c)) ∧
      t'.entries.val.length ≤ e0 + l.val.length ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun q : eval.table.KeyTable × Usize => l.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ l.val.length ∧
      KeyTableRep q.1 (fun a b c =>
        (base a b c).or (idxIn l.val (fun y => some (keyVal (κ y))) q.2.val a b c)) ∧
      q.1.entries.val.length ≤ e0 + q.2.val)
  · rintro ⟨t, i⟩ ⟨hi, ht, he⟩
    dsimp only at hi ht he ⊢
    unfold insBody
    by_cases hlt : i < alloc.vec.Vec.len l
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < l.val.length := by scalar_tac
      obtain ⟨x, hx⟩ : ∃ x, l.val[i.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hx, bind_ok]
      obtain ⟨⟨added, t1⟩, hp, hpr, hpe⟩ := spec_imp_exists
        (insert_idx (base := base) rfl hx ht (fun _ => by omega))
      rw [hp, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
      have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
      simp only [hi2, bind_ok]
      show (ok (cont (t1, i2)) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      dsimp only at hpe hpr ⊢
      refine ⟨⟨by omega, by rw [hi2v']; exact hpr, by omega⟩, by omega⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = l.val.length := by scalar_tac
      rw [this] at ht he
      exact ⟨ht, he⟩
  · exact ⟨hi, ht, he⟩

/-! ## A loop that inserts keys of a set -/

/-- A key that the first items give is the key of an item. -/
theorem idxIn_mem {α : Type} {l : List α} {κ : α → Option (Nat × Nat × Nat)} {n a b c : Nat}
    (h : idxIn l κ n a b c ≠ none) : ∃ y ∈ l, κ y = some (a, b, c) := by
  unfold idxIn at h
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
  refine ⟨(l.take n)[i], List.mem_of_mem_take (List.getElem_mem hlt), ?_⟩
  simpa using hp

/-- An entry of the key makes `keyGet` give a value. -/
theorem keyGet_some_of_entry {t : eval.table.KeyTable} {key : Usize × Usize × Usize}
    (h : ∃ e ∈ t.entries.val, e.key = key) :
    keyGet t key.1.val key.2.1.val key.2.2.val ≠ none := by
  obtain ⟨e, he, hk⟩ := h
  rw [keyGet_eq]
  intro hn
  rw [Option.map_eq_none_iff, List.find?_eq_none] at hn
  exact hn e he ((keyIs_iff key e).mpr hk)

/-- A table whose keys are in the list of distinct keys `S`, without an entry of the key `k` of
`S`, has fewer entries than `S`. -/
theorem entries_lt_of_keys {t : eval.table.KeyTable} {F : Nat → Nat → Nat → Option Nat}
    (ht : KeyTableRep t F) {S : List (Nat × Nat × Nat)}
    (hS : ∀ a b c, F a b c ≠ none → (a, b, c) ∈ S) {k : Usize × Usize × Usize}
    (hk : keyVal k ∈ S) (hnew : ∀ e ∈ t.entries.val, e.key ≠ k) :
    t.entries.val.length + 1 ≤ S.length := by
  have hsub : keysOf t.entries.val ⊆ S.erase (keyVal k) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have hne : keyGet t e.key.1.val e.key.2.1.val e.key.2.2.val ≠ none :=
      keyGet_some_of_entry ⟨e, he, rfl⟩
    rw [ht.2] at hne
    have hin := hS _ _ _ hne
    refine (List.mem_erase_of_ne ?_).mpr hin
    intro heq
    apply hnew e he
    obtain ⟨k1, k2, k3⟩ := k
    obtain ⟨⟨e1, e2, e3⟩, ev⟩ := e
    simp only [keyVal, Prod.mk.injEq] at heq
    simp only [Prod.mk.injEq]
    exact ⟨usize_ext heq.1, usize_ext heq.2.1, usize_ext heq.2.2⟩
  have hnd : (keysOf t.entries.val).Nodup := ((wfKeyTable_iff t).mp ht.1).1
  have hle := (hnd.subperm hsub).length_le
  rw [List.length_erase_of_mem hk] at hle
  have hpos : 0 < S.length := List.length_pos_of_mem hk
  simp only [keysOf, List.length_map] at hle
  omega

/-- The loop of `insBody` over items whose keys are in a list of distinct keys `S`, after a
function `base` whose keys are in `S`, when `S` is shorter than the largest `usize`. -/
theorem ins_loop_set_spec {α : Type} (l : alloc.vec.Vec α) (κ : α → Usize × Usize × Usize)
    (base : Nat → Nat → Nat → Option Nat) (S : List (Nat × Nat × Nat))
    (hin : ∀ x ∈ l.val, keyVal (κ x) ∈ S) (hbase : ∀ a b c, base a b c ≠ none → (a, b, c) ∈ S)
    (hroom : S.length + 1 ≤ Usize.max) (t : eval.table.KeyTable) (i : Usize)
    (hi : i.val ≤ l.val.length)
    (ht : KeyTableRep t fun a b c =>
      (base a b c).or (idxIn l.val (fun y => some (keyVal (κ y))) i.val a b c)) :
    loop (fun (q : eval.table.KeyTable × Usize) => insBody l κ q.1 q.2) (t, i) ⦃ t' =>
      KeyTableRep t' (fun a b c =>
        (base a b c).or (idxIn l.val (fun y => some (keyVal (κ y))) l.val.length a b c)) ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun q : eval.table.KeyTable × Usize => l.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ l.val.length ∧
      KeyTableRep q.1 (fun a b c =>
        (base a b c).or (idxIn l.val (fun y => some (keyVal (κ y))) q.2.val a b c)))
  · rintro ⟨t, i⟩ ⟨hi, ht⟩
    dsimp only at hi ht ⊢
    unfold insBody
    by_cases hlt : i < alloc.vec.Vec.len l
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < l.val.length := by scalar_tac
      obtain ⟨x, hx⟩ : ∃ x, l.val[i.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hx, bind_ok]
      have hS : ∀ a b c, ((base a b c).or
          (idxIn l.val (fun y => some (keyVal (κ y))) i.val a b c)) ≠ none → (a, b, c) ∈ S := by
        intro a b c h
        cases hb : base a b c with
        | some v => exact hbase a b c (by simp [hb])
        | none =>
          rw [hb, Option.none_or] at h
          obtain ⟨y, hy, hky⟩ := idxIn_mem h
          have := hin y hy
          simp only [Option.some.injEq] at hky
          rwa [hky] at this
      obtain ⟨⟨added, t1⟩, hp, hpr, -⟩ := spec_imp_exists
        (insert_idx (base := base) rfl hx ht (fun hnew => by
          have := entries_lt_of_keys ht hS (hin x (List.mem_of_getElem? hx)) hnew
          omega))
      rw [hp, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
      have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
      simp only [hi2, bind_ok]
      show (ok (cont (t1, i2)) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      dsimp only at hpr ⊢
      refine ⟨⟨by omega, by rw [hi2v']; exact hpr⟩, by omega⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = l.val.length := by scalar_tac
      rw [this] at ht
      exact ht
  · exact ⟨hi, ht⟩

/-! ## A loop that runs a step on each item -/

/-- The body of a loop over the items of `l` that runs `step` on the table, the position and each
item. -/
def outerBody {α : Type} (l : alloc.vec.Vec α)
    (step : eval.table.KeyTable → Usize → α → Result eval.table.KeyTable)
    (table : eval.table.KeyTable) (d : Usize) :
    Result (ControlFlow (eval.table.KeyTable × Usize) eval.table.KeyTable) := do
  let i := alloc.vec.Vec.len l
  if d < i
  then
    let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) l d
    let table1 ← step table d x
    let d2 ← d + 1#usize
    ok (cont (table1, d2))
  else ok (done table)

/-- The loop of `outerBody` keeps an invariant that each step moves to the next position. -/
theorem outer_loop_spec {α : Type} (l : alloc.vec.Vec α)
    (step : eval.table.KeyTable → Usize → α → Result eval.table.KeyTable)
    (P : Nat → eval.table.KeyTable → Prop) (t : eval.table.KeyTable) (d : Usize)
    (hd : d.val ≤ l.val.length) (hP : P d.val t)
    (hstep : ∀ (i : Nat) (x : α) (t : eval.table.KeyTable) (iu : Usize), iu.val = i →
      l.val[i]? = some x → P i t → step t iu x ⦃ t' => P (i + 1) t' ⦄) :
    loop (fun (q : eval.table.KeyTable × Usize) => outerBody l step q.1 q.2) (t, d) ⦃ t' =>
      P l.val.length t' ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun q : eval.table.KeyTable × Usize => l.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ l.val.length ∧ P q.2.val q.1)
  · rintro ⟨t, d⟩ ⟨hd, hP⟩
    dsimp only at hd hP ⊢
    unfold outerBody
    by_cases hlt : d < alloc.vec.Vec.len l
    · simp only [hlt, ↓reduceIte]
      have hlt' : d.val < l.val.length := by scalar_tac
      obtain ⟨x, hx⟩ : ∃ x, l.val[d.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hx, bind_ok]
      obtain ⟨t1, ht1, hP1⟩ := spec_imp_exists (hstep d.val x t d rfl hx hP)
      rw [ht1, bind_ok]
      obtain ⟨d2, hd2, hd2v⟩ := usize_add_ok (x := d) (y := 1#usize) (by simp; scalar_tac)
      have hd2v' : d2.val = d.val + 1 := by simpa using hd2v
      simp only [hd2, bind_ok, spec_ok]
      refine ⟨⟨by omega, by rw [hd2v']; exact hP1⟩, by omega⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : d.val = l.val.length := by scalar_tac
      rw [← this]
      exact hP
  · exact ⟨hd, hP⟩

/-! ## Counts -/

/-- The sum of a function over the first `d + 1` items: that over the first `d`, and the item `d`. -/
theorem sum_take_succ {α : Type} (l : List α) (f : α → Nat) {d : Nat} {x : α}
    (hx : l[d]? = some x) :
    ((l.take (d + 1)).map f).sum = ((l.take d).map f).sum + f x := by
  rw [List.take_add_one, hx]
  simp

/-- The sum of a function over the first `d` items is at most that over all. -/
theorem sum_take_le {α : Type} (l : List α) (f : α → Nat) (d : Nat) :
    ((l.take d).map f).sum ≤ (l.map f).sum := by
  have h := List.take_append_drop d l
  calc ((l.take d).map f).sum ≤ ((l.take d).map f).sum + ((l.drop d).map f).sum :=
        Nat.le_add_right _ _
    _ = (l.map f).sum := by rw [← List.sum_append, ← List.map_append, h]

end Lemma.Link.TableSpec
