module
public import Proofs.Encode.Numbers
public import Proofs.Heap.Lookups

/-! The path cells of a heap that holds the keys of a request: a list `T` of keys, the empty key
first, every key after its parent (the key without its last segment), no key twice. The cell of
the key `T[i]` is `PathPush` of the position of its parent and the segment, and `PathRep` of the
cells is exactly `T[i]? = some k`. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-! ## Positions and numbers -/

/-- The position of an item of a list, when the list has it. -/
noncomputable def posOf {α : Type} (l : List α) (x : α) : Nat :=
  open Classical in if h : ∃ i, l[i]? = some x then h.choose else 0

theorem posOf_spec {α : Type} {l : List α} {x : α} (h : x ∈ l) : l[posOf l x]? = some x := by
  classical
  have h' : ∃ i, l[i]? = some x := List.mem_iff_getElem?.mp h
  unfold posOf
  rw [dite_eq_left h']
  exact h'.choose_spec

theorem posOf_eq {α : Type} {l : List α} (hn : l.Nodup) {x : α} {i : Nat} (h : l[i]? = some x) :
    posOf l x = i := by
  have hm : x ∈ l := List.mem_iff_getElem?.mpr ⟨i, h⟩
  have h2 := posOf_spec hm
  have hlt : posOf l x < l.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h2
    exact absurd h2 (by simp)
  have hlt2 : i < l.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    exact absurd h (by simp)
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at h2
  rw [List.getElem?_eq_getElem hlt2, Option.some.injEq] at h
  exact (List.Nodup.getElem_inj_iff hn).mp (h2.trans h.symm)

theorem posOf_lt {α : Type} {l : List α} {x : α} (h : x ∈ l) : posOf l x < l.length := by
  have h2 := posOf_spec h
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h2
  exact absurd h2 (by simp)

/-- A `usize` of a number. -/
noncomputable def usz (n : Nat) : Usize :=
  if h : n ≤ Usize.max then UScalar.ofNatCore n (by scalar_tac) else 0#usize

theorem usz_val {n : Nat} (h : n ≤ Usize.max) : (usz n).val = n := by
  unfold usz
  rw [dite_eq_left h]
  simp

theorem name_le_max {n : Nat} (h : n < nameLimit) : n ≤ Usize.max := by
  simp only [nameLimit] at h
  scalar_tac

theorem natRep_usz {n : Nat} (h : n < nameLimit) : NatRep (usz n) n :=
  ⟨usz_val (name_le_max h), h⟩

/-! ## Segments -/

/-- A segment that a `usize` holds: its number names something, or is a position that is an index. -/
def SegFits : Segment → Prop
  | .label l => l < nameLimit
  | .application n => n < nameLimit
  | .position j => j ≤ Usize.max

/-- A key whose segments a `usize` holds. -/
def KeyFits (k : Key) : Prop := ∀ s ∈ k, SegFits s

theorem keyFits_of {k : Key} (h : k.Named) (hp : ∀ j, Segment.position j ∈ k → j ≤ Usize.max) :
    KeyFits k := by
  intro s hs
  have := h s hs
  cases s with
  | position j => exact hp j hs
  | _ => exact this

noncomputable def segOf : Segment → eval.heap.Seg
  | .label l => .Label (usz l)
  | .application n => .Application (usz n)
  | .position j => .Position (usz j)

theorem segRep_segOf {g : Segment} (h : SegFits g) : SegRep (segOf g) g := by
  cases g
  · exact natRep_usz h
  · exact natRep_usz h
  · refine ⟨usz_val h, ?_⟩
    have h2 : 0 < wordLimit := Nat.two_pow_pos _
    have h3 := usize_max_word
    simp only [SegFits] at h
    omega

theorem segOf_inj {g t : Segment} (ht : SegFits t) (h : SegRep (segOf t) g) :
    g = t := by
  cases t <;> cases g <;> simp only [segOf, SegRep] at h
  all_goals
    have h1 := h.1
    simp only [SegFits] at ht
    rw [usz_val (by first | exact ht | exact name_le_max ht)] at h1
    subst h1
    rfl

/-! ## The list of keys -/

/-- The list of keys is good: no key twice, the empty key, each key held by `usize`s with its parent before it,
and few enough to be the ids of a `Vec`. -/
structure GoodPaths (T : List Key) : Prop where
  nodup : T.Nodup
  nil_mem : [] ∈ T
  named : ∀ k ∈ T, KeyFits k
  parent : ∀ k ∈ T, k ≠ [] → k.dropLast ∈ T
  order : ∀ k ∈ T, k ≠ [] → posOf T k.dropLast < posOf T k
  small : T.length ≤ Usize.max

theorem GoodPaths.zero {T : List Key} (h : GoodPaths T) : T[0]? = some [] := by
  have hne : T ≠ [] := List.ne_nil_of_mem h.nil_mem
  obtain ⟨k0, rest, hT⟩ : ∃ k0 rest, T = k0 :: rest := by
    cases T with
    | nil => exact absurd rfl hne
    | cons a b => exact ⟨a, b, rfl⟩
  by_cases hk : k0 = []
  · rw [hT, hk]; rfl
  · exfalso
    have hm : k0 ∈ T := by rw [hT]; exact List.mem_cons_self
    have hpos : posOf T k0 = 0 := posOf_eq h.nodup (by rw [hT]; rfl)
    have := h.order k0 hm hk
    omega

/-- The cell of a key. -/
noncomputable def cellOf (T : List Key) (k : Key) : eval.heap.Cell :=
  match k.getLast? with
  | none => .PathEnd
  | some s => .PathPush (usz (posOf T k.dropLast)) (segOf s)

/-- The cells of a good list of keys. -/
noncomputable def pathCells (T : List Key) : List eval.heap.Cell := T.map (cellOf T)

theorem pathCells_getElem? (T : List Key) (i : Nat) :
    (pathCells T)[i]? = (T[i]?).map (cellOf T) := by
  simp [pathCells, List.getElem?_map]

theorem cellOf_nil (T : List Key) : cellOf T [] = .PathEnd := rfl

theorem cellOf_concat (T : List Key) (k : Key) (s : Segment) :
    cellOf T (k ++ [s]) = .PathPush (usz (posOf T k)) (segOf s) := by
  simp [cellOf]

theorem pathRep_of_mem {T : List Key} (hg : GoodPaths T) {heap : eval.heap.Heap}
    (hc : heap.cells.val = pathCells T) {k : Key} (hk : k ∈ T) :
    PathRep heap (posOf T k) k := by
  induction k using List.reverseRecOn with
  | nil =>
    refine .nil ?_
    rw [hc, pathCells_getElem?, posOf_spec hk]
    rfl
  | append_singleton k' s ih =>
    have hne : k' ++ [s] ≠ [] := by simp
    have hp : k' ∈ T := by simpa using hg.parent _ hk hne
    have hn : SegFits s := hg.named _ hk s (by simp)
    have hlt : posOf T k' < T.length := posOf_lt hp
    refine .push (p := usz (posOf T k')) (s := segOf s) ?_ ?_ (segRep_segOf hn)
    · rw [hc, pathCells_getElem?, posOf_spec hk, Option.map_some, cellOf_concat]
    · rw [usz_val (by have := hg.small; omega)]
      exact ih hp

theorem mem_of_pathRep {T : List Key} (hg : GoodPaths T) {heap : eval.heap.Heap}
    (hc : heap.cells.val = pathCells T) {i : Nat} {k : Key}
    (h : PathRep heap i k) : T[i]? = some k := by
  induction h with
  | nil h0 =>
    rw [hc, pathCells_getElem?] at h0
    obtain ⟨kk, hkk, hc⟩ := Option.map_eq_some_iff.mp h0
    rcases List.eq_nil_or_concat' kk with rfl | ⟨kk', t, rfl⟩
    · exact hkk
    · rw [cellOf_concat] at hc
      exact absurd hc (by simp)
  | push h0 hp hs ih =>
    rename_i i p s k' g
    rw [hc, pathCells_getElem?] at h0
    obtain ⟨kk, hkk, hc⟩ := Option.map_eq_some_iff.mp h0
    rcases List.eq_nil_or_concat' kk with rfl | ⟨kk', t, rfl⟩
    · exact absurd hc (by simp [cellOf_nil])
    · rw [cellOf_concat] at hc
      injection hc with hc1 hc2
      have hkm : kk' ++ [t] ∈ T := List.mem_iff_getElem?.mpr ⟨i, hkk⟩
      have hne : kk' ++ [t] ≠ [] := by simp
      have hkm' : kk' ∈ T := by simpa using hg.parent _ hkm hne
      have hlt := posOf_lt hkm'
      have hpv : p.val = posOf T kk' := by
        rw [← hc1, usz_val (by have := hg.small; omega)]
      have h1 : T[posOf T kk']? = some kk' := posOf_spec hkm'
      rw [hpv] at ih
      have h2 : kk' = k' := by
        rw [h1] at ih
        exact Option.some.inj ih
      have ht : SegFits t := hg.named _ hkm t (by simp)
      have hs' : SegRep (segOf t) g := by rw [hc2]; exact hs
      have h3 : g = t := segOf_inj ht hs'
      rw [← h2, h3]
      exact hkk

theorem pathRep_iff {T : List Key} (hg : GoodPaths T) {heap : eval.heap.Heap}
    (hc : heap.cells.val = pathCells T) {i : Nat} {k : Key} :
    PathRep heap i k ↔ T[i]? = some k := by
  constructor
  · exact mem_of_pathRep hg hc
  · intro h
    have hm : k ∈ T := List.mem_iff_getElem?.mpr ⟨i, h⟩
    have := pathRep_of_mem hg hc hm
    rwa [posOf_eq hg.nodup h] at this


/-! ## A list of the items of a set, sorted by a number -/

/-- The list is sorted by a number: an item before another has at most its number. -/
def SortedBy {α : Type} (key : α → Nat) (T : List α) : Prop :=
  ∀ (i j : Nat) (a b : α), T[i]? = some a → T[j]? = some b → i < j → key a ≤ key b

/-- An item whose number is less than that of another comes before it. -/
theorem SortedBy.lt_of_key_lt {α : Type} {key : α → Nat} {T : List α} (h : SortedBy key T)
    {i j : Nat} {a b : α} (ha : T[i]? = some a) (hb : T[j]? = some b) (hk : key a < key b) :
    i < j := by
  by_contra hc
  rcases Nat.lt_or_ge j i with hji | hji
  · have := h j i b a hb ha hji
    omega
  · have : i = j := by omega
    subst this
    rw [ha] at hb
    have := Option.some.inj hb
    subst this
    omega

/-- The items of a set that a list has, once each and sorted by a number. -/
theorem exists_sorted {α : Type} (key : α → Nat) (S : Set α) (l : List α) (hl : ∀ x ∈ S, x ∈ l) :
    ∃ T : List α, T.Nodup ∧ (∀ x, x ∈ T ↔ x ∈ S) ∧ T.length ≤ l.length ∧ SortedBy key T := by
  classical
  let l1 : List α := (l.filter fun x => decide (x ∈ S)).dedup
  let T : List α := l1.mergeSort fun a b => decide (key a ≤ key b)
  have hperm : T.Perm l1 := List.mergeSort_perm _ _
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · exact hperm.nodup_iff.mpr (List.nodup_dedup _)
  · intro x
    rw [hperm.mem_iff]
    simp only [l1, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hl x h, h⟩⟩
  · rw [hperm.length_eq]
    exact (List.dedup_sublist _).length_le.trans (List.length_filter_le _ _)
  · show ∀ (i j : Nat) (a b : α), T[i]? = some a → T[j]? = some b → i < j → key a ≤ key b
    have hp := List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
      (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l1
    intro i j a b ha hb hij
    have hi : i < T.length := (List.getElem?_eq_some_iff.mp ha).1
    have hj : j < T.length := (List.getElem?_eq_some_iff.mp hb).1
    have := List.pairwise_iff_getElem.mp hp i j hi hj hij
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at ha
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hb
    subst ha hb
    simpa using this

/-- A set of keys that is closed under taking the parent, has the empty key and is made of keys
that `usize`s hold, and that a list of at most `Usize.max` keys has, is a good list of keys. -/
theorem exists_good_paths (S : Set Key) (h0 : [] ∈ S) (hnamed : ∀ k ∈ S, KeyFits k)
    (hpar : ∀ k ∈ S, k ≠ [] → k.dropLast ∈ S) (ps : List Key) (hps : ∀ k ∈ S, k ∈ ps)
    (hl : ps.length ≤ Usize.max) :
    ∃ T, GoodPaths T ∧ (∀ k, k ∈ T ↔ k ∈ S) ∧ T.length ≤ ps.length := by
  obtain ⟨T, hnd, hmem, hlen, hsort⟩ := exists_sorted List.length S ps hps
  refine ⟨T, ⟨hnd, (hmem _).mpr h0, fun k hk => hnamed k ((hmem k).mp hk), ?_, ?_, by omega⟩, hmem, hlen⟩
  · intro k hk hne
    exact (hmem _).mpr (hpar k ((hmem k).mp hk) hne)
  · intro k hk hne
    have hpm : k.dropLast ∈ T := (hmem _).mpr (hpar k ((hmem k).mp hk) hne)
    have h1 := posOf_spec hk
    have h2 := posOf_spec hpm
    refine hsort.lt_of_key_lt h2 h1 ?_
    have : 0 < k.length := List.length_pos_iff.mpr hne
    rw [List.length_dropLast]
    omega

/-! ## Slots of an index for a list of hashes -/

/-- Slots of an open-addressing index agree with a list of hashes: a slot holds none (0) or an item
plus one, no more slots than items hold an item, no item is in two slots, and the item `i` is in the slot of its hash or in
a later one (cyclically), with no empty slot between. -/
def SlotsAgree (hs : List Nat) (slots : List Nat) : Prop :=
  (∀ x ∈ slots, x ≤ hs.length) ∧ slots.countP (· ≠ 0) ≤ hs.length ∧
  (∀ (k k' x : Nat), slots[k]? = some x → slots[k']? = some x → x ≠ 0 → k = k') ∧
  ∀ (i : Nat) (hi : i < hs.length), ∃ d < slots.length,
    slots[(hs[i] + d) % slots.length]? = some (i + 1) ∧
    ∀ d' < d, ∀ y, slots[(hs[i] + d') % slots.length]? = some y → y ≠ 0

/-- A position reached from a hash: `(h + d) % N` is `k` for `d = (k + N - h % N) % N`. -/
theorem mod_reach {h k N : Nat} (hk : k < N) : (h + (k + N - h % N) % N) % N = k := by
  have hr : h % N < N := Nat.mod_lt _ (by omega)
  rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod, show h % N + (k + N - h % N) = k + N by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hk]

/-- More slots than hashes: slots that agree with them exist, the items placed one by one at the
first empty slot from their hash. -/
theorem exists_slotsAgree (N : Nat) : ∀ (hs : List Nat), hs.length < N →
    ∃ slots, slots.length = N ∧ SlotsAgree hs slots := by
  intro hs
  induction hs using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨List.replicate N 0, by simp, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp [List.eq_of_mem_replicate hx]
    · simp
    · intro k k' x hk _ hx
      exact absurd (List.eq_of_mem_replicate (List.mem_of_getElem? hk)) hx
    · intro i hi; simp at hi
  | append_singleton hs h ih =>
    intro hN
    simp only [List.length_append, List.length_singleton] at hN
    obtain ⟨slots, hlen, hle, hcnt, huniq, hagree⟩ := ih (by omega)
    have hpos : 0 < slots.countP (fun a => decide (a = 0)) := by
      have h1 := List.length_eq_countP_add_countP (fun a : Nat => decide (a ≠ 0)) (l := slots)
      have h2 : slots.countP (fun a => ¬ (decide (a ≠ 0))) = slots.countP (fun a => decide (a = 0)) :=
        List.countP_congr (by intro x _; simp)
      rw [h2] at h1
      omega
    obtain ⟨a, ha, ha0⟩ := List.countP_pos_iff.mp hpos
    have ha0' : a = 0 := by simpa using ha0
    subst ha0'
    obtain ⟨k, hk, hk0⟩ := List.getElem_of_mem ha
    classical
    have hex : ∃ d, d < N ∧ slots[(h + d) % N]? = some 0 := by
      refine ⟨(k + N - h % N) % N, Nat.mod_lt _ (by omega), ?_⟩
      rw [mod_reach (by omega), List.getElem?_eq_getElem hk, hk0]
    let d0 := Nat.find hex
    have hd0 : d0 < N ∧ slots[(h + d0) % N]? = some 0 := Nat.find_spec hex
    have hmin : ∀ d' < d0, ¬ (d' < N ∧ slots[(h + d') % N]? = some 0) :=
      fun d' hd' => Nat.find_min hex hd'
    have hNpos : 0 < N := by omega
    let p := (h + d0) % N
    have hp : p < slots.length := by rw [hlen]; exact Nat.mod_lt _ hNpos
    have hsp : slots[p] = 0 := by
      have := hd0.2
      rw [List.getElem?_eq_getElem hp] at this
      exact Option.some.inj this
    have hget : ∀ q : Nat, (slots.set p (hs.length + 1))[q]? =
        if p = q then some (hs.length + 1) else slots[q]? := by
      intro q
      rw [List.getElem?_set]
      by_cases hq : p = q
      · subst hq; simp [hp]
      · simp [hq]
    have hnz : ∀ (q y : Nat), (slots.set p (hs.length + 1))[q]? = some y →
        slots[q]? ≠ some 0 → y ≠ 0 := by
      intro q y hy hq0
      rw [hget] at hy
      split at hy
      · injection hy with hy; omega
      · intro hy0; subst hy0; exact hq0 hy
    refine ⟨slots.set p (hs.length + 1), by simp [hlen], ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.length_append, List.length_singleton]
      rcases List.mem_or_eq_of_mem_set hx with hx | hx
      · have := hle x hx; omega
      · omega
    · rw [List.countP_set hp, hsp]
      have e1 : (if decide ((0:Nat) ≠ 0) = true then 1 else 0) = 0 := by simp
      have e2 : (if decide (hs.length + 1 ≠ 0) = true then 1 else 0) = 1 := by simp
      rw [e1, e2, List.length_append, List.length_singleton]
      omega
    · intro q q' x hq hq' hx
      have hold : ∀ r : Nat, slots[r]? = some (hs.length + 1) → False := by
        intro r hr
        have := hle _ (List.mem_of_getElem? hr)
        omega
      rw [hget] at hq hq'
      split at hq <;> split at hq'
      · rename_i h1 h2; rw [← h1, ← h2]
      · rename_i h1 h2; injection hq with hq; subst hq; exact absurd hq' (hold q')
      · rename_i h1 h2; injection hq' with hq'; subst hq'; exact absurd hq (hold q)
      · exact huniq q q' x hq hq' hx
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      rw [List.length_set, hlen]
      rcases Nat.lt_or_ge i hs.length with hil | hil
      · obtain ⟨d, hd, hslot, hbefore⟩ := hagree i hil
        rw [hlen] at hd hslot hbefore
        have hgi : (hs ++ [h])[i]'(by simp; omega) = hs[i] := List.getElem_append_left hil
        rw [hgi]
        refine ⟨d, hd, ?_, ?_⟩
        · rw [hget]
          split
          · rename_i hpq
            rw [← hpq, List.getElem?_eq_getElem hp, hsp] at hslot
            simp at hslot
          · exact hslot
        · intro d' hd' y hy
          exact hnz _ y hy (fun h0 => hbefore d' hd' 0 h0 rfl)
      · have hin : i = hs.length := by omega
        subst hin
        have hgi : (hs ++ [h])[hs.length]'(by simp) = h := by simp
        rw [hgi]
        refine ⟨d0, hd0.1, ?_, ?_⟩
        · rw [hget]; simp [p]
        · intro d' hd' y hy
          exact hnz _ y hy (fun h0 => hmin d' hd' ⟨by omega, h0⟩)

/-! ## The heap of the paths -/

/-- A path cell as a draft. -/
def pathDraft : eval.heap.Cell → eval.heap.Draft
  | .PathPush p s => .PathPush p s
  | _ => .PathEnd

theorem hash_draft_path_ok (d : eval.heap.Draft)
    (hd : d = .PathEnd ∨ ∃ p s, d = .PathPush p s) : ∃ h, eval.heap.hash_draft d = .ok h := by
  rcases hd with rfl | ⟨p, s, rfl⟩
  · simp [eval.heap.hash_draft, eval.heap.mix, lift]
  · cases s <;> simp [eval.heap.hash_draft, eval.heap.mix, eval.heap.mix_seg, lift]

/-- The hash of a path cell, as a number. -/
noncomputable def pathHash (c : eval.heap.Cell) : Nat :=
  open Classical in
  if h : ∃ x, eval.heap.hash_draft (pathDraft c) = .ok x then h.choose.val else 0

theorem hash_cell_path (heap : eval.heap.Heap) {c : eval.heap.Cell}
    (hc : c = .PathEnd ∨ ∃ p s, c = .PathPush p s) :
    ∃ h : Usize, eval.heap.hash_cell heap c = .ok h ∧ h.val = pathHash c := by
  have hd : pathDraft c = .PathEnd ∨ ∃ p s, pathDraft c = .PathPush p s := by
    rcases hc with rfl | ⟨p, s, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨p, s, rfl⟩
  obtain ⟨h, hh⟩ := hash_draft_path_ok _ hd
  have hv : eval.heap.view heap c = .ok (pathDraft c) := by
    rcases hc with rfl | ⟨p, s, rfl⟩ <;> rfl
  refine ⟨h, ?_, ?_⟩
  · simp [eval.heap.hash_cell, hv, hh]
  · unfold pathHash
    split
    · rename_i hx
      have hc' : Result.ok h = Result.ok hx.choose := hh.symm.trans hx.choose_spec
      rw [Result.ok_injective hc']
    · rename_i hx
      exact absurd ⟨h, hh⟩ hx

theorem pathCells_isPath {T : List Key} {i : Nat} {c : eval.heap.Cell}
    (h : (pathCells T)[i]? = some c) : c = .PathEnd ∨ ∃ p s, c = .PathPush p s := by
  rw [pathCells_getElem?] at h
  obtain ⟨k, _, hk⟩ := Option.map_eq_some_iff.mp h
  subst hk
  unfold cellOf
  cases k.getLast? with
  | none => exact Or.inl rfl
  | some s => exact Or.inr ⟨_, _, rfl⟩

/-- The slots of the index of the heap of the paths. -/
noncomputable def pathSlots (T : List Key) : List Nat :=
  open Classical in
  if h : ((pathCells T).map pathHash).length < T.length + 1 then
    (exists_slotsAgree (T.length + 1) _ h).choose
  else []

theorem pathSlots_spec (T : List Key) :
    (pathSlots T).length = T.length + 1 ∧ SlotsAgree ((pathCells T).map pathHash) (pathSlots T) := by
  have h : ((pathCells T).map pathHash).length < T.length + 1 := by simp [pathCells]
  unfold pathSlots
  split
  · rename_i hx
    exact (exists_slotsAgree (T.length + 1) _ hx).choose_spec
  · contradiction

/-- The heap of a good list of keys: its path cells, an index that agrees with them, and no ranges
and no types. -/
noncomputable def pathHeap (T : List Key) (hl : T.length < Usize.max) : eval.heap.Heap where
  cells := mkVec (pathCells T) (by simp [pathCells]; omega)
  ids := mkVec [] (by simp)
  words := mkVec [] (by simp)
  dims := mkVec [] (by simp)
  rows := mkVec [] (by simp)
  args := mkVec [] (by simp)
  enclosings := mkVec [] (by simp)
  types := mkVec [] (by simp)
  index := ⟨mkVec ((pathSlots T).map usz) (by simp [(pathSlots_spec T).1]; omega)⟩
  lookups := mkVec [] (by simp)
  lookup_of := TableSpec.emptyKeyTable

@[simp] theorem pathHeap_cells (T : List Key) (hl : T.length < Usize.max) :
    (pathHeap T hl).cells.val = pathCells T := by
  simp [pathHeap]

theorem pathHeap_slots (T : List Key) (hl : T.length < Usize.max) :
    (pathHeap T hl).index.slots.val = (pathSlots T).map usz := by
  simp [pathHeap]

theorem indexAgrees_pathHeap (T : List Key) (hl : T.length < Usize.max) :
    IndexAgrees (pathHeap T hl) := by
  obtain ⟨hlen, hle, -, huniq, hagree⟩ := pathSlots_spec T
  have hlc : (pathCells T).length = T.length := by simp [pathCells]
  have hsl : ((pathSlots T).map usz).length = T.length + 1 := by simp [hlen]
  have hval : ∀ (k : Nat) (x : Usize), ((pathSlots T).map usz)[k]? = some x →
      ∃ n, (pathSlots T)[k]? = some n ∧ x.val = n := by
    intro k x hx
    rw [List.getElem?_map] at hx
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hx
    refine ⟨n, hn, usz_val ?_⟩
    have := hle n (List.mem_of_getElem? hn)
    simp only [List.length_map, hlc] at this
    omega
  rw [IndexAgrees, pathHeap_cells, pathHeap_slots, hsl, hlc]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro k x hx
    obtain ⟨n, hn, hxn⟩ := hval k x hx
    have := hle n (List.mem_of_getElem? hn)
    simp only [List.length_map, hlc] at this
    omega
  · intro k k' x hk hk' hx
    obtain ⟨n, hn, hxn⟩ := hval k x hk
    obtain ⟨n', hn', hxn'⟩ := hval k' x hk'
    rw [← hxn'] at hn'
    rw [← hxn] at hn
    exact huniq k k' x.val hn hn' hx
  · intro i c hc
    have hi : i < (pathCells T).length := (List.getElem?_eq_some_iff.mp hc).1
    obtain ⟨h, hh, hhv⟩ := hash_cell_path (pathHeap T hl) (pathCells_isPath hc)
    refine ⟨h, hh, ?_⟩
    obtain ⟨d, hd, hslot, hbefore⟩ := hagree i (by simpa using hi)
    have hci : (pathCells T)[i] = c := (List.getElem?_eq_some_iff.mp hc).2
    have hhs : ((pathCells T).map pathHash)[i]'(by simpa using hi) = h.val := by
      simp [hci, hhv]
    rw [hhs, hlen] at hslot hbefore
    rw [hlen] at hd
    refine ⟨d, usz (i + 1), hd, ?_, usz_val (by omega), ?_⟩
    · rw [List.getElem?_map, hslot]; rfl
    · intro d' hd' y hy
      obtain ⟨n, hn, hyn⟩ := hval _ y hy
      rw [hyn]
      exact hbefore d' hd' n hn

theorem wfHeap_pathHeap {T : List Key} (hg : GoodPaths T) (hl : T.length < Usize.max)
    (nodes : List ir.program.Node) : WfHeap nodes (pathHeap T hl) := by
  have hc := pathHeap_cells T hl
  have hisPath : ∀ {i : Nat} {c : eval.heap.Cell}, (pathHeap T hl).cells.val[i]? = some c →
      c = .PathEnd ∨ ∃ p s, c = .PathPush p s := by
    intro i c h
    rw [hc] at h
    exact pathCells_isPath h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, indexAgrees_pathHeap T hl, ?_, ?_, ?_, ?_⟩
  · rw [hc, pathCells_getElem?, hg.zero]; rfl
  · intro i c h j hj
    rw [hc, pathCells_getElem?] at h
    obtain ⟨k, hk, hck⟩ := Option.map_eq_some_iff.mp h
    subst hck
    have hkm : k ∈ T := List.mem_iff_getElem?.mpr ⟨i, hk⟩
    rcases List.eq_nil_or_concat' k with rfl | ⟨k', t, rfl⟩
    · simp [cellOf_nil, cellParts] at hj
    · rw [cellOf_concat] at hj
      simp only [cellParts, List.mem_singleton] at hj
      have hne : k' ++ [t] ≠ [] := by simp
      have hlt := hg.order _ hkm hne
      rw [List.dropLast_concat, posOf_eq hg.nodup hk] at hlt
      have hk' : k' ∈ T := by simpa using hg.parent _ hkm hne
      rw [hj, usz_val (by have := posOf_lt hk'; have := hg.small; omega)]
      exact hlt
  · intro i j k hi hj
    have := (pathRep_iff hg hc).mp hi
    have h2 := (pathRep_iff hg hc).mp hj
    exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp this).1 hg.nodup).mp
      (this.trans h2.symm)
  · intro i j v hi
    exfalso
    cases hi <;> (have := hisPath ‹(pathHeap T hl).cells.val[_]? = some _›; simp at this)
  · intro i j t hi
    exfalso
    cases hi <;> (have := hisPath ‹(pathHeap T hl).cells.val[_]? = some _›; simp at this)
  · intro i j I hi
    exfalso
    cases hi
    have := hisPath ‹(pathHeap T hl).cells.val[_]? = some _›
    simp at this
  · intro i j Φ hi
    exfalso
    cases hi <;> (have := hisPath ‹(pathHeap T hl).cells.val[_]? = some _›; simp at this)
  · intro i j s hi
    exfalso
    cases hi
    have := hisPath ‹(pathHeap T hl).cells.val[_]? = some _›
    simp at this
  · intro i j s hi
    exfalso
    cases hi
    have := hisPath ‹(pathHeap T hl).cells.val[_]? = some _›
    simp at this
  · intro i j ss hi
    exfalso
    obtain ⟨s, h0, -⟩ := hi
    have := hisPath h0
    simp at this
  · intro i c h
    rcases hisPath h with rfl | ⟨p, s, rfl⟩ <;> trivial
  · intro i c h
    rcases hisPath h with rfl | ⟨p, s, rfl⟩ <;> trivial
  · simp [ChunksFew, pathHeap]
  · intro i j ci cj hi hj hv
    obtain ⟨k, hk⟩ : ∃ k, T[i]? = some k := by
      have hi' := hi
      rw [hc, pathCells_getElem?] at hi'
      obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.mp hi'
      exact ⟨k, hk⟩
    have hpi : PathRep (pathHeap T hl) i k := (pathRep_iff hg hc).mpr hk
    have hcc : ci = cj := by
      rcases hisPath hi with rfl | ⟨p, s, rfl⟩ <;> rcases hisPath hj with rfl | ⟨p', s', rfl⟩ <;>
        simp [eval.heap.view] at hv ⊢
      exact hv
    subst hcc
    have hpj : PathRep (pathHeap T hl) j k := by
      cases hpi with
      | nil h0 => exact .nil (hj.trans (hi.symm.trans h0))
      | push h0 hp hs => exact .push (hj.trans (hi.symm.trans h0)) hp hs
    have e1 := (pathRep_iff hg hc).mp hpj
    exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hk).1 hg.nodup).mp
      (hk.trans e1.symm)
  · refine HeapSpec.lookupsAgree_empty (by simp [pathHeap]) TableSpec.emptyKeyTable_entries
      TableSpec.wfKeyTable_empty fun i r v h => ?_
    rcases hisPath h with e | ⟨p, s, e⟩ <;> cases e
  · -- the slots are one more than the cells, the table with keys is empty, and there are no chunks
    have hsl : (pathHeap T hl).index.slots.val.length = (pathHeap T hl).cells.val.length + 1 := by
      rw [pathHeap_slots, hc]
      simp [(pathSlots_spec T).1, pathCells]
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [pathHeap, TableSpec.emptyKeyTable]
    all_goals (intro w hw; simp [pathHeap] at hw)

end Lemma.Link.Encode
