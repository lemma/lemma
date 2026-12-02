module
public import Proofs.Encode.Numbers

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

/-- A segment whose number names something. -/
def SegNamed : Segment → Prop
  | .label l => l < nameLimit
  | .application n => n < nameLimit
  | .position j => j < nameLimit

theorem key_named_iff {k : Key} : k.Named ↔ ∀ s ∈ k, SegNamed s := by
  unfold Key.Named
  constructor <;> intro h s hs <;> have := h s hs <;> cases s <;> simpa [SegNamed] using this

noncomputable def segOf : Segment → eval.heap.Seg
  | .label l => .Label (usz l)
  | .application n => .Application (usz n)
  | .position j => .Position (usz j)

theorem segRep_segOf {g : Segment} (h : SegNamed g) : SegRep (segOf g) g := by
  cases g <;> exact natRep_usz h

theorem segOf_inj {g t : Segment} (hg : SegNamed g) (ht : SegNamed t) (h : SegRep (segOf t) g) :
    g = t := by
  cases t <;> cases g <;> simp only [segOf, SegRep] at h
  all_goals
    have h1 := h.1
    simp only [SegNamed] at ht
    rw [usz_val (name_le_max ht)] at h1
    subst h1
    rfl

/-! ## The list of keys -/

/-- The list of keys is good: no key twice, the empty key, each key Named with its parent before it,
and few enough to be the ids of a `Vec`. -/
structure GoodPaths (T : List Key) : Prop where
  nodup : T.Nodup
  nil_mem : [] ∈ T
  named : ∀ k ∈ T, k.Named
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

theorem pathRep_of_mem {T : List Key} (hg : GoodPaths T) {k : Key} (hk : k ∈ T) :
    PathRep (pathCells T) (posOf T k) k := by
  induction k using List.reverseRecOn with
  | nil =>
    refine .nil ?_
    rw [pathCells_getElem?, posOf_spec hk]
    rfl
  | append_singleton k' s ih =>
    have hne : k' ++ [s] ≠ [] := by simp
    have hp : k' ∈ T := by simpa using hg.parent _ hk hne
    have hn : SegNamed s := key_named_iff.mp (hg.named _ hk) s (by simp)
    have hlt : posOf T k' < T.length := posOf_lt hp
    refine .push (p := usz (posOf T k')) (s := segOf s) ?_ ?_ (segRep_segOf hn)
    · rw [pathCells_getElem?, posOf_spec hk, Option.map_some, cellOf_concat]
    · rw [usz_val (by have := hg.small; omega)]
      exact ih hp

theorem mem_of_pathRep {T : List Key} (hg : GoodPaths T) {i : Nat} {k : Key}
    (h : PathRep (pathCells T) i k) : T[i]? = some k := by
  induction h with
  | nil h0 =>
    rw [pathCells_getElem?] at h0
    obtain ⟨kk, hkk, hc⟩ := Option.map_eq_some_iff.mp h0
    rcases List.eq_nil_or_concat' kk with rfl | ⟨kk', t, rfl⟩
    · exact hkk
    · rw [cellOf_concat] at hc
      exact absurd hc (by simp)
  | push h0 hp hs ih =>
    rename_i i p s k' g
    rw [pathCells_getElem?] at h0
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
      have ht : SegNamed t := key_named_iff.mp (hg.named _ hkm) t (by simp)
      have hgn : SegNamed g := by
        cases s <;> cases g <;> simp only [SegRep, SegNamed] at hs ⊢ <;> exact hs.2
      have hs' : SegRep (segOf t) g := by rw [hc2]; exact hs
      have h3 : g = t := segOf_inj hgn ht hs'
      rw [← h2, h3]
      exact hkk

theorem pathRep_iff {T : List Key} (hg : GoodPaths T) {i : Nat} {k : Key} :
    PathRep (pathCells T) i k ↔ T[i]? = some k := by
  constructor
  · exact mem_of_pathRep hg
  · intro h
    have hm : k ∈ T := List.mem_iff_getElem?.mpr ⟨i, h⟩
    have := pathRep_of_mem hg hm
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

/-- A set of keys that is closed under taking the parent, has the empty key and is made of named
keys, and that a list of at most `Usize.max` keys has, is a good list of keys. -/
theorem exists_good_paths (S : Set Key) (h0 : [] ∈ S) (hnamed : ∀ k ∈ S, k.Named)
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

/-! ## The heap of the paths -/

theorem pathCells_isPath {T : List Key} {i : Nat} {c : eval.heap.Cell}
    (h : (pathCells T)[i]? = some c) : c = .PathEnd ∨ ∃ p s, c = .PathPush p s := by
  rw [pathCells_getElem?] at h
  obtain ⟨k, _, hk⟩ := Option.map_eq_some_iff.mp h
  subst hk
  unfold cellOf
  cases k.getLast? with
  | none => exact Or.inl rfl
  | some s => exact Or.inr ⟨_, _, rfl⟩

theorem wfHeap_pathCells {T : List Key} (hg : GoodPaths T) (nodes : List ir.program.Node) :
    WfHeap nodes (pathCells T) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pathCells_getElem?, hg.zero]; rfl
  · intro i c h j hj
    rw [pathCells_getElem?] at h
    obtain ⟨k, hk, hc⟩ := Option.map_eq_some_iff.mp h
    subst hc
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
    have := (pathRep_iff hg).mp hi
    have h2 := (pathRep_iff hg).mp hj
    exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp this).1 hg.nodup).mp
      (this.trans h2.symm)
  · intro i j v hi
    exfalso
    cases hi <;> (have := pathCells_isPath ‹(pathCells T)[_]? = some _›; simp at this)
  · intro i j t hi
    exfalso
    cases hi <;> (have := pathCells_isPath ‹(pathCells T)[_]? = some _›; simp at this)
  · intro i j I hi
    exfalso
    cases hi
    have := pathCells_isPath ‹(pathCells T)[_]? = some _›
    simp at this
  · intro i j Φ hi
    exfalso
    cases hi
    have := pathCells_isPath ‹(pathCells T)[_]? = some _›
    simp at this
  · intro i j s hi
    exfalso
    cases hi
    have := pathCells_isPath ‹(pathCells T)[_]? = some _›
    simp at this
  · intro i j s hi
    exfalso
    cases hi
    have := pathCells_isPath ‹(pathCells T)[_]? = some _›
    simp at this
  · intro i c h
    rcases pathCells_isPath h with rfl | ⟨p, s, rfl⟩ <;> trivial
  · intro i c h
    rcases pathCells_isPath h with rfl | ⟨p, s, rfl⟩ <;> trivial

end Lemma.Link.Encode
