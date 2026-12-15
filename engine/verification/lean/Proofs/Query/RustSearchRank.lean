module

public import Proofs.Query.RustSearchChoices

/-! Part C7a of goal 5: the measure of the loop of `search` (`astep.rs`).

The frames of the choices are a path in the tree of the search: a frame is a node at its depth, and
its index the child taken. With at most `B` witnesses per frame and at most `h` frames (the places
of the frames are distinct places with a set given), `rankAux h fs` is the position of the node of
`fs` in the preorder of the full tree of branching `B` and height `h`, whose size is `treeSize B h`.

- `rankAux_lt`: the position is below the size of the tree.
- `rankAux_open`: opening a frame (`Choices::open`) moves to the next position.
- `rankAux_next`: the next branch (`nextF`, `Choices::advance`) is past every node below the
  current one (`rankAux_next_gt`), so the position grows.

So `treeSize B h - rankAux h fs` decreases at every round of the loop. -/

@[expose] public section

namespace Lemma.Link.QuerySearch

/-- The size of a full tree of branching `B` and height `h`. -/
def treeSize (B : Nat) : Nat → Nat
  | 0 => 1
  | h + 1 => 1 + B * treeSize B h

theorem treeSize_pos (B h : Nat) : 0 < treeSize B h := by
  cases h <;> simp [treeSize]

/-- The preorder position of the node of the frames `fs` in a full tree of height `h`. -/
def rankAux (B : Nat) : Nat → List Frame → Nat
  | _, [] => 0
  | h, f :: fs => 1 + f.t * treeSize B (h - 1) + rankAux B (h - 1) fs

/-- The frames are a node of the full tree: at most `h` of them, each with a child index below
`B`. -/
def InTree (B h : Nat) (fs : List Frame) : Prop := fs.length ≤ h ∧ ∀ f ∈ fs, f.t < B

theorem rankAux_lt (B : Nat) : ∀ (h : Nat) (fs : List Frame), InTree B h fs →
    rankAux B h fs < treeSize B h
  | h, [], _ => by simp [rankAux, treeSize_pos]
  | 0, _ :: _, ⟨hl, _⟩ => by simp at hl
  | h + 1, f :: fs, ⟨hl, ht⟩ => by
    have ih := rankAux_lt B h fs ⟨by simp at hl; omega, fun g hg => ht g (List.mem_cons_of_mem _ hg)⟩
    have hf : f.t + 1 ≤ B := ht f List.mem_cons_self
    simp only [rankAux, Nat.add_sub_cancel, treeSize]
    have : (f.t + 1) * treeSize B h ≤ B * treeSize B h := Nat.mul_le_mul_right _ hf
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

theorem rankAux_snoc (B : Nat) : ∀ (h : Nat) (fs : List Frame) (f : Frame), fs.length < h →
    rankAux B h (fs ++ [f]) = rankAux B h fs + 1 + f.t * treeSize B (h - fs.length - 1)
  | h, [], f, _ => by simp [rankAux]
  | 0, _ :: _, _, hl => by simp at hl
  | h + 1, g :: fs, f, hl => by
    simp only [List.cons_append, rankAux, Nat.add_sub_cancel, List.length_cons]
    rw [rankAux_snoc B h fs f (by simp at hl; omega)]
    have : h + 1 - (fs.length + 1) - 1 = h - fs.length - 1 := by omega
    rw [this]
    omega

/-- **Opening a frame**: the first child, the next position. -/
theorem rankAux_open (B h : Nat) (fs : List Frame) (f : Frame) (hl : fs.length < h)
    (ht : f.t = 0) : rankAux B h (fs ++ [f]) = rankAux B h fs + 1 := by
  rw [rankAux_snoc B h fs f hl, ht]
  simp

/-- The last position below the node of `fs`. -/
def lastBelow (B h : Nat) (fs : List Frame) : Nat := rankAux B h fs + treeSize B (h - fs.length) - 1

/-- **The next branch** is past every node below the current one. -/
theorem rankAux_next_gt (B h : Nat) : ∀ (fs fs' : List Frame), InTree B h fs →
    (∀ f ∈ fs, f.t < f.ws.length) → (∀ f ∈ fs, f.ws.length ≤ B) →
    nextF fs = some fs' → lastBelow B h fs < rankAux B h fs' := by
  intro fs
  induction fs using List.reverseRecOn with
  | nil => intro fs' _ _ _ h; simp [nextF_nil] at h
  | append_singleton pre f ih =>
    intro fs' hin hlt hle hn
    have hl : pre.length < h := by have := hin.1; simp at this; omega
    have hpre : InTree B h pre :=
      ⟨by omega, fun g hg => hin.2 g (List.mem_append_left _ hg)⟩
    have hfB : f.ws.length ≤ B := hle f (by simp)
    unfold lastBelow
    by_cases hm : f.t + 1 < f.ws.length
    · rw [nextF_move hm] at hn
      cases hn
      rw [rankAux_snoc B h pre _ hl, rankAux_snoc B h pre _ hl]
      simp only [List.length_append, List.length_singleton, Frame.next]
      have : h - (pre.length + 1) = h - pre.length - 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
      have := treeSize_pos B (h - pre.length - 1)
      omega
    · rw [nextF_drop hm] at hn
      have ih' := ih fs' hpre (fun g hg => hlt g (List.mem_append_left _ hg))
        (fun g hg => hle g (List.mem_append_left _ hg)) hn
      unfold lastBelow at ih'
      rw [rankAux_snoc B h pre f hl]
      simp only [List.length_append, List.length_singleton]
      have hft : f.t + 1 ≤ B := by have := hlt f (by simp); omega
      have hs : treeSize B (h - pre.length) = 1 + B * treeSize B (h - pre.length - 1) := by
        obtain ⟨k, hk⟩ : ∃ k, h - pre.length = k + 1 := ⟨h - pre.length - 1, by omega⟩
        rw [hk, treeSize]
        simp
      have h2 : h - (pre.length + 1) = h - pre.length - 1 := by omega
      rw [h2]
      rw [hs] at ih'
      have : (f.t + 1) * treeSize B (h - pre.length - 1) ≤ B * treeSize B (h - pre.length - 1) :=
        Nat.mul_le_mul_right _ hft
      rw [Nat.add_mul, Nat.one_mul] at this
      omega

/-- The next branch moves to a later position. -/
theorem rankAux_next (B h : Nat) {fs fs' : List Frame} (hin : InTree B h fs)
    (hlt : ∀ f ∈ fs, f.t < f.ws.length) (hle : ∀ f ∈ fs, f.ws.length ≤ B)
    (hn : nextF fs = some fs') : rankAux B h fs < rankAux B h fs' := by
  have := rankAux_next_gt B h fs fs' hin hlt hle hn
  unfold lastBelow at this
  have := treeSize_pos B (h - fs.length)
  omega

end Lemma.Link.QuerySearch
