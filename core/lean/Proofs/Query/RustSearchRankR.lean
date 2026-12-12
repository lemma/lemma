module

public import Proofs.Query.RustSearchTree
public import Proofs.Query.RustSearchRank

/-! sl-run-7, decision B: **the search by its real tree**.

`RustSearchRank.lean` places a node of the search at its preorder position in the full tree of
branching `B` and height `h` (`rankAux`, `treeSize B h` nodes). That is the measure of the loop, and
a bound on the nodes the loop visits that is exponential in `h` whatever the tree. The loop visits
the nodes of the tree of `K` itself, so here:

- `tsize K pre h`: the nodes of the tree of `K` below the node `pre`, down to `h` more frames;
- `rankR K pre h fs`: the preorder position of the node `pre ++ fs` among the nodes below `pre`
  (each earlier sibling counts the real size of its subtree, not `treeSize B (h - 1)`).

- `rankR_lt`: a node is at a position below the size of the tree.
- `rankR_open`: opening the first child of a branch is the next position.
- `rankR_next_gt`: the next branch (`tnext`) is past every node below the current one, so after a
  leaf the position grows by one at least.
- `tsize_le_treeSize`: with at most `B` witnesses at every branch, the real tree is within the full
  one. -/

@[expose] public section

namespace Lemma.Link.QuerySearch

variable {P X L : Type}

/-- `g 0 + ... + g (n - 1)`. -/
def sumBelow (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow g n + g n

theorem sumBelow_mono_n (g : Nat → Nat) {m n : Nat} (h : m ≤ n) : sumBelow g m ≤ sumBelow g n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem sumBelow_le_mul {g : Nat → Nat} {B : Nat} (hg : ∀ i, g i ≤ B) : ∀ n, sumBelow g n ≤ n * B
  | 0 => by simp [sumBelow]
  | n + 1 => by
    have := sumBelow_le_mul hg n
    have := hg n
    simp only [sumBelow, Nat.succ_mul]
    omega

theorem sumBelow_congr {g g' : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → g i = g' i) →
    sumBelow g n = sumBelow g' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumBelow]
    rw [sumBelow_congr (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- **The nodes of the tree of `K` below the node `pre`**, down to `h` more frames: a leaf is one
node, a branch one node and the nodes below each of its children. -/
def tsize (K : List (TFrame P X) → TNode P X L) (pre : List (TFrame P X)) : Nat → Nat
  | 0 => 1
  | h + 1 =>
    match K pre with
    | .leaf _ => 1
    | .branch q ws => 1 + sumBelow (fun i => tsize K (pre ++ [⟨q, ws, i⟩]) h) ws.length

theorem tsize_pos (K : List (TFrame P X) → TNode P X L) (pre : List (TFrame P X)) :
    ∀ h, 0 < tsize K pre h
  | 0 => by simp [tsize]
  | h + 1 => by
    simp only [tsize]
    split <;> omega

theorem tsize_branch {K : List (TFrame P X) → TNode P X L} {pre : List (TFrame P X)} {q : P}
    {ws : List X} (hk : K pre = .branch q ws) (h : Nat) :
    tsize K pre (h + 1) = 1 + sumBelow (fun i => tsize K (pre ++ [⟨q, ws, i⟩]) h) ws.length := by
  simp only [tsize, hk]

theorem tsize_leaf {K : List (TFrame P X) → TNode P X L} {pre : List (TFrame P X)}
    (hk : (K pre).IsLeaf) (h : Nat) : tsize K pre h = 1 := by
  cases h with
  | zero => rfl
  | succ h =>
    simp only [tsize]
    split
    · rfl
    · rename_i q ws heq
      rw [heq] at hk
      exact hk.elim

/-- **The preorder position of the node `pre ++ fs`** among the nodes below `pre` (down to `h`
more frames): one for each frame, and the nodes below each earlier sibling. -/
def rankR (K : List (TFrame P X) → TNode P X L) : List (TFrame P X) → Nat → List (TFrame P X) → Nat
  | _, _, [] => 0
  | pre, h, f :: fs =>
    1 + sumBelow (fun i => tsize K (pre ++ [⟨f.p, f.ws, i⟩]) (h - 1)) f.t +
      rankR K (pre ++ [f]) (h - 1) fs

variable {K : List (TFrame P X) → TNode P X L}

/-- **A node is below the size of the tree.** -/
theorem rankR_lt {pre fs : List (TFrame P X)} (hr : ReachFrom K pre fs) :
    ∀ {h : Nat}, fs.length ≤ h → rankR K pre h fs < tsize K pre h := by
  induction hr with
  | nil pre => intro h _; simp [rankR, tsize_pos]
  | @cons pre f fs h1 h2 _ ih =>
    intro h hl
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by simp at hl; omega⟩
    have ih' := ih (h := h') (by simp at hl; omega)
    rw [tsize_branch h1]
    simp only [rankR, Nat.add_sub_cancel]
    have hle := sumBelow_mono_n (fun i => tsize K (pre ++ [⟨f.p, f.ws, i⟩]) h') h2
    simp only [sumBelow] at hle
    have hf : (⟨f.p, f.ws, f.t⟩ : TFrame P X) = f := rfl
    rw [hf] at hle
    omega

/-- The position of a node one frame down. -/
theorem rankR_snoc (pre : List (TFrame P X)) (f : TFrame P X) :
    ∀ (fs : List (TFrame P X)) (h : Nat), fs.length < h →
      rankR K pre h (fs ++ [f]) = rankR K pre h fs + 1 +
        sumBelow (fun i => tsize K (pre ++ fs ++ [⟨f.p, f.ws, i⟩]) (h - fs.length - 1)) f.t := by
  intro fs
  induction fs generalizing pre with
  | nil => intro h _; simp [rankR]
  | cons g fs ih =>
    intro h hl
    simp only [List.cons_append, rankR, List.length_cons] at hl ⊢
    rw [ih (pre ++ [g]) (h - 1) (by omega)]
    have e : h - 1 - fs.length - 1 = h - (fs.length + 1) - 1 := by omega
    simp only [List.append_assoc, List.cons_append, List.nil_append, e]
    omega

/-- **Opening the first child** is the next position. -/
theorem rankR_open (fs : List (TFrame P X)) (f : TFrame P X) (h : Nat) (hl : fs.length < h)
    (ht : f.t = 0) : rankR K [] h (fs ++ [f]) = rankR K [] h fs + 1 := by
  rw [rankR_snoc [] f fs h hl, ht]
  simp [sumBelow]

/-- A node that ends with a frame: the node before it is one, and a branch with that frame's
witnesses. -/
theorem reachFrom_snoc_inv {q : List (TFrame P X)} : ∀ {pre : List (TFrame P X)} {f : TFrame P X},
    ReachFrom K q (pre ++ [f]) →
      ReachFrom K q pre ∧ K (q ++ pre) = .branch f.p f.ws ∧ f.t < f.ws.length
  | [], f, h => by
    cases h with
    | cons h1 h2 _ => exact ⟨.nil _, by simpa using h1, h2⟩
  | g :: pre, f, h => by
    cases h with
    | cons h1 h2 h3 =>
      obtain ⟨a, b, c⟩ := reachFrom_snoc_inv h3
      exact ⟨.cons h1 h2 a, by simpa using b, c⟩

/-- The last position below the node `fs`. -/
def lastBelowR (K : List (TFrame P X) → TNode P X L) (h : Nat) (fs : List (TFrame P X)) : Nat :=
  rankR K [] h fs + tsize K fs (h - fs.length) - 1

/-- **The next branch** is past every node below the current one. -/
theorem rankR_next_gt (h : Nat) : ∀ (fs fs' : List (TFrame P X)), Reach K fs → fs.length ≤ h →
    tnext fs = some fs' → lastBelowR K h fs < rankR K [] h fs' := by
  intro fs
  induction fs using List.reverseRecOn with
  | nil => intro fs' _ _ hn; simp [tnext] at hn
  | append_singleton pre f ih =>
    intro fs' hr hl hn
    obtain ⟨hpre, hk, ht⟩ := reachFrom_snoc_inv hr
    simp only [List.nil_append] at hk
    have hlp : pre.length < h := by simp at hl; omega
    unfold lastBelowR
    rw [rankR_snoc [] f pre h hlp]
    simp only [List.nil_append, List.length_append, List.length_singleton]
    have e1 : h - (pre.length + 1) = h - pre.length - 1 := by omega
    rw [e1]
    have hf : (⟨f.p, f.ws, f.t⟩ : TFrame P X) = f := rfl
    by_cases hm : f.t + 1 < f.ws.length
    · rw [tnext_move hm] at hn
      cases hn
      rw [rankR_snoc [] _ pre h hlp]
      simp only [List.nil_append, TFrame.next, sumBelow, hf]
      have := tsize_pos K (pre ++ [f]) (h - pre.length - 1)
      omega
    · rw [tnext_drop hm] at hn
      have ih' := ih fs' hpre (by omega) hn
      unfold lastBelowR at ih'
      obtain ⟨k, hk'⟩ : ∃ k, h - pre.length = k + 1 := ⟨h - pre.length - 1, by omega⟩
      rw [hk', tsize_branch hk] at ih'
      have e2 : h - pre.length - 1 = k := by omega
      rw [e2]
      have hlen : f.ws.length = f.t + 1 := by omega
      rw [hlen] at ih'
      simp only [sumBelow, hf] at ih'
      omega

/-- **After a leaf**, the next branch is at a later position. -/
theorem rankR_next_leaf {h : Nat} {fs fs' : List (TFrame P X)} (hr : Reach K fs)
    (hl : fs.length ≤ h) (hleaf : (K fs).IsLeaf) (hn : tnext fs = some fs') :
    rankR K [] h fs + 1 ≤ rankR K [] h fs' := by
  have := rankR_next_gt h fs fs' hr hl hn
  unfold lastBelowR at this
  rw [tsize_leaf hleaf] at this
  omega

/-- **The real tree is within the full one**: with at most `B` witnesses at every branch below
`pre`, at most `treeSize B h` nodes. -/
theorem tsize_le_treeSize {B : Nat} : ∀ (h : Nat) (pre : List (TFrame P X)),
    (∀ gs q ws, ReachFrom K pre gs → K (pre ++ gs) = .branch q ws → ws.length ≤ B) →
    tsize K pre h ≤ treeSize B h
  | 0, _, _ => by simp [tsize, treeSize]
  | h + 1, pre, hB => by
    simp only [tsize, treeSize]
    split
    · omega
    · rename_i q ws hk
      have hw : ws.length ≤ B := hB [] q ws (.nil _) (by simpa using hk)
      have hc : ∀ i, (fun i => tsize K (pre ++ [⟨q, ws, i⟩]) h) i ≤ treeSize B h ∨ ws.length ≤ i := by
        intro i
        by_cases hi : i < ws.length
        · refine Or.inl (tsize_le_treeSize h _ fun gs q' ws' hg hk' => ?_)
          exact hB (⟨q, ws, i⟩ :: gs) q' ws' (.cons (by simpa using hk) hi hg) (by simpa using hk')
        · exact Or.inr (by omega)
      have hs : sumBelow (fun i => tsize K (pre ++ [⟨q, ws, i⟩]) h) ws.length ≤
          ws.length * treeSize B h := by
        have := sumBelow_le_mul (g := fun i => if i < ws.length then
          tsize K (pre ++ [⟨q, ws, i⟩]) h else 0) (B := treeSize B h) (fun i => by
            by_cases hi : i < ws.length
            · simp only [hi, ↓reduceIte]
              rcases hc i with h' | h'
              · exact h'
              · omega
            · simp [hi]) ws.length
        rw [sumBelow_congr (g' := fun i => if i < ws.length then
          tsize K (pre ++ [⟨q, ws, i⟩]) h else 0) (fun i hi => by simp [hi])]
        exact this
      have : ws.length * treeSize B h ≤ B * treeSize B h := Nat.mul_le_mul_right _ hw
      omega

end Lemma.Link.QuerySearch
