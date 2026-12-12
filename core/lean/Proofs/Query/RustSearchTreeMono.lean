module

public import Proofs.Query.RustSearchRankR
public import Proofs.Query.RustSearchLoopBase

/-! sl-run-10, decision B: **the real tree of a search, compared**.

- `tsize_mono`: a tree whose branches are branches of another, with the same witnesses, has at most
  as many nodes (down to fewer frames). For the trees of a search (`kindOf`), more places given
  keep every branch (`kindOf_branch_mono`), so the tree only grows with the places given
  (`tsize_kindOf_mono`): a place outside them is a leaf (`miss`) of one node, a place inside a
  branch of at least one.
- `path_ws_le_tsize`: the witnesses of the frames of a node and of its own branch are distinct
  nodes of the tree (the children of its ancestors and its own), so they are fewer than its nodes.
  This is the pool of `Choices` (`Choices::open`), bounded by the real tree, not by `(D + 1) * B`. -/

@[expose] public section

namespace Lemma.Link.QuerySearch

open Lemma.Ir

variable {P X L : Type}

/-! ## Sums below -/

theorem sumBelow_le_of_le {g g' : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → g i ≤ g' i) →
    sumBelow g n ≤ sumBelow g' n
  | 0, _ => le_refl _
  | n + 1, h => by
    have := sumBelow_le_of_le (n := n) fun i hi => h i (Nat.lt_succ_of_lt hi)
    have := h n (Nat.lt_succ_self n)
    simp only [sumBelow]
    omega

/-- Each term at least one: the sum is at least the count. -/
theorem sumBelow_ge_n {g : Nat → Nat} (hg : ∀ i, 1 ≤ g i) : ∀ n, n ≤ sumBelow g n
  | 0 => le_refl _
  | n + 1 => by
    have := sumBelow_ge_n hg n
    have := hg n
    simp only [sumBelow]
    omega

/-- Each term at least one: the sum is at least one term and one for each other. -/
theorem sumBelow_ge_pick {g : Nat → Nat} (hg : ∀ i, 1 ≤ g i) :
    ∀ {n t : Nat}, t < n → n - 1 + g t ≤ sumBelow g n
  | 0, _, ht => absurd ht (Nat.not_lt_zero _)
  | n + 1, t, ht => by
    simp only [sumBelow]
    by_cases htn : t = n
    · subst htn
      have := sumBelow_ge_n hg t
      omega
    · have ih := sumBelow_ge_pick hg (n := n) (t := t) (by omega)
      have := hg n
      omega

/-! ## Monotone trees -/

/-- **A tree whose branches are branches of another has at most as many nodes**, down to fewer
frames. -/
theorem tsize_mono {K K' : List (TFrame P X) → TNode P X L}
    (hK : ∀ pre q ws, K pre = .branch q ws → K' pre = .branch q ws) :
    ∀ (h h' : Nat) (pre : List (TFrame P X)), h ≤ h' → tsize K pre h ≤ tsize K' pre h'
  | 0, h', pre, _ => by
    have := tsize_pos K' pre h'
    simp only [tsize]
    omega
  | h + 1, h', pre, hh => by
    obtain ⟨h'', rfl⟩ : ∃ h'', h' = h'' + 1 := ⟨h' - 1, by omega⟩
    cases hk : K pre with
    | leaf l =>
      have := tsize_pos K' pre (h'' + 1)
      rw [tsize_leaf (by rw [hk]; trivial)]
      omega
    | branch q ws =>
      rw [tsize_branch hk, tsize_branch (hK pre q ws hk)]
      have := sumBelow_le_of_le (n := ws.length)
        (g := fun i => tsize K (pre ++ [⟨q, ws, i⟩]) h)
        (g' := fun i => tsize K' (pre ++ [⟨q, ws, i⟩]) h'')
        fun i _ => tsize_mono hK h h'' _ (by omega)
      omega

/-- More places given keep every branch of the tree of a search. -/
theorem kindOf_branch_mono {c : Ctx} {R : Place → ARec} {ps ps' : List Place} {m : AbsStep.Mode}
    {S : List Entry → SRes} {fixedL : List Entry} (hps : ∀ q ∈ ps, q ∈ ps')
    {fs : List LFrame} {q : Place} {ws : List Outcome}
    (h : kindOf c R ps m S fixedL fs = .branch q ws) :
    kindOf c R ps' m S fixedL fs = .branch q ws := by
  obtain ⟨hS, hq, rfl, hne⟩ := kindOf_branch h
  unfold kindOf
  rw [hS]
  simp only [hps q hq, ↓reduceIte, hne]

/-- **The tree of a search only grows with the places given** (and the frames allowed). -/
theorem tsize_kindOf_mono {c : Ctx} {R : Place → ARec} {ps ps' : List Place} {m : AbsStep.Mode}
    {S : List Entry → SRes} {fixedL : List Entry} (hps : ∀ q ∈ ps, q ∈ ps')
    {h h' : Nat} (hh : h ≤ h') (pre : List LFrame) :
    tsize (kindOf c R ps m S fixedL) pre h ≤ tsize (kindOf c R ps' m S fixedL) pre h' :=
  tsize_mono (fun _ _ _ hk => kindOf_branch_mono hps hk) h h' pre hh

/-! ## The witnesses on the way to a node -/

/-- **The witnesses of the frames of a node and of its own branch are fewer than the nodes of the
tree**: they are distinct children of its ancestors and of itself. -/
theorem path_ws_le_tsize {K : List (TFrame P X) → TNode P X L} {pre fs : List (TFrame P X)}
    (hr : ReachFrom K pre fs) :
    ∀ {h : Nat} {q : P} {ws : List X}, fs.length < h → K (pre ++ fs) = .branch q ws →
      (fs.map (·.ws.length)).sum + ws.length + 1 ≤ tsize K pre h := by
  induction hr with
  | nil pre =>
    intro h q ws hl hk
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by simp at hl; omega⟩
    rw [tsize_branch (by simpa using hk)]
    have := sumBelow_ge_n (fun i => Nat.succ_le_of_lt (tsize_pos K (pre ++ [⟨q, ws, i⟩]) h')) ws.length
    simp only [List.map_nil, List.sum_nil]
    omega
  | @cons pre f fs h1 h2 _ ih =>
    intro h q ws hl hk
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by simp at hl; omega⟩
    have ih' := ih (h := h') (q := q) (ws := ws) (by simp at hl; omega) (by simpa using hk)
    rw [tsize_branch h1]
    have hp := sumBelow_ge_pick (fun i => Nat.succ_le_of_lt (tsize_pos K (pre ++ [⟨f.p, f.ws, i⟩]) h')) h2
    have hf : (⟨f.p, f.ws, f.t⟩ : TFrame P X) = f := rfl
    simp only [hf] at hp
    simp only [List.map_cons, List.sum_cons]
    omega

end Lemma.Link.QuerySearch
