module

/-! Part C7a of goal 5 (the `search` loop of `astep.rs`): the tree of the search and the order in
which the loop visits its leaves, as pure Lean.

A node of the tree is a list of frames: a place read, its witnesses and the index of the one taken.
`K fs` says what the node `fs` is: a leaf with a label, or a branch that reads a place `q` with the
witnesses `ws` (one child per witness). `Reach K fs`: `fs` is a node of the tree of `K` (each frame
is a child of the branch of the frames before it).

The loop visits the nodes in preorder: at a branch it opens its first child (`fs ++ [⟨q, ws, 0⟩]`),
at a leaf it goes to the next branch (`tnext`, the odometer of `Choices::advance`: the last frame
with a witness left takes it, the frames after it are dropped). The leaves visited before the node
`fs` are the leaves whose indices diverge from those of `fs` to a smaller index (`Div`):

- `div_open`: opening a child visits no leaf;
- `before_next`: going on from a leaf adds that leaf;
- `before_last`: when no branch is left, every leaf is visited or is the last one. -/

@[expose] public section

namespace Lemma.Link.QuerySearch

/-- A node's frame: a place read, its witnesses, and the index of the witness taken. -/
structure TFrame (P X : Type) where
  p : P
  ws : List X
  t : Nat

/-- What a node is: a leaf with a label, or a branch that reads a place with its witnesses. -/
inductive TNode (P X L : Type) where
  | leaf (l : L)
  | branch (q : P) (ws : List X)

variable {P X L : Type}

def TNode.IsLeaf : TNode P X L → Prop
  | .leaf _ => True
  | .branch _ _ => False

/-- The frame with its next witness taken. -/
def TFrame.next (f : TFrame P X) : TFrame P X := { f with t := f.t + 1 }

/-- The next branch (`Choices::advance`): the last frame with a witness left takes it, the frames
after it are dropped. -/
def tnext : List (TFrame P X) → Option (List (TFrame P X))
  | [] => none
  | f :: fs =>
    match tnext fs with
    | some fs' => some (f :: fs')
    | none => if f.t + 1 < f.ws.length then some [f.next] else none

theorem tnext_nil : tnext ([] : List (TFrame P X)) = none := rfl

theorem tnext_move {fs : List (TFrame P X)} {f : TFrame P X} (h : f.t + 1 < f.ws.length) :
    tnext (fs ++ [f]) = some (fs ++ [f.next]) := by
  induction fs with
  | nil => simp [tnext, h]
  | cons g fs ih => simp [tnext, ih]

theorem tnext_drop {fs : List (TFrame P X)} {f : TFrame P X} (h : ¬ f.t + 1 < f.ws.length) :
    tnext (fs ++ [f]) = tnext fs := by
  induction fs with
  | nil => simp [tnext, h]
  | cons g fs ih =>
    simp only [List.cons_append, tnext, ih]

/-- The nodes `pre ++ fs` of the tree of `K` below the node `pre`. -/
inductive ReachFrom (K : List (TFrame P X) → TNode P X L) :
    List (TFrame P X) → List (TFrame P X) → Prop
  | nil (pre : List (TFrame P X)) : ReachFrom K pre []
  | cons {pre : List (TFrame P X)} {f : TFrame P X} {fs : List (TFrame P X)} :
      K pre = .branch f.p f.ws → f.t < f.ws.length → ReachFrom K (pre ++ [f]) fs →
      ReachFrom K pre (f :: fs)

/-- The nodes of the tree of `K`. -/
def Reach (K : List (TFrame P X) → TNode P X L) (fs : List (TFrame P X)) : Prop := ReachFrom K [] fs

variable {K : List (TFrame P X) → TNode P X L}

/-- **A child of a branch** is a node. -/
theorem reachFrom_snoc {pre fs : List (TFrame P X)} (h : ReachFrom K pre fs) {q : P} {ws : List X}
    (hk : K (pre ++ fs) = .branch q ws) {i : Nat} (hi : i < ws.length) :
    ReachFrom K pre (fs ++ [⟨q, ws, i⟩]) := by
  induction h with
  | nil pre => exact .cons (by simpa using hk) hi (.nil _)
  | cons h1 h2 _ ih =>
    exact .cons h1 h2 (ih (by simpa using hk))

theorem reach_snoc {fs : List (TFrame P X)} (h : Reach K fs) {q : P} {ws : List X}
    (hk : K fs = .branch q ws) {i : Nat} (hi : i < ws.length) : Reach K (fs ++ [⟨q, ws, i⟩]) :=
  reachFrom_snoc h (by simpa using hk) hi

/-- **The next branch** is a node. -/
theorem reachFrom_next {pre fs fs' : List (TFrame P X)} (h : ReachFrom K pre fs)
    (hn : tnext fs = some fs') : ReachFrom K pre fs' := by
  induction h generalizing fs' with
  | nil => simp [tnext] at hn
  | @cons pre f fs h1 h2 h3 ih =>
    simp only [tnext] at hn
    cases hfs : tnext fs with
    | some g =>
      rw [hfs] at hn
      cases hn
      exact .cons h1 h2 (ih hfs)
    | none =>
      rw [hfs] at hn
      by_cases hm : f.t + 1 < f.ws.length
      · simp only [hm, ↓reduceIte, Option.some.injEq] at hn
        subst hn
        exact .cons h1 hm (.nil _)
      · simp [hm] at hn

theorem reach_next {fs fs' : List (TFrame P X)} (h : Reach K fs) (hn : tnext fs = some fs') :
    Reach K fs' :=
  reachFrom_next h hn

/-! ## The order of the leaves -/

/-- The indices of the frames. -/
def idx (fs : List (TFrame P X)) : List Nat := fs.map (·.t)

/-- `a` diverges from `b` to a smaller index. -/
def Div : List Nat → List Nat → Prop
  | x :: a, y :: b => x < y ∨ (x = y ∧ Div a b)
  | _, _ => False

theorem div_nil_right (a : List Nat) : ¬ Div a [] := by
  cases a <;> simp [Div]

theorem div_nil_left (b : List Nat) : ¬ Div [] b := by
  cases b <;> simp [Div]

/-- **Opening the first child** visits no leaf. -/
theorem div_open (l : List Nat) : ∀ (a : List Nat), Div l (a ++ [0]) ↔ Div l a
  | [] => by
    cases l with
    | nil => simp [Div]
    | cons x l => simp [Div, div_nil_right]
  | y :: a => by
    cases l with
    | nil => simp [Div]
    | cons x l =>
      simp only [List.cons_append, Div]
      rw [div_open l a]

/-- A leaf is below no other node: the node below a leaf is that leaf. -/
theorem reachFrom_leaf {pre gs : List (TFrame P X)} (h : ReachFrom K pre gs) (hl : (K pre).IsLeaf) :
    gs = [] := by
  cases h with
  | nil => rfl
  | cons h1 _ _ => rw [h1] at hl; exact hl.elim

/-- Two children of the same branch with the same index are the same frame. -/
theorem frame_eq {pre : List (TFrame P X)} {f g : TFrame P X} (hf : K pre = .branch f.p f.ws)
    (hg : K pre = .branch g.p g.ws) (ht : g.t = f.t) : g = f := by
  rw [hf] at hg
  simp only [TNode.branch.injEq] at hg
  obtain ⟨hp, hw⟩ := hg
  cases f; cases g
  simp_all

/-- **When no branch is left**, every leaf below `pre` comes before the leaf `pre ++ fs`, or is it. -/
theorem before_lastFrom {pre fs : List (TFrame P X)} (h : ReachFrom K pre fs)
    (hl : (K (pre ++ fs)).IsLeaf) (hn : tnext fs = none) {gs : List (TFrame P X)}
    (hg : ReachFrom K pre gs) (hgl : (K (pre ++ gs)).IsLeaf) :
    Div (idx gs) (idx fs) ∨ gs = fs := by
  induction h generalizing gs with
  | nil pre =>
    simp only [List.append_nil] at hl
    exact Or.inr (reachFrom_leaf hg hl)
  | @cons pre f fs h1 h2 h3 ih =>
    simp only [tnext] at hn
    cases hfs : tnext fs with
    | some _ => rw [hfs] at hn; cases hn
    | none =>
      rw [hfs] at hn
      have hm : ¬ f.t + 1 < f.ws.length := by
        intro hm
        simp [hm] at hn
      cases hg with
      | nil =>
        simp only [List.append_nil] at hgl
        rw [h1] at hgl
        exact hgl.elim
      | @cons _ g gs' g1 g2 g3 =>
        have hle : g.t ≤ f.t := by
          rw [h1] at g1
          simp only [TNode.branch.injEq] at g1
          rw [← g1.2] at g2
          omega
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl (Or.inl hlt)
        · have hgf := frame_eq h1 g1 heq
          subst hgf
          have hl' : (K ((pre ++ [g]) ++ fs)).IsLeaf := by simpa using hl
          have hgl' : (K ((pre ++ [g]) ++ gs')).IsLeaf := by simpa using hgl
          rcases ih hl' hfs g3 hgl' with hd | he
          · exact Or.inl (Or.inr ⟨rfl, hd⟩)
          · exact Or.inr (by rw [he])

/-- **Going on from a leaf**: the leaves before the next branch are those before the leaf and the
leaf itself. -/
theorem before_nextFrom {pre fs fs' : List (TFrame P X)} (h : ReachFrom K pre fs)
    (hl : (K (pre ++ fs)).IsLeaf) (hn : tnext fs = some fs') {gs : List (TFrame P X)}
    (hg : ReachFrom K pre gs) (hgl : (K (pre ++ gs)).IsLeaf) :
    Div (idx gs) (idx fs') ↔ Div (idx gs) (idx fs) ∨ gs = fs := by
  induction h generalizing gs fs' with
  | nil pre => simp [tnext] at hn
  | @cons pre f fs h1 h2 h3 ih =>
    have hl' : (K ((pre ++ [f]) ++ fs)).IsLeaf := by simpa using hl
    cases hg with
    | nil =>
      simp only [List.append_nil] at hgl
      rw [h1] at hgl
      exact hgl.elim
    | @cons _ g gs' g1 g2 g3 =>
      have hgl' : (K ((pre ++ [g]) ++ gs')).IsLeaf := by simpa using hgl
      simp only [tnext] at hn
      cases hfs : tnext fs with
      | some fs'' =>
        rw [hfs] at hn
        cases hn
        simp only [idx, List.map_cons, Div, List.cons.injEq]
        by_cases heq : g.t = f.t
        · have hgf := frame_eq h1 g1 heq
          subst hgf
          have := ih hl' hfs g3 hgl'
          simp only [idx] at this
          simp only [true_and, this, Nat.lt_irrefl, false_or]
        · constructor
          · rintro (h | ⟨h, -⟩)
            · exact Or.inl (Or.inl h)
            · exact absurd h heq
          · rintro ((h | ⟨h, -⟩) | ⟨h, -⟩)
            · exact Or.inl h
            · exact absurd h heq
            · exact absurd (by rw [h]) heq
      | none =>
        rw [hfs] at hn
        by_cases hm : f.t + 1 < f.ws.length
        · simp only [hm, ↓reduceIte, Option.some.injEq] at hn
          subst hn
          simp only [idx, List.map_cons, List.map_nil, TFrame.next, Div, div_nil_right, and_false,
            or_false, List.cons.injEq]
          constructor
          · intro hlt
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
            · exact Or.inl (Or.inl hlt')
            · have hgf := frame_eq h1 g1 heq
              subst hgf
              rcases before_lastFrom h3 hl' hfs g3 hgl' with hd | he
              · exact Or.inl (Or.inr ⟨rfl, hd⟩)
              · exact Or.inr ⟨rfl, he⟩
          · rintro ((h | ⟨h, -⟩) | ⟨h, -⟩)
            · omega
            · omega
            · rw [h]; omega
        · simp [hm] at hn

/-! ## The tree from the root -/

/-- The leaves visited before the node `fs`. -/
def Before (K : List (TFrame P X) → TNode P X L) (fs gs : List (TFrame P X)) : Prop :=
  Reach K gs ∧ (K gs).IsLeaf ∧ Div (idx gs) (idx fs)

theorem before_root (gs : List (TFrame P X)) : ¬ Before K [] gs := by
  rintro ⟨-, -, h⟩
  exact div_nil_right _ h

/-- **Opening a branch** visits no leaf. -/
theorem before_open (fs : List (TFrame P X)) (f : TFrame P X) (ht : f.t = 0)
    (gs : List (TFrame P X)) : Before K (fs ++ [f]) gs ↔ Before K fs gs := by
  unfold Before idx
  rw [List.map_append, List.map_singleton, ht, div_open]

/-- **Going on from a leaf** adds it. -/
theorem before_next {fs fs' : List (TFrame P X)} (h : Reach K fs) (hl : (K fs).IsLeaf)
    (hn : tnext fs = some fs') (gs : List (TFrame P X)) :
    Before K fs' gs ↔ Before K fs gs ∨ gs = fs := by
  constructor
  · rintro ⟨hg, hgl, hd⟩
    rcases (before_nextFrom (pre := []) h (by simpa using hl) hn hg (by simpa using hgl)).mp hd
      with hd | he
    · exact Or.inl ⟨hg, hgl, hd⟩
    · exact Or.inr he
  · rintro (⟨hg, hgl, hd⟩ | rfl)
    · exact ⟨hg, hgl,
        (before_nextFrom (pre := []) h (by simpa using hl) hn hg (by simpa using hgl)).mpr
          (Or.inl hd)⟩
    · exact ⟨h, hl,
        (before_nextFrom (pre := []) h (by simpa using hl) hn h (by simpa using hl)).mpr
          (Or.inr rfl)⟩

/-- **The last leaf**: when no branch is left, every leaf is before it or is it. -/
theorem before_last {fs : List (TFrame P X)} (h : Reach K fs) (hl : (K fs).IsLeaf)
    (hn : tnext fs = none) (gs : List (TFrame P X)) :
    (Reach K gs ∧ (K gs).IsLeaf) ↔ Before K fs gs ∨ gs = fs := by
  constructor
  · rintro ⟨hg, hgl⟩
    rcases before_lastFrom (pre := []) h (by simpa using hl) hn hg (by simpa using hgl) with hd | he
    · exact Or.inl ⟨hg, hgl, hd⟩
    · exact Or.inr he
  · rintro (⟨hg, hgl, -⟩ | rfl)
    · exact ⟨hg, hgl⟩
    · exact ⟨h, hl⟩

end Lemma.Link.QuerySearch
