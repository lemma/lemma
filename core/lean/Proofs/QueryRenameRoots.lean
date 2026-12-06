module
public import Proofs.QueryRenameSit
public import Proofs.QueryRenameWorld
public import Proofs.QueryFinitePatternBase

/-! Two roots of one class and the renaming that swaps them (design A.7, revision 3).

A root is the path `R = Φ.keyOf l ++ [.position 0]` of the row at the position `0` that
`Supplied.rows` gives at a `given` whose frame is sited (`IsRoot`), of the definition `dd` of its
rows. The class of a root is its definition, the rows on its path and whether `AInstanceAt` reaches
it (`OneClass`). The renaming swaps the prefixes of the two roots (`swapK`). Two roots of one class
are equal or neither is a prefix of the other (`incomparable`), so the swap is an involution, and it
satisfies the laws of the renaming (`laws_swap`): the keys below a root are never supplied
(`req_below`), and the rows of a key below a root are those of the root and of the part below
(`rows_append`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Ren

/-! ## Rows of a path -/

theorem rowsRev_one (x : Nat) : Key.rowsRev [x] = 0 := by
  rcases x with _ | _ | _ | x <;> simp [Key.rowsRev]

theorem rowsRev_cons2 (x y : Nat) (r : List Nat) :
    Key.rowsRev (x :: y :: r) = if x = 2 ∧ y = 0 then Key.rowsRev r + 1 else Key.rowsRev (y :: r) := by
  rcases x with _ | _ | _ | x <;> rcases y with _ | y <;> simp [Key.rowsRev]

theorem rowsRev_append (ys : List Nat) (hy : ∀ x, ys.head? = some x → x = 2) :
    ∀ xs : List Nat, Key.rowsRev (xs ++ ys) = Key.rowsRev xs + Key.rowsRev ys
  | [] => by simp [Key.rowsRev]
  | [x] => by
    rw [rowsRev_one, Nat.zero_add]
    cases ys with
    | nil => rw [List.append_nil, rowsRev_one]; rfl
    | cons y ys =>
      have hy2 := hy y rfl
      subst hy2
      rw [List.singleton_append, rowsRev_cons2]
      simp
  | x :: y :: r => by
    rw [List.cons_append, List.cons_append, rowsRev_cons2, rowsRev_cons2]
    split
    · rw [rowsRev_append ys hy r]
      omega
    · rw [← List.cons_append, rowsRev_append ys hy (y :: r)]

/-- The rows of a path that ends in a position, then more: the rows of each. -/
theorem rows_append {a : Key} {j : Nat} (ha : a.getLast? = some (.position j)) (b : Key) :
    Key.rows (a ++ b) = Key.rows a + Key.rows b := by
  unfold Key.rows
  rw [List.reverse_append, List.map_append, rowsRev_append]
  · omega
  · intro x hx
    rw [List.head?_map, List.head?_reverse, ha] at hx
    simp [Segment.kind] at hx
    omega

/-! ## Roots and classes -/

/-- The row at the position `0` of a `given` of a sited frame, whose rows have the definition
`dd`: the root `R`. -/
def IsRoot (w : World) (R : Key) (dd : Nat) : Prop :=
  ∃ (Φ : Frame) (l : Nat) (D : Definition) (m : MemberDecl),
    R = Φ.keyOf l ++ [.position 0] ∧ MS w.ctx.evidence Φ.instance.definition Φ.instance.path ∧
    w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
    (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) ∧ w.Unsettled Φ l m.ty

/-- `AInstanceAt` reaches the row at the root. -/
def Reached (w : World) (R : Key) (dd : Nat) : Prop :=
  ∃ rs, AInstanceAt w R (.mk dd R []) rs

/-- Two roots of one class: the same definition, as many rows, and both reached or neither. -/
structure OneClass (w : World) (R1 R2 : Key) (dd : Nat) : Prop where
  root1 : IsRoot w R1 dd
  root2 : IsRoot w R2 dd
  rows : Key.rows R1 = Key.rows R2
  reached : Reached w R1 dd ↔ Reached w R2 dd

theorem OneClass.symm {w : World} {R1 R2 : Key} {dd : Nat} (h : OneClass w R1 R2 dd) :
    OneClass w R2 R1 dd :=
  ⟨h.root2, h.root1, h.rows.symm, h.reached.symm⟩

theorem IsRoot.shape {w : World} {R : Key} {dd : Nat} (h : IsRoot w R dd) :
    ∃ q l, R = q ++ [.label l, .position 0] := by
  obtain ⟨Φ, l, -, -, rfl, -⟩ := h
  exact ⟨Φ.instance.path, l, by simp [Frame.keyOf]⟩

theorem IsRoot.last {w : World} {R : Key} {dd : Nat} (h : IsRoot w R dd) :
    R.getLast? = some (.position 0) := by
  obtain ⟨q, l, rfl⟩ := h.shape
  simp

/-- Two roots of one class are equal, or neither is a prefix of the other. -/
theorem incomparable {w : World} {R1 R2 : Key} {dd : Nat} (h : OneClass w R1 R2 dd) :
    R1 = R2 ∨ (¬ R1 <+: R2 ∧ ¬ R2 <+: R1) := by
  have key : ∀ {Ra Rb : Key}, IsRoot w Ra dd → IsRoot w Rb dd → Key.rows Ra = Key.rows Rb →
      Ra <+: Rb → Ra = Rb := by
    intro Ra Rb ha hb hr hp
    obtain ⟨z, rfl⟩ := hp
    by_cases hz : z = []
    · simp [hz]
    exfalso
    obtain ⟨q, l, hq⟩ := hb.shape
    have hla := ha.last
    obtain ⟨z0, s, hzs⟩ := List.eq_nil_or_concat z |>.resolve_left hz
    rw [List.concat_eq_append] at hzs
    subst hzs
    by_cases hz0 : z0 = []
    · subst hz0
      have e : Ra ++ [s] = (q ++ [.label l]) ++ [.position 0] := by simpa using hq
      obtain ⟨e1, -⟩ := List.append_inj' e rfl
      have : Ra.getLast? = some (.label l) := by rw [e1]; simp
      rw [hla] at this
      cases this
    · have hr2 := rows_append hla (z0 ++ [s])
      have h1 : 1 ≤ Key.rows (z0 ++ [s]) := by
        have hq' : z0 ++ [s] = (q.drop Ra.length) ++ [.label l, .position 0] := by
          have hlen : Ra.length ≤ q.length := by
            have e := congrArg List.length hq
            simp at e
            have : z0.length ≥ 1 := List.length_pos_iff.mpr hz0
            omega
          have := congrArg (List.drop Ra.length) hq
          rw [List.drop_left] at this
          rw [this, List.drop_append_of_le_length hlen]
        rw [hq', QueryFinitePattern.finP_rows_row]
        omega
      rw [← hr] at hr2
      omega
  by_cases he : R1 = R2
  · exact Or.inl he
  · exact Or.inr ⟨fun hp => he (key h.root1 h.root2 h.rows hp),
      fun hp => he (key h.root2 h.root1 h.rows.symm hp).symm⟩

/-! ## The swap of two roots -/

/-- The keys below one of two roots. -/
def Below (R1 R2 : Key) (k : Key) : Prop := R1 <+: k ∨ R2 <+: k

/-- The swap of the prefixes `R1` and `R2` of a key. -/
noncomputable def swapK (R1 R2 : Key) (k : Key) : Key :=
  if R1 <+: k then R2 ++ k.drop R1.length else if R2 <+: k then R1 ++ k.drop R2.length else k

section Swap

variable {R1 R2 : Key}

theorem swap_one {k : Key} (h : R1 <+: k) : swapK R1 R2 k = R2 ++ k.drop R1.length := by
  simp [swapK, h]

theorem swap_two {k : Key} (h1 : ¬ R1 <+: k) (h : R2 <+: k) :
    swapK R1 R2 k = R1 ++ k.drop R2.length := by
  simp [swapK, h1, h]

theorem swap_none {k : Key} (h1 : ¬ R1 <+: k) (h2 : ¬ R2 <+: k) : swapK R1 R2 k = k := by
  simp [swapK, h1, h2]

theorem prefix_cases {a b k : Key} (ha : a <+: k) (hb : b <+: k) : a <+: b ∨ b <+: a := by
  rcases le_total a.length b.length with h | h
  · exact Or.inl (List.prefix_of_prefix_length_le ha hb h)
  · exact Or.inr (List.prefix_of_prefix_length_le hb ha h)

theorem swap_inv (hinc : R1 = R2 ∨ (¬ R1 <+: R2 ∧ ¬ R2 <+: R1)) (k : Key) :
    swapK R1 R2 (swapK R1 R2 k) = k := by
  rcases hinc with rfl | ⟨h12, h21⟩
  · by_cases h : R1 <+: k
    · rw [swap_one h, swap_one (List.prefix_append _ _), List.drop_left]
      exact List.prefix_iff_eq_append.mp h
    · rw [swap_none h h, swap_none h h]
  · by_cases h1 : R1 <+: k
    · rw [swap_one h1]
      have hn : ¬ R1 <+: R2 ++ k.drop R1.length := by
        intro hp
        rcases prefix_cases hp (List.prefix_append R2 _) with h | h
        · exact h12 h
        · exact h21 h
      rw [swap_two hn (List.prefix_append _ _), List.drop_left]
      exact List.prefix_iff_eq_append.mp h1
    · by_cases h2 : R2 <+: k
      · rw [swap_two h1 h2, swap_one (List.prefix_append _ _), List.drop_left]
        exact List.prefix_iff_eq_append.mp h2
      · rw [swap_none h1 h2, swap_none h1 h2]

theorem swap_keep {k : Key} (h : Below R1 R2 k) : Below R1 R2 (swapK R1 R2 k) := by
  by_cases h1 : R1 <+: k
  · rw [swap_one h1]; exact Or.inr (List.prefix_append _ _)
  · rcases h with h | h
    · exact absurd h h1
    · rw [swap_two h1 h]; exact Or.inl (List.prefix_append _ _)

theorem swap_app (hinc : R1 = R2 ∨ (¬ R1 <+: R2 ∧ ¬ R2 <+: R1)) {k : Key} (h : Below R1 R2 k)
    (x : Key) : swapK R1 R2 (k ++ x) = swapK R1 R2 k ++ x := by
  by_cases h1 : R1 <+: k
  · rw [swap_one h1, swap_one (h1.trans (List.prefix_append _ _)),
      List.drop_append_of_le_length h1.length_le, List.append_assoc]
  · rcases h with h | h
    · exact absurd h h1
    have h1' : ¬ R1 <+: k ++ x := by
      intro hp
      rcases prefix_cases hp (h.trans (List.prefix_append _ x)) with h' | h'
      · exact h1 (h'.trans h)
      · rcases hinc with rfl | ⟨-, h21⟩
        · exact h1 h
        · exact h21 h'
    rw [swap_two h1 h, swap_two h1' (h.trans (List.prefix_append _ _)),
      List.drop_append_of_le_length h.length_le, List.append_assoc]

theorem below_ext {k : Key} (h : Below R1 R2 k) (x : Key) : Below R1 R2 (k ++ x) := by
  rcases h with h | h
  · exact Or.inl (h.trans (List.prefix_append _ _))
  · exact Or.inr (h.trans (List.prefix_append _ _))

end Swap

/-! ## No key below a root is supplied -/

theorem req_below {c : Ctx} {N : Nat} (hI : c.Intake N) {R k : Key}
    (hR : ∃ q l, R = q ++ [.label l, .position 0]) (h : R <+: k) : c.req k = none := by
  obtain ⟨q, l, rfl⟩ := hR
  obtain ⟨rest, rfl⟩ := h
  by_contra hne
  obtain ⟨n, -, hj, -⟩ := hI.2.1 _ q l 0 rest hne rfl
  omega

/-- The laws of the swap of two roots of one class, in a world whose request a plan accepts. -/
theorem laws_swap {w : World} {R1 R2 : Key} {dd N : Nat} (h : OneClass w R1 R2 dd)
    (hI : w.ctx.Intake N) : Laws w.ctx (swapK R1 R2) (Below R1 R2) where
  inv := swap_inv (incomparable h)
  keep _ hk := swap_keep hk
  app k x hk := swap_app (incomparable h) hk x
  ext k x hk := below_ext hk x
  req k x hk := by
    rcases hk with hk | hk
    · exact req_below hI h.root1.shape (hk.trans (List.prefix_append _ _))
    · exact req_below hI h.root2.shape (hk.trans (List.prefix_append _ _))

/-- The rows of a key below a root are kept by the swap. -/
theorem rows_swap {w : World} {R1 R2 : Key} {dd : Nat} (h : OneClass w R1 R2 dd) {k : Key}
    (hk : Below R1 R2 k) : Key.rows (swapK R1 R2 k) = Key.rows k := by
  by_cases h1 : R1 <+: k
  · obtain ⟨x, rfl⟩ := h1
    rw [swap_one (List.prefix_append _ _), List.drop_left, rows_append h.root2.last,
      rows_append h.root1.last, h.rows]
  · rcases hk with hk | hk
    · exact absurd hk h1
    obtain ⟨x, rfl⟩ := hk
    rw [swap_two h1 (List.prefix_append _ _), List.drop_left, rows_append h.root1.last,
      rows_append h.root2.last, h.rows]

end Ren

end Lemma.Ir
