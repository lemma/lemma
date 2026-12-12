module

public import Proofs.QueryOutcomeChainTied

/-! Part OE of goal 5, run 11: **`NoFork` from where the binders of a frame come from** (the second
part of `ChainSlots`, reduced to three properties of the world).

A frame `Φ` has its binders from the world (`Prov`) when every binder at a position other than `0`
is an element (`ElemFrom`) of its list place `⟨outside, l⟩`, a good place, in the frame outside the
binder. Then no place of a chain in `Φ` forks from `Φ` (`noFork_of_prov`), given:

- `ElemsBelow` (every good place): every frame nested in an element of `κ` has each of its levels
  (a binder and the binders outside it) made below `κ` (`μ` of the operator of the level, in the frame
  outside it, is below `μ κ`), or made by `κ` itself (the level extends the frame of `κ` by its
  expression), or held by the frame of `κ` or a frame nested in it (`LevelIn`);
- `AboveInside`: a good place inside the body of an operator (its frame extends the frame outside
  the operator by a binder of the operator), or the list operand of the operator, is not above the
  operator in `μ`.

The proof (`noFork_of_prov`, by strong induction on the number of binders): a place of a chain in
`Φ` that forks from `Φ` at the binder of `op` (outside it the binders `rest`) is in the instance of
`Φ` or in a binder thunk. In the instance, or in a binder of `rest`, its frame is smaller than the
instance or the binder, but holds them: impossible. In a binder `k` at or inside the binder of `op`,
the thunk is an element of the list place `κ` outside `k` (`Prov`), which is inside the body of `op`
or its list operand; so the level of `op` in the forking frame is not made below `κ`
(`AboveInside`), nor by `κ` (the frame outside `k` differs, or `κ` is the list operand, a part of
`op`), and a frame that holds it in or under the frame outside `k` forks from the frame outside `k`
(the induction) or holds a level outside its own frame (impossible by size). -/

@[expose] public section

namespace Lemma.Ir

open Classical QueryDepth

namespace OutcomeChain

variable {w : World} {A : Annotations}

/-! ## Definitions -/

/-- `Ψ` is the frame of a place of a chain in the frame `Φ`. -/
def InF (Φ Ψ : Frame) : Prop := ∃ cs ρ, ChainF Φ cs ∧ ρ ∈ cs ∧ ρ.frame = Ψ

/-- `Ψ` is the frame of a place of a chain in the thunk `t`. -/
def InT (t : Thunk) (Ψ : Frame) : Prop := ∃ cs ρ, ChainT t cs ∧ ρ ∈ cs ∧ ρ.frame = Ψ

/-- The level `lv` (a binder and the binders outside it), with the instance `i` and the owner `ow`,
is held by `Φ` or by a frame of a place of a chain in `Φ`. -/
def LevelIn (Φ : Frame) (i : Instance) (ow : Option Nat) (lv : List ((Thunk × Nat) × Expr)) :
    Prop :=
  ∃ G, (G = Φ ∨ InF Φ G) ∧ G.instance = i ∧ G.owner = ow ∧ lv <:+ G.bound

/-- **Every level of `Ψ` is made below `κ`, by `κ`, or held by the frame of `κ`**: for the binder of
the operator `op` with the binders `R` outside it, the place of `op` in the frame outside it is below
`κ` in `μ`, or is `κ`, or the level is held by the frame of `κ` or a frame nested in it. -/
def LevelsBelow (w : World) (A : Annotations) (κ : Place) (Ψ : Frame) : Prop :=
  ∀ (ys : List ((Thunk × Nat) × Expr)) (β : Thunk × Nat) (op : Expr)
    (R : List ((Thunk × Nat) × Expr)), Ψ.bound = ys ++ (β, op) :: R →
    μ w A ⟨.mk Ψ.instance R Ψ.owner, op⟩ < μ w A κ ∨
      (Frame.mk Ψ.instance R Ψ.owner = κ.frame ∧ op = κ.expr) ∨
      LevelIn κ.frame Ψ.instance Ψ.owner ((β, op) :: R)

/-- **Premise shape (the elements of `κ` nest only frames whose levels are below `κ`).** -/
def ElemsBelow (w : World) (A : Annotations) (κ : Place) : Prop :=
  ∀ t, ElemFrom w κ t → ∀ Ψ, InT t Ψ → LevelsBelow w A κ Ψ

/-- `κ` is inside the body of the operator `op` in the frame `X` (its frame extends `X` by a binder
of `op`), or is the list operand of `op` in `X`. -/
def Inside (κ : Place) (X : Frame) (op : Expr) : Prop :=
  (κ.frame.instance = X.instance ∧ κ.frame.owner = X.owner ∧
    ∃ (zs : List ((Thunk × Nat) × Expr)) (β : Thunk × Nat), κ.frame.bound = zs ++ (β, op) :: X.bound) ∨
  (κ.frame = X ∧ ∃ b, op.bodyOp? = some (κ.expr, b))

/-- The binder of the operator `op` with the frame `X` outside it is a level of the frame of a good
place. -/
def HeldGood (w : World) (A : Annotations) (X : Frame) (op : Expr) : Prop :=
  ∃ (Y : Frame) (e : Expr) (ys : List ((Thunk × Nat) × Expr)) (β : Thunk × Nat),
    GoodP w A ⟨Y, e⟩ ∧ Y.instance = X.instance ∧ Y.owner = X.owner ∧ Y.bound = ys ++ (β, op) :: X.bound

/-- **The binders of `Φ` come from `E`** (run 18): a binder at a position other than `0` is, by `E`,
an element of the list place of its operator in the frame outside it, a good place. -/
def ProvE (E : Place → Thunk → Prop) (w : World) (A : Annotations) (Φ : Frame) : Prop :=
  ∀ (k : Nat) (t : Thunk) (j : Nat) (op : Expr), Φ.bound[k]? = some ((t, j), op) → j ≠ 0 →
    ∃ l b, op.bodyOp? = some (l, b) ∧
      GoodP w A ⟨outside Φ.instance Φ.bound Φ.owner k, l⟩ ∧
      E ⟨outside Φ.instance Φ.bound Φ.owner k, l⟩ t

/-- **The binders of `Φ` come from the world**: a binder at a position other than `0` is an element of
the list place of its operator in the frame outside it, a good place. -/
def Prov (w : World) (A : Annotations) (Φ : Frame) : Prop :=
  ProvE (ElemFrom w) w A Φ

/-- **`AboveInside` for the binders that come from `E`** (run 18). -/
def AboveInsideE (E : Place → Thunk → Prop) (w : World) (A : Annotations) : Prop :=
  ∀ (κ : Place) (X : Frame) (op : Expr), GoodP w A κ → ProvE E w A κ.frame → Inside κ X op →
    HeldGood w A X op → ¬ μ w A ⟨X, op⟩ < μ w A κ

/-- **Premise shape (a place inside an operator is not above it)**, for a good place whose frame has
its binders from the world (`Prov`), and an operator that is a level of the frame of a good place.
(Run 14: restricted to `Prov` frames; without it the statement is false,
`QueryOutcomeChainAboveCex.aboveInside_false`.) -/
def AboveInside (w : World) (A : Annotations) : Prop :=
  ∀ (κ : Place) (X : Frame) (op : Expr), GoodP w A κ → Prov w A κ.frame → Inside κ X op →
    HeldGood w A X op → ¬ μ w A ⟨X, op⟩ < μ w A κ

/-- **`LevelsBelow` at the levels of a list operator** (run 18): what `noFork_of_provE` uses of a
level, whose operator is a level of the frame of a good place, so a list operator. -/
def LevelsBelowOp (w : World) (A : Annotations) (κ : Place) (Ψ : Frame) : Prop :=
  ∀ (ys : List ((Thunk × Nat) × Expr)) (β : Thunk × Nat) (op : Expr)
    (R : List ((Thunk × Nat) × Expr)), Ψ.bound = ys ++ (β, op) :: R →
    (∃ l b, op.bodyOp? = some (l, b)) →
    μ w A ⟨.mk Ψ.instance R Ψ.owner, op⟩ < μ w A κ ∨
      (Frame.mk Ψ.instance R Ψ.owner = κ.frame ∧ op = κ.expr) ∨
      LevelIn κ.frame Ψ.instance Ψ.owner ((β, op) :: R)

theorem LevelsBelow.op {κ : Place} {Ψ : Frame} (h : LevelsBelow w A κ Ψ) :
    LevelsBelowOp w A κ Ψ :=
  fun ys β op R hb _ => h ys β op R hb

/-- The operator of a level of the frame of a good place is a list operator. -/
theorem bodyOp_of_heldGood {X : Frame} {op : Expr} (h : HeldGood w A X op) :
    ∃ l b, op.bodyOp? = some (l, b) := by
  obtain ⟨Y, e, ys, ⟨t, j⟩, hg, -, -, hb⟩ := h
  have hF := goodP_frame hg
  obtain ⟨i, bs, ow⟩ := Y
  change bs = ys ++ ((t, j), op) :: X.bound at hb
  cases hF with
  | mk _ hbs =>
    have hk : bs[ys.length]? = some ((t, j), op) := by rw [hb]; simp
    cases hbs _ t j op hk with
    | zero hbo _ => exact ⟨_, _, hbo⟩
    | pos hbo _ _ => exact ⟨_, _, hbo⟩

/-! ## Lemmas on frames and lists -/

theorem outside_instance (Φ : Frame) (k : Nat) :
    (outside Φ.instance Φ.bound Φ.owner k).instance = Φ.instance := rfl

theorem outside_owner (Φ : Frame) (k : Nat) :
    (outside Φ.instance Φ.bound Φ.owner k).owner = Φ.owner := rfl

theorem outside_bound (Φ : Frame) (k : Nat) :
    (outside Φ.instance Φ.bound Φ.owner k).bound = Φ.bound.drop (k + 1) := rfl

/-- The frame outside a binder has its binders from `E`. -/
theorem prov_outside {E : Place → Thunk → Prop} {Φ : Frame} (h : ProvE E w A Φ) (k : Nat) :
    ProvE E w A (outside Φ.instance Φ.bound Φ.owner k) := by
  intro k' t j op hk hj
  rw [outside_bound, List.getElem?_drop] at hk
  obtain ⟨l, b, hb, hg, he⟩ := h _ t j op hk hj
  have e : outside (outside Φ.instance Φ.bound Φ.owner k).instance
      (outside Φ.instance Φ.bound Φ.owner k).bound
      (outside Φ.instance Φ.bound Φ.owner k).owner k' =
      outside Φ.instance Φ.bound Φ.owner (k + 1 + k') := by
    simp only [outside, Frame.instance, Frame.bound, Frame.owner, List.drop_drop]
    congr 2
  rw [e]
  exact ⟨l, b, hb, hg, he⟩

theorem sizeOf_suffix_le {α : Type} [SizeOf α] : ∀ (zs ys : List α),
    sizeOf ys ≤ sizeOf (zs ++ ys)
  | [], _ => le_rfl
  | z :: zs, ys => by
    have := sizeOf_suffix_le zs ys
    simp only [List.cons_append, List.cons.sizeOf_spec]
    omega

/-- A frame that holds a level with the binders `rest` outside it is larger than the frame of its
instance and owner with the binders `rest`. -/
theorem sizeOf_lt_of_level {G : Frame} {x : (Thunk × Nat) × Expr}
    {rest : List ((Thunk × Nat) × Expr)} (h : x :: rest <:+ G.bound) :
    sizeOf (Frame.mk G.instance rest G.owner) < sizeOf G := by
  obtain ⟨zs, hz⟩ := h
  obtain ⟨i, bs, ow⟩ := G
  simp only [Frame.instance, Frame.bound, Frame.owner] at hz ⊢
  subst hz
  have h1 := sizeOf_suffix_le zs (x :: rest)
  simp only [List.cons.sizeOf_spec] at h1
  simp only [Frame.mk.sizeOf_spec]
  omega

/-- Two suffixes of one list with the same length are equal. -/
theorem suffix_eq_of_length {α : Type} {a b c : List α} (ha : a <:+ c) (hb : b <:+ c)
    (hl : a.length = b.length) : a = b := by
  rw [List.suffix_iff_eq_drop] at ha hb
  rw [ha, hb, hl]

/-! ## `NoFork` -/

/-- **No place of a chain in a frame whose binders come from `E` forks from the frame**, given
`LevelsBelowOp` for the elements by `E` of good places and `AboveInsideE` (run 18: `noFork_of_prov`
for any `E`). -/
theorem noFork_of_provE {E : Place → Thunk → Prop}
    (h2 : ∀ κ t, GoodP w A κ → E κ t → ∀ Ψ, InT t Ψ → LevelsBelowOp w A κ Ψ)
    (h3 : AboveInsideE E w A) :
    ∀ (n : Nat) (Φ : Frame), Φ.bound.length = n → ProvE E w A Φ →
      (∃ (Y : Frame) (e : Expr) (zs : List ((Thunk × Nat) × Expr)), GoodP w A ⟨Y, e⟩ ∧
        Y.instance = Φ.instance ∧ Y.owner = Φ.owner ∧ Y.bound = zs ++ Φ.bound) → NoFork Φ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Φ hn hP hY cs hc ρ hρ hfk
  obtain ⟨hi, ho, xs, ys, rest, β, β', op, hΦ, hΨ, hne⟩ := hfk
  obtain ⟨Y, eY, zs, hgY, hYi, hYo, hYb⟩ := hY
  have hH : HeldGood w A (.mk Φ.instance rest Φ.owner) op :=
    ⟨Y, eY, zs ++ xs, β, hgY, hYi, hYo, by rw [hYb, hΦ]; simp [Frame.bound]⟩
  cases hc with
  | nil => simp at hρ
  | inst h =>
    have h1 := (chainI_desc h).1 ρ hρ
    have h2' := sizeOf_inst_lt ρ.frame
    rw [hi] at h2'
    omega
  | @bind _ b _ hb hj hct =>
    have hlt := (chainT_desc hct).1 ρ hρ
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hb
    obtain ⟨⟨t, j⟩, opk⟩ := b
    simp only at hj hlt hct
    rcases Nat.lt_trichotomy k xs.length with hkL | hkL | hkL
    · -- a binder inside the binder of `op`
      obtain ⟨l, b', hbo, hg, hel⟩ := hP k t j opk hk hj
      have hdrop : Φ.bound.drop (k + 1) = xs.drop (k + 1) ++ (β, op) :: rest := by
        rw [hΦ, List.drop_append_of_le_length (by omega)]
      have hL := h2 _ t hg hel ρ.frame ⟨cs, ρ, hct, hρ, rfl⟩ ys β' op rest hΨ
        (bodyOp_of_heldGood hH)
      rw [hi, ho] at hL
      rcases hL with hL | ⟨hL, -⟩ | ⟨G, hG, hGi, hGo, hsuf⟩
      · refine h3 ⟨outside Φ.instance Φ.bound Φ.owner k, l⟩ (.mk Φ.instance rest Φ.owner) op hg
          (prov_outside hP k) (Or.inl ⟨rfl, rfl, xs.drop (k + 1), β, ?_⟩) hH hL
        rw [outside_bound, hdrop]
        rfl
      · have h1 := congrArg Frame.bound hL
        change rest = (outside Φ.instance Φ.bound Φ.owner k).bound at h1
        rw [outside_bound, hdrop] at h1
        have := congrArg List.length h1
        simp only [List.length_append, List.length_cons] at this
        omega
      · rcases hG with rfl | ⟨cs', ρ', hc', hρ', rfl⟩
        · rw [outside_bound, hdrop] at hsuf
          have := List.head_eq_of_cons_eq
            (suffix_eq_of_length hsuf (List.suffix_append _ _) (by simp))
          exact hne (congrArg Prod.fst this).symm
        · refine ih _ ?_ _ rfl (prov_outside hP k)
            ⟨Y, eY, zs ++ Φ.bound.take (k + 1), hgY, hYi, hYo, ?_⟩ cs' hc' ρ' hρ'
            ⟨?_, ?_, xs.drop (k + 1), ?_⟩
          · rw [outside_bound, List.length_drop, ← hn]
            have : 0 < Φ.bound.length := by rw [hΦ]; simp
            omega
          · rw [outside_bound, hYb, List.append_assoc, List.take_append_drop]
          · rw [hGi]; rfl
          · rw [hGo]; rfl
          · obtain ⟨zs, hz⟩ := hsuf
            exact ⟨zs, rest, β, β', op, by rw [outside_bound, hdrop], hz.symm, hne⟩
    · -- the binder of `op` itself
      subst hkL
      have hk' : Φ.bound[xs.length]? = some ((β, op)) := by rw [hΦ]; simp
      rw [hk'] at hk
      cases hk
      obtain ⟨l, b', hbo, hg, hel⟩ := hP _ t j op hk' hj
      have hdrop : Φ.bound.drop (xs.length + 1) = rest := by rw [hΦ]; simp
      have hO : outside Φ.instance Φ.bound Φ.owner xs.length = .mk Φ.instance rest Φ.owner := by
        simp only [outside, hdrop]
      have hL := h2 _ t hg hel ρ.frame ⟨cs, ρ, hct, hρ, rfl⟩ ys β' op rest hΨ
        (bodyOp_of_heldGood hH)
      rw [hi, ho] at hL
      rcases hL with hL | ⟨-, hL⟩ | ⟨G, hG, hGi, hGo, hsuf⟩
      · exact h3 ⟨outside Φ.instance Φ.bound Φ.owner xs.length, l⟩ (.mk Φ.instance rest Φ.owner) op
          hg (prov_outside hP xs.length) (Or.inr ⟨hO, b', hbo⟩) hH hL
      · have hp : l ∈ op.parts := by rw [Expr.parts_of_bodyOp hbo]; simp
        have := Expr.sizeOf_lt_of_mem_parts hp
        have hL' : op = l := hL
        rw [hL'] at this
        exact lt_irrefl _ this
      · simp only [hO] at hG
        rcases hG with rfl | ⟨cs', ρ', hc', hρ', rfl⟩
        · have := hsuf.length_le
          simp [Frame.bound] at this
        · have h1 := (chainF_desc hc').1 ρ' hρ'
          have h2' := sizeOf_lt_of_level hsuf
          rw [hGi, hGo] at h2'
          omega
    · -- a binder outside the binder of `op`
      have hmem : ((t, j), opk) ∈ rest := by
        rw [hΦ, List.getElem?_append_right (by omega)] at hk
        obtain ⟨m, hm⟩ : ∃ m, k - xs.length = m + 1 := ⟨k - xs.length - 1, by omega⟩
        rw [hm, List.getElem?_cons_succ] at hk
        exact List.mem_of_getElem? hk
      have hmem' : ((t, j), opk) ∈ ρ.frame.bound := by rw [hΨ]; simp [hmem]
      have := sizeOf_bound_lt hmem'
      simp only at this
      omega

/-- **No place of a chain in a frame whose binders come from the world forks from the frame**,
given `ElemsBelow` at good places and `AboveInside`. -/
theorem noFork_of_prov (h2 : ∀ κ, GoodP w A κ → ElemsBelow w A κ) (h3 : AboveInside w A) :
    ∀ (n : Nat) (Φ : Frame), Φ.bound.length = n → Prov w A Φ →
      (∃ (Y : Frame) (e : Expr) (zs : List ((Thunk × Nat) × Expr)), GoodP w A ⟨Y, e⟩ ∧
        Y.instance = Φ.instance ∧ Y.owner = Φ.owner ∧ Y.bound = zs ++ Φ.bound) → NoFork Φ :=
  noFork_of_provE (E := ElemFrom w) (fun κ t hg ht Ψ hΨ => (h2 κ hg t ht Ψ hΨ).op) h3

/-! ## `ChainNoFork` from the binders of the chain frames -/

/-- `ChainsHold` is monotone in its property. -/
theorem ChainsHold.imp {Q₁ Q₂ : List Place → Prop} {M : Memo} {π : Place}
    (hQ : ∀ cs, Q₁ cs → Q₂ cs) (h : ChainsHold Q₁ M π) : ChainsHold Q₂ M π := by
  obtain ⟨Φ, e⟩ := π
  cases e with
  | self => exact fun cs hc => hQ _ (h cs hc)
  | binder k => exact fun v hv cs hc => hQ _ (h v hv cs hc)
  | given l fb => exact fun v hv cs hc => hQ _ (h v hv cs hc)
  | apply f k args => exact fun a ha cs hc => hQ _ (h a ha cs hc)
  | list es ty => exact fun x hx cs hc => hQ _ (h x hx cs hc)
  | map l b => exact fun v ts hm hv j t ht cs hc => hQ _ (h v ts hm hv j t ht cs hc)
  | _ => trivial

end OutcomeChain

namespace OutcomeReach

open OutcomeChain QueryDepthW.Family QueryDepthW.Rank Demand

variable {w : World} {A : Annotations}

/-- **Premise (the binders of the chain frames come from the world)**: at a reached place, for a
step of its rule over outcomes of the world, every place of a chain in what the rule takes from its
frame or makes is in a frame whose binders come from the world (`Prov`). -/
def ChainProv (w : World) (A : Annotations) : Prop :=
  ∀ (π : Place) (M : Memo) (rs : List Place) (o : Outcome), Reached w A π → ¬ π.IsElement →
    (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) →
    Step w.ctx M π rs o → Valid w M rs →
    ChainsHold (fun cs => ∀ ρ ∈ cs, Prov w A ρ.frame) M π

/-! ## `ChainProv` from where the binders of reached frames and of elements come from -/

/-- A frame and every frame of a place of a chain in it have their binders from the world. -/
def ProvIn (w : World) (A : Annotations) (Φ : Frame) : Prop :=
  Prov w A Φ ∧ ∀ Ψ, InF Φ Ψ → Prov w A Ψ

/-- **Premise (the binders of the reached frames come from the world).** -/
def ReachedProv (w : World) (A : Annotations) : Prop :=
  ∀ π, Reached w A π → ProvIn w A π.frame

/-- **Premise (the binders of the frames in an element come from the world)**: every frame of a place
of a chain in an element of a good place, in a frame whose binders and those of the frames in it come
from the world, has its binders from the world. -/
def ElemProv (w : World) (A : Annotations) : Prop :=
  ∀ (κ : Place) (t : Thunk), GoodP w A κ → ProvIn w A κ.frame → ElemFrom w κ t →
    ∀ Ψ, InT t Ψ → Prov w A Ψ

/-- The frame of `map` at an element of its list, an element of an outcome of its list place, has its
binders from the world. -/
theorem prov_extend {Φ : Frame} {l b : Expr} {t : Thunk} {j : Nat} (hP : Prov w A Φ)
    (hg : GoodP w A ⟨Φ, l⟩) (he : ElemFrom w ⟨Φ, l⟩ t) :
    Prov w A (Φ.extend (.map l b) t (j + 1)) := by
  intro k t' j' op hk hj
  cases k with
  | zero =>
    simp only [Frame.extend, Frame.bound, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hk
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
    have e : outside (Φ.extend (.map l b) t (j + 1)).instance (Φ.extend (.map l b) t (j + 1)).bound
        (Φ.extend (.map l b) t (j + 1)).owner 0 = Φ := by
      cases Φ; rfl
    rw [e]
    exact ⟨l, b, rfl, hg, he⟩
  | succ k =>
    simp only [Frame.extend, Frame.bound, List.getElem?_cons_succ] at hk
    obtain ⟨l', b', hb, hg', he'⟩ := hP k t' j' op hk hj
    have e : outside (Φ.extend (.map l b) t (j + 1)).instance (Φ.extend (.map l b) t (j + 1)).bound
        (Φ.extend (.map l b) t (j + 1)).owner (k + 1) = outside Φ.instance Φ.bound Φ.owner k := by
      simp [outside, Frame.extend, Frame.instance, Frame.bound, Frame.owner]
    rw [e]
    exact ⟨l', b', hb, hg', he'⟩

/-- **The binders of the chain frames come from the world**, from `ReachedProv` and `ElemProv`. -/
theorem chainProv_of (hR : ReachedProv w A) (hE : ElemProv w A) : ChainProv w A := by
  intro π M rs o hπ hel hch hs hv
  have hg := reached_good hπ
  have hP := hR π hπ
  obtain ⟨L, H⟩ := RankPrefix.reached_hyp hπ
  have hrd := (QueryDepthW.Rank.stepR H hs hg (RankPrefix.rkMemo_of H hv)).1
  have hF := goodP_frame hg
  obtain ⟨Φ, e⟩ := π
  have hpend : ∀ (x : Expr) cs, ChainT (.pending x Φ) cs → ∀ ρ ∈ cs, Prov w A ρ.frame := by
    intro x cs hc ρ hρ
    cases hc with
    | pending h =>
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact hP.1
      · exact hP.2 _ ⟨_, ρ, h, hρ, rfl⟩
  cases e with
  | self => exact fun cs hc ρ hρ => hP.2 _ ⟨cs, ρ, .inst hc, hρ, rfl⟩
  | binder k =>
    intro v hv cs hc ρ hρ
    simp only [Frame.binders, List.getElem?_map, Option.map_eq_some_iff] at hv
    obtain ⟨⟨⟨t, j⟩, op⟩, hk, ht⟩ := hv
    simp only at ht
    subst ht
    by_cases hj : j = 0
    · subst hj
      obtain ⟨i, bs, ow⟩ := Φ
      cases hF with
      | mk hi hb =>
        have hB := hb k _ 0 op hk
        cases hB with
        | pos _ hj' _ => exact absurd rfl hj'
    · exact hP.2 _ ⟨cs, ρ, .bind (List.mem_of_getElem? hk) hj (.ready hc), hρ, rfl⟩
  | given l fb =>
    intro v hv cs hc
    obtain ⟨e', Ψ, he, -⟩ := RKP.goodI_arg (goodF_inst hF) hv
    cases he
  | apply f n args => exact fun a _ cs hc => hpend _ cs hc
  | list es ty => exact fun x _ cs hc => hpend _ cs hc
  | map l b =>
    intro v ts hm hvl j t ht cs hc ρ hρ
    have hl : (⟨Φ, l⟩ : Place) ∈ rs := by cases hs <;> simp
    have hgl := (hrd ⟨Φ, l⟩ hl).1
    have hel : ElemFrom w ⟨Φ, l⟩ t :=
      .list (hv _ hl _ hm) hvl (List.mem_of_getElem? ht)
    cases hc with
    | pending h =>
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact prov_extend hP.1 hgl hel
      · cases h with
        | nil => simp at hρ
        | inst h' => exact hP.2 _ ⟨_, ρ, .inst h', hρ, rfl⟩
        | @bind _ bb _ hbb hj' h' =>
          simp only [Frame.extend, Frame.bound, List.mem_cons] at hbb
          rcases hbb with rfl | hbb
          · exact hE _ t hgl hP hel _ ⟨_, ρ, h', hρ, rfl⟩
          · exact hP.2 _ ⟨_, ρ, .bind hbb hj' h', hρ, rfl⟩
  | _ => trivial

/-- **Part 2 of `ChainSlots` from the binders of the chain frames**, `ElemsBelow` at good places and
`AboveInside`. -/
theorem chainNoFork_of (hP : ChainProv w A) (h2 : ∀ κ, GoodP w A κ → ElemsBelow w A κ)
    (h3 : AboveInside w A) : ChainNoFork w A := by
  intro π M rs o hπ hel hch hs hv
  have hg := reached_good hπ
  obtain ⟨L, H⟩ := RankPrefix.reached_hyp hπ
  have hO := (QueryDepthW.Rank.stepR H hs hg (RankPrefix.rkMemo_of H hv)).2
  exact ((hP π M rs o hπ hel hch hs hv).and (chainsHold_good_of hg hO hs)).imp
    fun _ hc ρ hρ => noFork_of_prov h2 h3 _ ρ.frame rfl (hc.1 ρ hρ)
      ⟨ρ.frame, ρ.expr, [], hc.2 ρ hρ, rfl, rfl, rfl⟩

end OutcomeReach

end Lemma.Ir
