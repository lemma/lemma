module

public import Specification.Ir.QueryWorld

/-! Part OE of goal 5, run 1: **a good place of a world may have no outcome.**

The abstract counterpart of theorem 2 asked for "every good place of the world of a query has an
outcome" (`∃ o, MayOut w π o` for every `GoodP w A π`). It is false. A good instance (`GoodI`) only
asks that each argument be pending at a good place of a lower rank than the member it binds
(`GoodA`); it does not ask that the instance be one that a request makes. So a definition `d` with a
member `l` whose expression is a `given` and a member `k` of a lower rank whose expression is a
number has good instances `deep n` that nest `n` deep: the argument `l` of `deep (n + 1)` is the
number of `k` in the frame of `deep n`. A place of `deep n` whose rule gives a value that holds its
instance (`self`) or a thunk in its frame (a non-empty `list`) then has, once `n` exceeds
`World.depthLimit`, no outcome: `AStep.step` needs the outcome within `World.depthLimit`
(`hd`), and no other rule of `MayOut` gives an outcome to such a place.

The statements hold in every world, so in the widening and the accepting world of every setup
whose program has such a definition (`good_without_outcome_self`, `good_without_outcome_list`). -/

@[expose] public section

namespace Lemma.Ir.QueryOutcomeCex

open Classical

/-- The instance of `d` at the path `[]` that nests `n` deep: none binds nothing, and the one after
binds the member `l` to the expression `e` in the frame of the member `k` of the one before. -/
def deep (d k l : Nat) (e : Expr) : Nat → Instance
  | 0 => .mk d [] []
  | n + 1 => .mk d [] [(l, .pending e ((deep d k l e n).frame k))]

theorem deep_definition (d k l : Nat) (e : Expr) (n : Nat) : (deep d k l e n).definition = d := by
  cases n <;> rfl

/-- `deep n` nests no less than `n` deep. -/
theorem deep_depth (d k l : Nat) (e : Expr) :
    ∀ (n m : Nat), Instance.DepthLE m (deep d k l e n) → n ≤ m
  | 0, _, _ => Nat.zero_le _
  | n + 1, m, h => by
    cases h with
    | mk h =>
      have ht := h _ List.mem_cons_self
      cases ht with
      | pending hf =>
        cases hf with
        | mk hi _ => exact Nat.succ_le_succ (deep_depth d k l e n _ hi)

/-! ## No outcome -/

/-- A place whose expression is `self`, in a frame whose instance nests deeper than the limit of
the world, has no outcome. -/
theorem none_of_self {w : World} :
    ∀ {π : Place} {o : Outcome}, MayOut w π o → π.expr = .self →
      (∀ m, Instance.DepthLE m π.frame.instance → w.depthLimit < m) → False
  | ⟨_, _⟩, _, .step ha _, he, hd => by
    simp only at he
    subst he
    cases ha with
    | step hs _ _ hdd =>
      cases hs
      cases hdd with
      | inst hi => exact Nat.lt_irrefl _ (hd _ hi)
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  | _, _, .free h₁ _ _, he, hd => none_of_self h₁ he hd
  | _, _, .split h₁ _ _ _, he, hd => none_of_self h₁ he hd
  | _, _, .opened .., he, _ => by simp at he
  | _, _, .unknown hu _, he, _ => by
    obtain ⟨k, hk, -⟩ := hu
    rw [he] at hk
    cases hk
  | _, _, .element .., he, _ => by simp at he
  | _, _, .pick hx .., he, _ => by simp only at he; subst he; simp [Expr.picksFrom?] at hx
  | _, _, .pickFree hx .., he, _ => by simp only at he; subst he; simp [Expr.picksFrom?] at hx
  | _, _, .product .., he, _ => by simp at he
  | _, _, .changing hb .., he, _ => by simp only at he; subst he; simp [Expr.bodyOp?] at hb

/-- A place whose expression is a non-empty list, in a frame whose instance nests deeper than the
limit of the world, has no outcome. -/
theorem none_of_list {w : World} {e : Expr} {es : List Expr} {ty : Elem} :
    ∀ {π : Place} {o : Outcome}, MayOut w π o → π.expr = .list (e :: es) ty →
      (∀ m, Instance.DepthLE m π.frame.instance → w.depthLimit < m) → False
  | ⟨_, _⟩, _, .step ha _, he, hd => by
    simp only at he
    subst he
    cases ha with
    | step hs _ _ hdd =>
      cases hs
      generalize hn : w.depthLimit = n at hdd hd
      cases hdd with
      | list h =>
        have ht := h _ List.mem_cons_self
        cases ht with
        | pending hf =>
          cases hf with
          | mk hi _ =>
            have := hd _ hi
            omega
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  | _, _, .free h₁ _ _, he, hd => none_of_list h₁ he hd
  | _, _, .split h₁ _ _ _, he, hd => none_of_list h₁ he hd
  | _, _, .opened .., he, _ => by simp at he
  | _, _, .unknown hu _, he, _ => by
    obtain ⟨k, hk, -⟩ := hu
    rw [he] at hk
    cases hk
  | _, _, .element .., he, _ => by simp at he
  | _, _, .pick hx .., he, _ => by simp only at he; subst he; simp [Expr.picksFrom?] at hx
  | _, _, .pickFree hx .., he, _ => by simp only at he; subst he; simp [Expr.picksFrom?] at hx
  | _, _, .product .., he, _ => by simp at he
  | _, _, .changing hb .., he, _ => by simp only at he; subst he; simp [Expr.bodyOp?] at hb

/-! ## The places are good -/

section Good

variable {w : World} {A : Annotations} {d : Nat} {D : Definition} {mk ml : MemberDecl}
  (hD : w.ctx.prog.definitions[d]? = some D) (hk : mk ∈ D.members)
  (hml : D.member ml.label = some ml) (hg : ml.expr.IsGiven)
  (hek : ∀ a b, mk.expr ≠ .sizeOf a b)
  (hty : Typed w.ctx.prog ⟨d, []⟩ mk.expr ml.ty) (hseq : ¬ ml.ty.IsSeq)
  (hrow : ∀ D', ml.ty ≠ .elem (.row D') ∧ ml.ty ≠ .list (.row D'))
  (hrank : (A.member d mk.label).rank < (A.member d ml.label).rank)

include hD hk hml hg hty hseq hrow in
/-- `deep n` is well typed in the world. -/
theorem deep_instTy :
    ∀ n, InstTyW w.ctx.prog A (deep d mk.label ml.label mk.expr n)
  | 0 => .mk (fun _ h => by simp at h) (fun _ h => by simp at h)
  | n + 1 => by
    refine .mk (fun a ha => ?_) (fun a ha D' m' hD' hm' => ?_)
    · simp only [List.mem_singleton] at ha
      subst ha
      exact ⟨D, ml, hD, hml, hg⟩
    · simp only [List.mem_singleton] at ha
      subst ha
      rw [hD] at hD'
      cases hD'
      rw [hml] at hm'
      cases hm'
      have hf : FrameTyW w.ctx.prog A ((deep d mk.label ml.label mk.expr n).frame mk.label)
          ⟨d, []⟩ [] :=
        .mk (fun _ h => by simp at h) (deep_instTy n) (deep_definition _ _ _ _ _) rfl rfl
          (fun _ h => by simp [Instance.frame, Frame.bound] at h)
          (fun _ h => by simp [Instance.frame, Frame.bound] at h)
      exact .pending hf (Occ.member hD hk) hty (fun h => absurd h hseq)
        ⟨Ty.Sub.refl _, fun ⟨D', h⟩ => by rcases h with h | h <;> exact absurd h (by
          first | exact (hrow D').1 | exact (hrow D').2)⟩

include hD hk hml hg hty hseq hrow in
/-- The frame of a member of `deep n` is well typed in the world. -/
theorem deep_frameTy (n : Nat) (lb : Nat) :
    FrameTyW w.ctx.prog A ((deep d mk.label ml.label mk.expr n).frame lb) ⟨d, []⟩ [] :=
  .mk (fun _ h => by simp at h) (deep_instTy hD hk hml hg hty hseq hrow n)
    (deep_definition _ _ _ _ _) rfl rfl
    (fun _ h => by simp [Instance.frame, Frame.bound] at h)
    (fun _ h => by simp [Instance.frame, Frame.bound] at h)

include hD hk hml hg hty hseq hrow in
/-- A member of `d` whose expression is no size is tied in the frame of its own label in
`deep n`, at the rank and the layer of the member. -/
theorem deep_tied (n : Nat) {mx : MemberDecl} (hx : mx ∈ D.members)
    (hs : ∀ a b, mx.expr ≠ .sizeOf a b) :
    TiedW w A ⟨(deep d mk.label ml.label mk.expr n).frame mx.label, mx.expr⟩
      (A.member d mx.label).rank (A.member d mx.label).layer := by
  refine ⟨d, ⟨d, []⟩, [], [], A.member d mx.label, (deep_definition _ _ _ _ _).symm, ?_,
    deep_frameTy hD hk hml hg hty hseq hrow n mx.label, ?_⟩
  · exact OccR.member hD hx
  · show (match mx.expr with
      | .sizeOf m u => _ = A.unitRank _ m u ∧ _ = 0
      | _ => _ = _ ∧ _ = _)
    split
    · next m u h => exact absurd h (hs m u)
    · exact ⟨rfl, rfl⟩

include hD hk hml hg hek hty hseq hrow hrank in
/-- `deep n` is a good instance. -/
theorem deep_good : ∀ n, GoodI w A (deep d mk.label ml.label mk.expr n)
  | 0 => .mk (by simp [Key.rows, Key.rowsRev]) (fun _ h => by simp at h)
  | n + 1 => by
    refine .mk (by simp [Key.rows, Key.rowsRev]) (fun a ha => ?_)
    simp only [List.mem_singleton] at ha
    subst ha
    have hs := hek
    refine .mk (.mk ⟨_, _, deep_tied hD hk hml hg hty hseq hrow n hk hs⟩
      (.mk (deep_good n) (fun _ _ _ _ h => by simp at h))) ?_
    exact Nat.lt_of_le_of_lt (Nat.sInf_le ⟨_, deep_tied hD hk hml hg hty hseq hrow n hk hs⟩)
      hrank

include hD hk hml hg hek hty hseq hrow hrank in
/-- A member of `d` whose expression is no size is a good place in the frame of its own label in
`deep n`. -/
theorem deep_goodP (n : Nat) {mx : MemberDecl} (hx : mx ∈ D.members)
    (hs : ∀ a b, mx.expr ≠ .sizeOf a b) :
    GoodP w A ⟨(deep d mk.label ml.label mk.expr n).frame mx.label, mx.expr⟩ :=
  .mk ⟨_, _, deep_tied hD hk hml hg hty hseq hrow n hx hs⟩
    (.mk (deep_good hD hk hml hg hek hty hseq hrow hrank n) (fun _ _ _ _ h => by simp at h))

include hD hk hml hg hek hty hseq hrow hrank in
/-- **A good place with no outcome (`self`).** In every world whose program has a definition with
a `given` member `ml`, a member `mk` of a lower rank whose expression is a number of the type of
`ml`, and a member whose expression is `self`, the `self` of `deep (depthLimit + 1)` is a good
place with no outcome. -/
theorem good_without_outcome_self {ms : MemberDecl} (hm : ms ∈ D.members) (hx : ms.expr = .self) :
    ∃ π, GoodP w A π ∧ ∀ o, ¬ MayOut w π o := by
  refine ⟨⟨(deep d mk.label ml.label mk.expr (w.depthLimit + 1)).frame ms.label, ms.expr⟩,
    deep_goodP hD hk hml hg hek hty hseq hrow hrank _ hm (fun a b h => by rw [hx] at h; cases h),
    fun o h => ?_⟩
  exact none_of_self h hx (fun m hi => deep_depth _ _ _ _ _ _ hi)

include hD hk hml hg hek hty hseq hrow hrank in
/-- **A good place with no outcome (`list`).** As `good_without_outcome_self`, with a member whose
expression is a non-empty list. -/
theorem good_without_outcome_list {ms : MemberDecl} {e : Expr} {es : List Expr} {ty : Elem}
    (hm : ms ∈ D.members) (hx : ms.expr = .list (e :: es) ty) :
    ∃ π, GoodP w A π ∧ ∀ o, ¬ MayOut w π o := by
  refine ⟨⟨(deep d mk.label ml.label mk.expr (w.depthLimit + 1)).frame ms.label, ms.expr⟩,
    deep_goodP hD hk hml hg hek hty hseq hrow hrank _ hm (fun a b h => by rw [hx] at h; cases h),
    fun o h => ?_⟩
  exact none_of_list h hx (fun m hi => deep_depth _ _ _ _ _ _ hi)

end Good

/-! ## The rank from the program -/

/-- In a ranked program, a member `ml` whose expression is a `given` with the fallback `name` of the
member `mk` has a higher rank than `mk`. -/
theorem rank_of_fallback {P : Program} {A : Annotations} {d : Nat} {D : Definition}
    {mk ml : MemberDecl} (hR : RankedProgram P A) (hD : P.definitions[d]? = some D)
    (hl : ml ∈ D.members) (hgl : ml.expr = .given ml.label (some (.name mk.label))) :
    (A.member d mk.label).rank < (A.member d ml.label).rank := by
  have hr := (hR d D hD).1 (ml.expr, A.member d ml.label) (by
    simp only [Definition.roots, Definition.rootsOf, List.map_append, List.map_map,
      List.mem_append, List.mem_map, Function.comp]
    exact Or.inl ⟨ml, hl, rfl⟩)
  simp only [hgl] at hr
  cases hr with
  | plain hp => exact absurd hp (by simp [Expr.Plain])
  | given _ hlen hfb hfr =>
    obtain ⟨pa, hpa⟩ : ∃ pa, (A.member d ml.label).parts = [pa] := by
      match h : (A.member d ml.label).parts, hlen with
      | [pa], _ => exact ⟨pa, rfl⟩
    rw [hpa] at hfb hfr
    have hlt := hfb (.name mk.label, pa) (by simp)
    have hn := hfr (.name mk.label, pa) (by simp)
    cases hn with
    | plain hp => exact absurd hp (by simp [Expr.Plain])
    | name _ hb =>
      rcases hb with hb | ⟨hb, -⟩
      · exact Nat.lt_trans hb hlt
      · exact hb ▸ hlt
    | body ho => simp [Expr.bodyOp?] at ho
    | keyed hx => rcases hx with h | h <;> cases h
  | body ho => simp [Expr.bodyOp?] at ho
  | keyed hx => rcases hx with h | h <;> cases h

/-! ## In the world of a query -/

/-- **(a) is false in the world of a query.** In the widening or the accepting world of a setup
(`QWorld w A` of `Proofs/Query/RustAStepSpec.lean`, unfolded), when the program has a definition
`d` with a member `ml` whose expression is a `given` of a scalar type with the fallback `name` of a
member `mk`, whose expression is no size and has that type, and a member whose expression is
`self`, some good place has no outcome. -/
theorem qWorld_good_without_outcome {w : World} {A : Annotations}
    (hW : ∃ (c : Ctx) (L : Limits), Setup c A L ∧ (w = c.widening A L ∨ w = c.accepting A L))
    {d : Nat} {D : Definition} {mk ml ms : MemberDecl}
    (hD : w.ctx.prog.definitions[d]? = some D) (hk : mk ∈ D.members) (hl : ml ∈ D.members)
    (hml : D.member ml.label = some ml) (hgl : ml.expr = .given ml.label (some (.name mk.label)))
    (hek : ∀ a b, mk.expr ≠ .sizeOf a b)
    (hty : Typed w.ctx.prog ⟨d, []⟩ mk.expr ml.ty) (hseq : ¬ ml.ty.IsSeq)
    (hrow : ∀ D', ml.ty ≠ .elem (.row D') ∧ ml.ty ≠ .list (.row D'))
    (hm : ms ∈ D.members) (hx : ms.expr = .self) :
    ∃ π, GoodP w A π ∧ ∀ o, ¬ MayOut w π o := by
  have hR : RankedProgram w.ctx.prog A := by
    obtain ⟨c, L, hS, rfl | rfl⟩ := hW
    · exact hS.planned.haccepted.hranked
    · exact hS.planned.haccepted.hranked
  exact good_without_outcome_self hD hk hml (by rw [hgl]; trivial) hek hty hseq hrow
    (rank_of_fallback hR hD hl hgl) hm hx

end Lemma.Ir.QueryOutcomeCex
