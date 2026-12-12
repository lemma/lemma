module

public import Proofs.QueryOutcomeChainPin

/-! Part OE of goal 5, run 24a: **`ChainF2` is false** in a ranked program (Lean-checked: the ranking
`rankedProgram_PX`, the shape `shaped_PX`, the typing of the members `es`, `m` and `r`, and that
`ChainF2` fails in every world in which the place `πX` is reached, `not_chainF2_of_reached`).

Run 23 refuted run 22's program: an argument of an application in the body of a list operator `op`
is below `op`, so it cannot read `op`. It can read `self`, whose rank is free, and the instance it
makes can read `op` through it by a projection, whose rank only has to be above `op`. The program
(labels in brackets):

- the root (definition `0`): `xs` [0] `:= [3, 5]`, `es` [1] `:= map(xs, x => E(a := self))`;
- `E` (definition `1`): `a` [0] `given` (an instance of the root), `m` [1] `:= a.es`,
  `u` [2] `:= [v]`, `v` [3] `:= 1`, `r` [4] `:= map(first(m).u, z => G(c := z))`;
- `G` (definition `2`): `c` [0] `given`.

`es` makes `K₁ = E` at the path `[app 0, pos 1]` and `K₂ = E` at `[app 0, pos 2]`, each with the
argument `self` pending in its frame of `es`. In `K₂`, `m` is the list of `es`, `first(m)` is `K₁`,
and `first(m).u` is the list `[v]` of `K₁`, whose element is pending in the frame of `u` of `K₁`. The
body of `r` in `K₂` at the position `1` is the place `πX = ⟨Ψ, G(c := z)⟩`, `Ψ` the frame of `r` of
`K₂` with the binder bound to that element (`ΨX`). Its step (`Step.apply`, no read) takes the
argument `z` pending in `Ψ`, and the chain in it is `[⟨Ψ, z⟩, ⟨K₁.frame u, v⟩]`: through the binder at
the position `1` of `Ψ` into the frame of `u` of `K₁`. The instances of the two places are `K₂` and
`K₁`: their paths branch after `[app 0]` at `[2]` and `[1]`, of one length (`not_f2`), so
`ChainF2` fails at `πX` (`not_chainF2_of_reached`).

The ranks (`AX`): `xs` 1, `es` 5 (the body `E(a := self)` 3, `self` 1); `a` 2 (above `self`, as
`Ranked.apply` asks), `m` 7 (above `es`), `v` 0, `u` 2, `r` 12 (its list `first(m).u` 10, the body 11,
its binder 10); `c` 11 (above the binder). No rank of `E` is ordered against `es` but `m`, which is
above it: reading `es` from inside an instance that `es` makes needs no cycle.

Not checked in Lean: the rest of `Setup` (the scopes, the lengths and totals of the annotations, the
limits) and `Reached w AX πX`. Why `πX` is reached (math): with no request, every place of the request
(`Placed`) has an entry in the answer of `total` (`TotalLaw`), and `πX` is one: `es` is a root place,
its elements `⟨Φⱼ, E(a := self)⟩` are placed (`Placed.list`), their values `K₁`, `K₂` place the
members of `E` (`Placed.inst`), and the body of `r` of `K₂` at the first element of its list is
placed (`MayRead.element`), the list being `first(m).u` as above (`given` bound to `self` in `Φ₂`
gives the root instance, its member `es` the list of the two elements, `first` forces the element at
the position `1` to `K₁`, and its member `u` is `[v]` in the frame of `u` of `K₁`). -/

@[expose] public section

namespace Lemma.Ir

namespace OutcomeChain

namespace F2SelfCex

/-! ## The program -/

def appE : Expr := .apply 1 0 [(0, .self)]
def esExpr : Expr := .map (.name 0) appE

def mXs : MemberDecl := ⟨0, .list .number, 0, .list [.number 3, .number 5] .number⟩
def mEs : MemberDecl := ⟨1, .list (.inst {1}), 1, esExpr⟩

def mExpr : Expr := .project (.name 0) 1 {0} (.list (.inst {1}))
def firstM : Expr := .first (.name 1)
def opnd : Expr := .project firstM 2 {1} (.list .number)
def appG : Expr := .apply 2 0 [(0, .binder 0)]
def rExpr : Expr := .map opnd appG

def mA : MemberDecl := ⟨0, .elem (.inst {0}), 0, .given 0 none⟩
def mM : MemberDecl := ⟨1, .list (.inst {1}), 1, mExpr⟩
def mU : MemberDecl := ⟨2, .list .number, 2, .list [.name 3] .number⟩
def mV : MemberDecl := ⟨3, .elem .number, 3, .number 1⟩
def mR : MemberDecl := ⟨4, .list (.inst {2}), 4, rExpr⟩

def mC : MemberDecl := ⟨0, .elem .number, 0, .given 0 none⟩

def D0 : Definition := ⟨[mXs, mEs], [], []⟩
def D1 : Definition := ⟨[mA, mM, mU, mV, mR], [], []⟩
def D2 : Definition := ⟨[mC], [], []⟩

def PX : Program := ⟨[D0, D1, D2], [], 0⟩

/-! ## The annotations -/

def leaf (r : Nat) : Ann := .node r 0 0 0 []

def annXs : Ann := .node 1 0 0 0 [leaf 0, leaf 0]
def annAppE : Ann := .node 3 0 0 0 [leaf 1]
def annEs : Ann := .node 5 0 0 0 [leaf 2, annAppE]

def annM : Ann := .node 7 0 0 0 [leaf 3]
def annU : Ann := .node 2 0 0 0 [leaf 1]
def annFirst : Ann := .node 9 0 0 0 [leaf 8]
def annOpnd : Ann := .node 10 0 0 0 [annFirst]
def annAppG : Ann := .node 11 0 0 0 [leaf 10]
def annR : Ann := .node 12 0 0 0 [annOpnd, annAppG]

def memberAnn : Nat → Nat → Ann
  | 0, 0 => annXs
  | 0, 1 => annEs
  | 1, 0 => leaf 2
  | 1, 1 => annM
  | 1, 2 => annU
  | 1, 3 => leaf 0
  | 1, 4 => annR
  | 2, 0 => leaf 11
  | _, _ => default

def AX : Annotations := ⟨memberAnn, fun _ _ _ => default, fun _ _ _ => 0⟩

/-! ## Typing -/

theorem typed_nameXs : Typed PX ⟨0, []⟩ (.name 0) (.list .number) :=
  .name (by simp [Program.memberTy, PX, D0, Definition.member, mXs]) (by simp [Ty.WF, Elem.WF])

theorem typed_appE : Typed PX ⟨0, [.elem .number]⟩ appE (.elem (.inst {1})) := by
  refine .apply ?_ ?_ (by simp [Ty.WF, Elem.WF, PX])
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact ⟨⟨.elem (.inst {0}), by simp [Program.memberTy, PX, D1, Definition.member, mA]⟩,
      by simp [PX, D1, Definition.member, mA]; exact trivial⟩
  · intro a ha T hT
    simp only [List.mem_singleton] at ha
    subst ha
    simp [Program.memberTy, PX, D1, Definition.member, mA] at hT
    subst hT
    exact .self (by simp [Ty.WF, Elem.WF, PX])

theorem typed_es : Typed PX ⟨0, []⟩ esExpr (.list (.inst {1})) :=
  .map typed_nameXs typed_appE

theorem typed_nameM : Typed PX ⟨1, []⟩ (.name 1) (.list (.inst {1})) :=
  .name (by simp [Program.memberTy, PX, D1, Definition.member, mA, mM]) (by simp [Ty.WF, Elem.WF, PX])

theorem typed_opnd : Typed PX ⟨1, []⟩ opnd (.list .number) := by
  refine .project (.first typed_nameM) ?_ (by simp [Ty.WF, Elem.WF])
  intro d hd
  simp only [Finset.mem_singleton] at hd
  subst hd
  exact ⟨.list .number, by simp [Program.memberTy, PX, D1, Definition.member, mA, mM, mU],
    .refl _⟩

theorem typed_appG : Typed PX ⟨1, [.elem .number]⟩ appG (.elem (.inst {2})) := by
  refine .apply ?_ ?_ (by simp [Ty.WF, Elem.WF, PX])
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact ⟨⟨.elem .number, by simp [Program.memberTy, PX, D2, Definition.member, mC]⟩,
      by simp [PX, D2, Definition.member, mC]; exact trivial⟩
  · intro a ha T hT
    simp only [List.mem_singleton] at ha
    subst ha
    simp [Program.memberTy, PX, D2, Definition.member, mC] at hT
    subst hT
    exact .binder rfl

theorem typed_r : Typed PX ⟨1, []⟩ rExpr (.list (.inst {2})) :=
  .map typed_opnd typed_appG

theorem typed_m : Typed PX ⟨1, []⟩ mExpr (.list (.inst {1})) := by
  refine .project (.name (by simp [Program.memberTy, PX, D1, Definition.member, mA])
    (by simp [Ty.WF, Elem.WF, PX])) ?_ (by simp [Ty.WF, Elem.WF, PX])
  intro d hd
  simp only [Finset.mem_singleton] at hd
  subst hd
  exact ⟨.list (.inst {1}), by simp [Program.memberTy, PX, D0, Definition.member, mXs, mEs],
    .refl _⟩

/-! ## The ranking -/

theorem ranked_es : Ranked PX AX ⟨0, []⟩ [] esExpr annEs := by
  refine .body rfl rfl (Or.inl (by decide)) (Or.inl (by decide))
    (.name rfl (Or.inl (by decide))) typed_nameXs typed_appE ?_
  refine .apply rfl ?_ ?_ ?_
  · intro p hp
    simp [annAppE, Ann.parts] at hp
    subst hp
    exact Or.inl (by decide)
  · intro p hp
    simp [annAppE, Ann.parts] at hp
    subst hp
    exact .plain (by simp [Expr.Plain]) rfl (by simp [Expr.parts, leaf, Ann.parts])
      (by simp [Expr.parts, leaf, Ann.parts])
  · intro p hp
    simp [annAppE, Ann.parts] at hp
    subst hp
    decide

theorem ranked_m : Ranked PX AX ⟨1, []⟩ [] mExpr annM := by
  refine .project rfl (Or.inl (by decide)) (.name rfl (Or.inl (by decide))) ?_
  intro d hd
  simp only [Finset.mem_singleton] at hd
  subst hd
  exact Or.inl (by decide)

theorem ranked_opnd : Ranked PX AX ⟨1, []⟩ [] opnd annOpnd := by
  refine .project rfl (Or.inl (by decide)) ?_ ?_
  · refine .plain (by simp [firstM, Expr.Plain]) rfl ?_ ?_
    · intro p hp
      simp [firstM, Expr.parts, annFirst, Ann.parts] at hp
      subst hp
      exact Or.inl (by decide)
    · intro p hp
      simp [firstM, Expr.parts, annFirst, Ann.parts] at hp
      subst hp
      exact .name rfl (Or.inl (by decide))
  · intro d hd
    simp only [Finset.mem_singleton] at hd
    subst hd
    exact Or.inl (by decide)

theorem ranked_appG : Ranked PX AX ⟨1, [.elem .number]⟩ [(10, 0)] appG annAppG := by
  refine .apply rfl ?_ ?_ ?_
  · intro p hp
    simp [annAppG, Ann.parts] at hp
    subst hp
    exact Or.inl (by decide)
  · intro p hp
    simp [annAppG, Ann.parts] at hp
    subst hp
    refine .binder rfl ?_
    intro r hr
    simp at hr
    subst hr
    decide
  · intro p hp
    simp [annAppG, Ann.parts] at hp
    subst hp
    decide

theorem ranked_r : Ranked PX AX ⟨1, []⟩ [] rExpr annR :=
  .body rfl rfl (Or.inl (by decide)) (Or.inl (by decide)) ranked_opnd typed_opnd typed_appG
    ranked_appG

theorem roots_D0 : D0.roots AX 0 = [(mXs.expr, annXs), (esExpr, annEs)] := rfl

theorem roots_D1 : D1.roots AX 1 =
    [(mA.expr, leaf 2), (mExpr, annM), (mU.expr, annU), (mV.expr, leaf 0), (rExpr, annR)] := rfl

theorem roots_D2 : D2.roots AX 2 = [(mC.expr, leaf 11)] := rfl

theorem ranked_given (d l : Nat) (T : Ty) (hT : PX.memberTy d l = some T) (r : Nat) :
    Ranked PX AX ⟨d, []⟩ [] (.given l none) (leaf r) :=
  .given hT rfl (by simp) (by simp)

/-- **`AX` ranks `PX`.** -/
theorem rankedProgram_PX : RankedProgram PX AX := by
  intro d D hD
  match d, hD with
  | 0, hD =>
    simp only [PX, List.getElem?_cons_zero, Option.some.injEq] at hD
    subst hD
    refine ⟨?_, by simp [D0]⟩
    intro r hr
    rw [roots_D0] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine .plain (by simp [mXs, Expr.Plain]) rfl ?_ ?_
      · intro p hp
        simp [mXs, Expr.parts, annXs, Ann.parts] at hp
        rcases hp with rfl | rfl <;> exact Or.inl (by decide)
      · intro p hp
        simp [mXs, Expr.parts, annXs, Ann.parts] at hp
        rcases hp with rfl | rfl <;>
          exact .plain (by simp [Expr.Plain]) rfl (by simp [Expr.parts, leaf, Ann.parts])
            (by simp [Expr.parts, leaf, Ann.parts])
    · exact ranked_es
  | 1, hD =>
    simp only [PX, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hD
    subst hD
    refine ⟨?_, by simp [D1]⟩
    intro r hr
    rw [roots_D1] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ranked_given 1 0 (.elem (.inst {0})) (by simp [Program.memberTy, PX, D1, Definition.member, mA]) 2
    · exact ranked_m
    · refine .plain (by simp [mU, Expr.Plain]) rfl ?_ ?_
      · intro p hp
        simp [mU, Expr.parts, annU, Ann.parts] at hp
        subst hp
        exact Or.inl (by decide)
      · intro p hp
        simp [mU, Expr.parts, annU, Ann.parts] at hp
        subst hp
        exact .name rfl (Or.inl (by decide))
    · exact .plain (by simp [mV, Expr.Plain]) rfl (by simp [mV, Expr.parts, leaf, Ann.parts])
        (by simp [mV, Expr.parts, leaf, Ann.parts])
    · exact ranked_r
  | 2, hD =>
    simp only [PX, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hD
    subst hD
    refine ⟨?_, by simp [D2]⟩
    intro r hr
    rw [roots_D2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    exact ranked_given 2 0 (.elem .number) (by simp [Program.memberTy, PX, D2, Definition.member, mC]) 11
  | d + 3, hD => simp [PX] at hD

/-! ## The shape -/

theorem fits_leaf (r : Nat) (e : Expr) (he : e.parts = []) : Ann.Fits (leaf r) e :=
  .node (by simp [leaf, Ann.parts, he]) (by simp [leaf, Ann.parts])

theorem fits_one {a b : Ann} {e x : Expr} (ha : a.parts = [b]) (he : e.parts = [x])
    (h : Ann.Fits b x) : Ann.Fits a e :=
  .node (by simp [ha, he]) (by intro p hp; simp [ha, he] at hp; subst hp; exact h)

theorem fits_two {a b c : Ann} {e x y : Expr} (ha : a.parts = [b, c]) (he : e.parts = [x, y])
    (h₁ : Ann.Fits b x) (h₂ : Ann.Fits c y) : Ann.Fits a e :=
  .node (by simp [ha, he]) (by
    intro p hp
    simp [ha, he] at hp
    rcases hp with rfl | rfl
    · exact h₁
    · exact h₂)

/-- **`AX` has the shape of `PX`.** -/
theorem shaped_PX : Shaped PX AX := by
  intro d D hD
  match d, hD with
  | 0, hD =>
    simp only [PX, List.getElem?_cons_zero, Option.some.injEq] at hD
    subst hD
    intro r hr
    rw [roots_D0] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact fits_two rfl rfl (fits_leaf _ _ rfl) (fits_leaf _ _ rfl)
    · exact fits_two rfl rfl (fits_leaf _ _ rfl) (fits_one rfl rfl (fits_leaf _ _ rfl))
  | 1, hD =>
    simp only [PX, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hD
    subst hD
    intro r hr
    rw [roots_D1] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact fits_leaf _ _ rfl
    · exact fits_one rfl rfl (fits_leaf _ _ rfl)
    · exact fits_one rfl rfl (fits_leaf _ _ rfl)
    · exact fits_leaf _ _ rfl
    · exact fits_two rfl rfl (fits_one rfl rfl (fits_one rfl rfl (fits_leaf _ _ rfl)))
        (fits_one rfl rfl (fits_leaf _ _ rfl))
  | 2, hD =>
    simp only [PX, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hD
    subst hD
    intro r hr
    rw [roots_D2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    exact fits_leaf _ _ rfl
  | d + 3, hD => simp [PX] at hD

/-! ## The chain -/

def root : Instance := .mk 0 [] []

/-- The frame of `es` at the element `x` at the position `j` of `xs`. -/
def Φ (x : Thunk) (j : Nat) : Frame := (root.frame 1).extend esExpr x j

/-- The instance that `es` makes at the position `j`. -/
def K (x : Thunk) (j : Nat) : Instance := .mk 1 [.application 0, .position j] [(0, .pending .self (Φ x j))]

/-- The frame of `r` of `K₂` with its binder bound to the element of `u` of `K₁`. -/
def ΨX (x₁ x₂ : Thunk) : Frame :=
  ((K x₂ 2).frame 4).extend rExpr (.pending (.name 3) ((K x₁ 1).frame 2)) 1

/-- The place of the body of `r` of `K₂` at the first element of its list. -/
def πX (x₁ x₂ : Thunk) : Place := ⟨ΨX x₁ x₂, appG⟩

/-- `K` is the instance that the application of `es` makes in the frame `Φ x j`. -/
theorem K_eq (x : Thunk) (j : Nat) : K x j = OutcomeChain.appInstW (Φ x j) 1 0 [(0, .self)] := rfl

/-- The chain of the argument of `G` in `πX`. -/
theorem chainX (x₁ x₂ : Thunk) : ChainT (.pending (.binder 0) (ΨX x₁ x₂))
    [⟨ΨX x₁ x₂, .binder 0⟩, ⟨(K x₁ 1).frame 2, .name 3⟩] :=
  .pending (.bind (b := ((.pending (.name 3) ((K x₁ 1).frame 2), 1), rExpr))
    (by simp [ΨX, Frame.extend, Frame.bound]) (by simp) (.pending .nil))

/-- **The two places of the chain hold instances made by one application at the positions `[2]`
and `[1]`.** -/
theorem not_f2 (x₁ x₂ : Thunk) : ¬ (∀ ρ ∈ [(⟨ΨX x₁ x₂, .binder 0⟩ : Place), ⟨(K x₁ 1).frame 2, .name 3⟩],
    ∀ σ ∈ [(⟨ΨX x₁ x₂, .binder 0⟩ : Place), ⟨(K x₁ 1).frame 2, .name 3⟩],
    ∀ (Y : Key) (n : Nat) (ps₁ ps₂ : List Nat),
      Y ++ [.application n] ++ ps₁.map Segment.position <+: ρ.frame.instance.path →
      Y ++ [.application n] ++ ps₂.map Segment.position <+: σ.frame.instance.path →
      ps₁.length = ps₂.length → ps₁ = ps₂) := by
  intro h
  have := h ⟨ΨX x₁ x₂, .binder 0⟩ (by simp) ⟨(K x₁ 1).frame 2, .name 3⟩ (by simp) [] 0 [2] [1]
    (List.prefix_refl _) (List.prefix_refl _) rfl
  simp at this

end F2SelfCex

end OutcomeChain

namespace OutcomeReach

open OutcomeChain F2SelfCex

/-- **`ChainF2` fails in every world in which `πX` is reached.** The step of `πX` is `Step.apply`,
which reads nothing; the chain of its argument is `chainX`, which (F2) excludes (`not_f2`). -/
theorem not_chainF2_of_reached {w : World} {A : Annotations} {x₁ x₂ : Thunk}
    (h : Reached w A (πX x₁ x₂)) : ¬ ChainF2 w A := by
  intro hF
  have hs : Step w.ctx (fun _ => none) (πX x₁ x₂) []
      (.val (.inst (.mk 2 ((ΨX x₁ x₂).instance.path ++ [.application 0] ++
        (ΨX x₁ x₂).positions.map .position) [(0, Thunk.pending (.binder 0) (ΨX x₁ x₂))]))) :=
    Step.apply
  have hel : ¬ (πX x₁ x₂).IsElement := by
    rintro ⟨k, hk, -⟩
    simp [πX, appG] at hk
  have hC := hF (πX x₁ x₂) (fun _ => none) [] _ h hel
    (by intro l b hb; simp [πX, appG, Expr.bodyOp?] at hb) hs (by intro r hr; simp at hr)
  simp only [ChainsHold, πX, appG] at hC
  exact not_f2 x₁ x₂ (hC (0, .binder 0) (by simp) _ (chainX x₁ x₂))

end OutcomeReach

end Lemma.Ir
