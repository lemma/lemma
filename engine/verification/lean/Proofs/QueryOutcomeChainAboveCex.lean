module

public import Proofs.QueryOutcomeChainFork

/-! Part OE of goal 5, run 12: **`AboveInside` is false as run 11 stated it** (`AboveInsideAll`, without
`Prov` of the frame of the place; Lean-checked counterexample). Run 14 restricted `AboveInside` to
places whose frame has `Prov`.

The risk recorded in run 11: two occurrences of one operator (same operators, same owner) whose
bodies type the element differently. `OccR.body` takes any element type `E` of the list operand,
and the ranking of the body (`Ranked`) depends on the scope: a projection of a member of a row of the
scope's own definition may have the rank of that member (`Ranked.project`, row case), any other only
a higher rank. So one occurrence may rank its body low only for `E = row 0`, and another rank it high
for `E = inst {0}`; a good place in the body whose binder is an instance that is no row is tied only
through the second occurrence, while the operator is tied through the first, of a lower rank.

The program `P0` has one definition (`0`, the root) with three members:

- `rs` (label `0`): `given`, of the type `list (row 0)`;
- `f` (label `1`): the number `1`;
- `m` (label `2`): `[map(rs, x => x.f), map(rs, x => x.f)]` (`mExpr`).

The annotations `A0` give `rs` the rank `0`, `f` the rank `1`; the first `map` (`op1`) the rank `2`
with the body `x.f` at the rank `1` and layer `1` (`p1`: the rank of `f`, allowed only when `x` is a
row of `0`); the second `map` (`op2`) the rank `6` with the body at the rank `5` (`p2`). `A0` ranks
`P0` (`rankedProgram_P0`) and has its shape (`shaped_P0`).

In every world of `P0`, the place `κ = ⟨Ψ, x.f⟩` with `Ψ` the root frame of `m` whose binder `0` is
bound by `map` to the ready root instance at the position `1` is good (tied through `op2` with the
element type `inst {0}`; the root instance is no row, so it is not tied through `op1`); it is inside
the body of `map` in the root frame `X` of `m` (`Inside`), whose level is held by `κ` itself
(`HeldGood`); and `⟨X, map⟩` has the rank `2` (`op1`) while `κ` has only the rank `5`: `μ ⟨X, map⟩ <
μ κ` (`aboveInside_false`).

Not checked in Lean: the rest of `Setup` (`WellTyped`, `Scoped`, `LengthsRight`, the limits) for
`P0` and `A0`. The binder of `κ` is no element of the list `rs`; `noFork_of_prov` uses `AboveInside`
only at a place whose frame has its binders from the world (`Prov`), where the binder is an element
of an outcome of the list place. -/

@[expose] public section

namespace Lemma.Ir

open Classical QueryDepth

namespace OutcomeChain

namespace AboveCex

/-! ## The program and its annotations -/

def bodyE : Expr := .project (.binder 0) 1 {0} (.elem .number)
def opE : Expr := .map (.name 0) bodyE
def mExpr : Expr := .list [opE, opE] .number

def mRs : MemberDecl := ⟨0, .list (.row 0), 0, .given 0 none⟩
def mF : MemberDecl := ⟨1, .elem .number, 1, .number 1⟩
def mM : MemberDecl := ⟨2, .list .number, 2, mExpr⟩

def D0 : Definition := ⟨[mRs, mF, mM], [], []⟩
def P0 : Program := ⟨[D0], [], 0⟩

def annRs : Ann := .node 0 0 0 0 []
def annF : Ann := .node 1 0 0 0 []
def annName : Ann := .node 1 0 0 0 []
def annBinder : Ann := .node 1 0 0 0 []
def p1 : Ann := .node 1 1 0 0 [annBinder]
def p2 : Ann := .node 5 0 0 0 [annBinder]
def op1 : Ann := .node 2 0 0 0 [annName, p1]
def op2 : Ann := .node 6 0 0 0 [annName, p2]
def annM : Ann := .node 7 0 0 0 [op1, op2]

def memberAnn : Nat → Ann
  | 0 => annRs
  | 1 => annF
  | 2 => annM
  | _ => default

def A0 : Annotations := ⟨fun _ l => memberAnn l, fun _ _ _ => default, fun _ _ _ => 0⟩

def root : Instance := .mk 0 [] []

/-- The frame of `κ`: the root frame of `m` with the binder of `map` bound to the root instance at
the position `1`. -/
def Ψ : Frame := .mk root [((.ready (.inst root), 1), opE)] (some 2)

/-- The root frame of `m`. -/
def X : Frame := .mk root [] (some 2)

/-! ## Typing -/

theorem wf_inst0 : Ty.WF P0 0 (.elem (.inst {0})) := by
  simp [Ty.WF, Elem.WF, P0]

theorem typed_name_row : Typed P0 ⟨0, []⟩ (.name 0) (.list (.row 0)) :=
  .name (by simp [Program.memberTy, P0, D0, Definition.member, mRs])
    (by simp [Ty.WF, Elem.WF, P0])

theorem typed_name_inst : Typed P0 ⟨0, []⟩ (.name 0) (.list (.inst {0})) :=
  .sub typed_name_row (.list (.row (by simp))) (by simp [Ty.WF, Elem.WF, P0])

theorem typed_body (E : Elem) (hE : Typed P0 ⟨0, [.elem E]⟩ (.binder 0) (.elem (.inst {0}))) :
    Typed P0 ⟨0, [.elem E]⟩ bodyE (.elem .number) :=
  .project hE (by
      intro d hd
      simp only [Finset.mem_singleton] at hd
      subst hd
      exact ⟨.elem .number, by simp [Program.memberTy, P0, D0, Definition.member, mF, mRs],
        .refl _⟩)
    (by simp [Ty.WF, Elem.WF])

/-- A binder typed as a row of `d` is a binder of that type in the scope. -/
theorem typed_binder_row {P : Program} {Γ : Scope} {e : Expr} {T : Ty} (h : Typed P Γ e T) :
    ∀ k d, e = .binder k → T = .elem (.row d) → Γ.binders[k]? = some (.elem (.row d)) := by
  induction h with
  | sub h hs hw ih =>
    intro k d he hT
    subst hT
    refine ih k d he ?_
    cases hs with
    | refl => rfl
    | elem h' => cases h' with
      | refl => rfl
  | binder h =>
    intro k d he hT
    cases he
    rw [h, hT]
  | _ => intro k d he; cases he

/-! ## Ranking -/

theorem ranked_name (Γ : Scope) (ops : List (Nat × Nat)) (hd : Γ.definition = 0) :
    Ranked P0 A0 Γ ops (.name 0) annName :=
  .name rfl (by rw [hd]; left; decide)

theorem ranked_binder (Γ : Scope) :
    Ranked P0 A0 Γ [(1, 0)] (.binder 0) annBinder :=
  .binder rfl (by intro r hr; simp at hr; subst hr; decide)

theorem ranked_p1 : Ranked P0 A0 ⟨0, [.elem (.row 0)]⟩ [(1, 0)] bodyE p1 :=
  .project rfl (Or.inr ⟨rfl, by decide⟩) (ranked_binder _) (by
    intro d hd
    simp only [Finset.mem_singleton] at hd
    subst hd
    exact Or.inr ⟨.sub (.binder rfl) (.refl _) (by simp [Ty.WF, Elem.WF, P0]), by decide⟩)

theorem ranked_p2 : Ranked P0 A0 ⟨0, [.elem (.inst {0})]⟩ [(1, 0)] bodyE p2 :=
  .project rfl (Or.inl (by decide)) (ranked_binder _) (by
    intro d hd
    simp only [Finset.mem_singleton] at hd
    subst hd
    exact Or.inl (by decide))

theorem typed_binder_inst_of_row :
    Typed P0 ⟨0, [.elem (.row 0)]⟩ (.binder 0) (.elem (.inst {0})) :=
  .sub (.binder rfl) (.elem (.row (by simp))) wf_inst0

theorem typed_binder_inst :
    Typed P0 ⟨0, [.elem (.inst {0})]⟩ (.binder 0) (.elem (.inst {0})) :=
  .binder rfl

theorem ranked_op1 : Ranked P0 A0 ⟨0, []⟩ [] opE op1 :=
  .body rfl rfl (Or.inl (by decide)) (Or.inl (by decide)) (ranked_name _ _ rfl) typed_name_row
    (typed_body _ typed_binder_inst_of_row) ranked_p1

theorem ranked_op2 : Ranked P0 A0 ⟨0, []⟩ [] opE op2 :=
  .body rfl rfl (Or.inl (by decide)) (Or.inl (by decide)) (ranked_name _ _ rfl) typed_name_inst
    (typed_body _ typed_binder_inst) ranked_p2

theorem ranked_m : Ranked P0 A0 ⟨0, []⟩ [] mExpr annM := by
  refine .plain (by simp [mExpr, Expr.Plain]) rfl ?_ ?_
  · intro p hp
    simp [mExpr, Expr.parts, annM, Ann.parts] at hp
    rcases hp with rfl | rfl <;> exact Or.inl (by decide)
  · intro p hp
    simp [mExpr, Expr.parts, annM, Ann.parts] at hp
    rcases hp with rfl | rfl
    · exact ranked_op1
    · exact ranked_op2

/-- **`A0` ranks `P0`.** -/
theorem rankedProgram_P0 : RankedProgram P0 A0 := by
  intro d D hD
  cases d with
  | succ d => simp [P0] at hD
  | zero =>
    simp only [P0, List.getElem?_cons_zero, Option.some.injEq] at hD
    subst hD
    refine ⟨?_, by simp [D0]⟩
    intro r hr
    simp only [Definition.roots, Definition.rootsOf, D0, List.map_cons, List.map_nil,
      List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact .given (T := .list (.row 0))
        (by simp [Program.memberTy, P0, D0, Definition.member, mRs]) rfl
        (by simp [mRs]) (by simp [mRs])
    · exact .plain (by simp [mF, Expr.Plain]) rfl (by simp [mF, Expr.parts, A0, memberAnn, annF])
        (by simp [mF, Expr.parts, A0, memberAnn, annF])
    · exact ranked_m

theorem fits_leaf (e : Expr) (he : e.parts = []) : Ann.Fits (.node 0 0 0 0 []) e ∧
    ∀ r l n t, Ann.Fits (.node r l n t []) e := by
  refine ⟨.node (by simp [Ann.parts, he]) (by simp [Ann.parts]), ?_⟩
  intro r l n t
  exact .node (by simp [Ann.parts, he]) (by simp [Ann.parts])

theorem fits_body (a : Ann) (ha : a = p1 ∨ a = p2) : Ann.Fits a bodyE := by
  have hb : Ann.Fits annBinder (.binder 0) := (fits_leaf (.binder 0) rfl).2 1 0 0 0
  rcases ha with rfl | rfl <;>
  · refine .node (by simp [Ann.parts, p1, p2, bodyE, Expr.parts]) ?_
    intro q hq
    simp [Ann.parts, p1, p2, bodyE, Expr.parts] at hq
    subst hq
    exact hb

theorem fits_op (a : Ann) (ha : a = op1 ∨ a = op2) : Ann.Fits a opE := by
  have hn : Ann.Fits annName (.name 0) := (fits_leaf (.name 0) rfl).2 1 0 0 0
  rcases ha with rfl | rfl <;>
  · refine .node (by simp [Ann.parts, op1, op2, opE, Expr.parts]) ?_
    intro q hq
    simp [Ann.parts, op1, op2, opE, Expr.parts] at hq
    rcases hq with rfl | rfl
    · exact hn
    · exact fits_body _ (by simp)

/-- **`A0` has the shape of `P0`.** -/
theorem shaped_P0 : Shaped P0 A0 := by
  intro d D hD
  cases d with
  | succ d => simp [P0] at hD
  | zero =>
    simp only [P0, List.getElem?_cons_zero, Option.some.injEq] at hD
    subst hD
    intro r hr
    simp only [Definition.roots, Definition.rootsOf, D0, List.map_cons, List.map_nil,
      List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (fits_leaf _ rfl).1
    · exact (fits_leaf _ rfl).2 1 0 0 0
    · refine .node (by simp [A0, memberAnn, annM, Ann.parts, mM, mExpr, Expr.parts]) ?_
      intro q hq
      simp [A0, memberAnn, annM, Ann.parts, mM, mExpr, Expr.parts] at hq
      rcases hq with rfl | rfl
      · exact fits_op _ (by simp)
      · exact fits_op _ (by simp)

/-! ## The occurrences of `P0` -/

theorem defs_P0 {d : Nat} {D : Definition} (hD : P0.definitions[d]? = some D) : d = 0 ∧ D = D0 := by
  cases d with
  | succ d => simp [P0] at hD
  | zero =>
    simp only [P0, List.getElem?_cons_zero, Option.some.injEq] at hD
    exact ⟨rfl, hD.symm⟩

/-- Every occurrence of `P0` with the operators `[]` is a root, an operand or a part of `m`; with the
operators `[map]` it is the body (through `op1` only in a scope that ranks it with `p1`) or its
binder. -/
theorem occ_inv {d : Nat} {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr}
    {ow : Option Nat} {e : Expr} {a : Ann} (h : OccR P0 A0 d Γ ns ops oe ow e a) :
    (oe = [] ∧ ((e = .given 0 none ∧ a = annRs) ∨ (e = .number 1 ∧ a = annF) ∨
      (e = mExpr ∧ a = annM) ∨ (e = opE ∧ a = op1) ∨ (e = opE ∧ a = op2) ∨
      (e = .name 0 ∧ a = annName))) ∨
    (oe = [opE] ∧ ((e = bodyE ∧ (a = p2 ∨ (a = p1 ∧ Ranked P0 A0 Γ ops bodyE p1))) ∨
      (e = .binder 0 ∧ a = annBinder))) := by
  induction h with
  | member hD hm =>
    obtain ⟨-, rfl⟩ := defs_P0 hD
    simp only [D0, List.mem_cons, List.not_mem_nil, or_false] at hm
    left
    rcases hm with rfl | rfl | rfl <;> simp [mRs, mF, mM, A0, memberAnn]
  | size hD ht =>
    obtain ⟨-, rfl⟩ := defs_P0 hD
    simp [D0] at ht
  | sizeOf hD ht =>
    obtain ⟨-, rfl⟩ := defs_P0 hD
    simp [D0] at ht
  | part ho hp hn hg ih =>
    rcases ih with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd trivial hg
      · simp [Expr.parts] at hp
      · simp [mExpr, Expr.parts, annM, Ann.parts] at hp
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · simp [opE, Expr.bodyOp?] at hn
      · simp [opE, Expr.bodyOp?] at hn
      · simp [Expr.parts] at hp
    · rcases h with ⟨rfl, rfl | ⟨rfl, -⟩⟩ | ⟨rfl, rfl⟩
      · simp [bodyE, Expr.parts, p2, Ann.parts] at hp
        obtain ⟨rfl, rfl⟩ := hp
        simp [bodyE]
      · simp [bodyE, Expr.parts, p1, Ann.parts] at hp
        obtain ⟨rfl, rfl⟩ := hp
        simp [bodyE]
      · simp [Expr.parts] at hp
  | operand ho hb hp ih =>
    rcases ih with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [Expr.bodyOp?] at hb
      · simp [Expr.bodyOp?] at hb
      · simp [mExpr, Expr.bodyOp?] at hb
      · simp [opE, Expr.bodyOp?] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp [op1, Ann.parts] at hp
        obtain ⟨rfl, rfl⟩ := hp
        simp
      · simp [opE, Expr.bodyOp?] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp [op2, Ann.parts] at hp
        obtain ⟨rfl, rfl⟩ := hp
        simp
      · simp [Expr.bodyOp?] at hb
    · rcases h with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
      · simp [bodyE, Expr.bodyOp?] at hb
      · simp [Expr.bodyOp?] at hb
  | body ho hb hp hT hty hrb ih =>
    rcases ih with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [Expr.bodyOp?] at hb
      · simp [Expr.bodyOp?] at hb
      · simp [mExpr, Expr.bodyOp?] at hb
      · simp [opE, Expr.bodyOp?] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp [op1, Ann.parts] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inr ⟨rfl, hrb⟩⟩⟩
      · simp [opE, Expr.bodyOp?] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp [op2, Ann.parts] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact Or.inr ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      · simp [Expr.bodyOp?] at hb
    · rcases h with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
      · simp [bodyE, Expr.bodyOp?] at hb
      · simp [Expr.bodyOp?] at hb
  | fallback ho hp ih =>
    rcases ih with ⟨-, h⟩ | ⟨-, h⟩
    · rcases h with ⟨h1, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · cases h1
        simp at hp
      all_goals simp [mExpr, opE] at h1
    · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
      · simp [bodyE] at h1
      · simp at h1

/-! ## The place `κ` -/

variable {w : World}

theorem goodI_root : GoodI w A0 root :=
  .mk (by simp [Key.rows, Key.rowsRev]) (by simp)

theorem instTyW_root : InstTyW P0 A0 root := .mk (by simp) (by simp)

theorem goodF_Ψ : GoodF w A0 Ψ := by
  refine .mk goodI_root ?_
  intro k t j op hk
  cases k with
  | succ k => simp at hk
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
    exact .pos (l := .name 0) (b := bodyE) rfl (by decide) (.ready (.inst goodI_root))

theorem frameTyW_Ψ :
    FrameTyW P0 A0 Ψ ⟨0, [.elem (.inst {0})]⟩ [0] := by
  refine .mk (by simp [Ty.WF, Elem.WF, P0]) instTyW_root rfl rfl rfl ?_ ?_
  · intro p hp hj
    simp [Ψ, Frame.bound] at hp
    subst hp
    exact .ready (.inst instTyW_root (by simp [root, Instance.definition]))
  · intro p hp hj
    simp [Ψ, Frame.bound] at hp
    subst hp
    simp at hj

theorem frameTyW_X : FrameTyW P0 A0 X ⟨0, []⟩ [] :=
  .mk (by simp) instTyW_root rfl rfl rfl (by simp [X, Frame.bound]) (by simp [X, Frame.bound])

theorem occ_op (i : Ann) (hi : i = op1 ∨ i = op2) :
    OccR P0 A0 0 ⟨0, []⟩ [] [] [] (some 2) opE i := by
  have hm : OccR P0 A0 0 ⟨0, []⟩ [] [] [] (some 2) mExpr annM :=
    .member (D := D0) (m := mM) rfl (by simp [D0])
  exact .part hm (by rcases hi with rfl | rfl <;> simp [mExpr, Expr.parts, annM, Ann.parts])
    rfl (fun h => h)

/-- `κ` is tied through `op2`. -/
theorem tied_κ (hP : w.ctx.prog = P0) : TiedW w A0 ⟨Ψ, bodyE⟩ 5 0 := by
  refine ⟨0, ⟨0, [.elem (.inst {0})]⟩, [0], [(1, 0)], p2, rfl, ?_, ?_, ⟨rfl, rfl⟩⟩
  · rw [hP]
    exact .body (E := .inst {0}) (occ_op op2 (by simp)) rfl rfl typed_name_inst
      (typed_body _ typed_binder_inst) ranked_p2
  · rw [hP]
    exact frameTyW_Ψ

/-- The operator is tied through `op1`. -/
theorem tied_op (hP : w.ctx.prog = P0) : TiedW w A0 ⟨X, opE⟩ 2 0 := by
  refine ⟨0, ⟨0, []⟩, [], [], op1, rfl, ?_, ?_, ⟨rfl, rfl⟩⟩
  · rw [hP]
    exact occ_op op1 (by simp)
  · rw [hP]
    exact frameTyW_X

/-- **`κ` is tied only through `op2`**: the root instance is no row, so the scope of `Ψ` does not rank
the body with `p1`. -/
theorem tied_κ_inv (hP : w.ctx.prog = P0) {r l : Nat} (h : TiedW w A0 ⟨Ψ, bodyE⟩ r l) : r = 5 := by
  obtain ⟨d, Γ, ns, ops, a, -, hO, hF, hr⟩ := h
  rw [hP] at hO hF
  simp only [bodyE] at hr
  obtain ⟨rfl, -⟩ := hr
  rcases occ_inv hO with ⟨h1, -⟩ | ⟨-, h⟩
  · simp [Ψ, Frame.operators, Frame.bound] at h1
  rcases h with ⟨-, rfl | ⟨rfl, hR⟩⟩ | ⟨h1, -⟩
  · rfl
  · exfalso
    -- the ranking of `p1` needs the binder to be a row of `0`
    have hrow : Γ.binders[0]? = some (.elem (.row 0)) := by
      cases hR with
      | plain hp => exact absurd hp (by simp [bodyE, Expr.Plain])
      | body ho => simp [bodyE, Expr.bodyOp?] at ho
      | keyed hx => simp [bodyE] at hx
      | project hp hb hr' hd =>
        rcases hd 0 (by simp) with h0 | ⟨h0, -⟩
        · exact absurd h0 (by decide)
        · exact typed_binder_row h0 0 0 rfl rfl
    cases hF with
    | mk hw hi hd hl hn hb hz =>
      obtain ⟨n, hn'⟩ : ∃ n, ns = [n] := by
        match ns, hn, hl with
        | [n], _, _ => exact ⟨n, rfl⟩
        | [], hn, hl => simp [Ψ, Frame.bound] at hl; simp_all
        | _ :: _ :: _, hn, hl => simp [Ψ, Frame.bound] at hl; simp_all
      subst hn'
      obtain ⟨T, Ts, hΓ⟩ : ∃ T Ts, Γ.binders = T :: Ts := by
        cases hΓb : Γ.binders with
        | nil => rw [hΓb] at hrow; simp at hrow
        | cons T Ts => exact ⟨T, Ts, rfl⟩
      rw [hΓ] at hrow
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hrow
      subst hrow
      have := hb (((.ready (.inst root), 1), opE), (.elem (.row 0), n))
        (by simp [Ψ, Frame.bound, hΓ]) (by simp)
      cases this with
      | ready hv =>
        cases hv with
        | scalar h => simp [Value.OfElem] at h
        | row _ _ hr =>
          obtain ⟨D, m, j, -, -, -, he⟩ := hr
          simp [root, Ψ, Frame.instance, Instance.path, Instance.definition] at he
  · simp [bodyE] at h1

/-! ## `AboveInside` without `Prov` fails -/

/-- The statement of `AboveInside` as run 11 had it, without `Prov` of the frame of the place (run 14
restricted `AboveInside` to such frames). -/
def AboveInsideAll (w : World) (A : Annotations) : Prop :=
  ∀ (κ : Place) (X : Frame) (op : Expr), GoodP w A κ → Inside κ X op → HeldGood w A X op →
    ¬ μ w A ⟨X, op⟩ < μ w A κ

/-- **`AboveInside` without `Prov` is false for `P0` and `A0`**, in every world of `P0`. -/
theorem aboveInside_false (hP : w.ctx.prog = P0) : ¬ AboveInsideAll w A0 := by
  intro hA
  have hg : GoodP w A0 ⟨Ψ, bodyE⟩ := .mk ⟨5, 0, tied_κ hP⟩ goodF_Ψ
  have hin : Inside ⟨Ψ, bodyE⟩ X opE := Or.inl ⟨rfl, rfl, [], (.ready (.inst root), 1), rfl⟩
  have hH : HeldGood w A0 X opE := ⟨Ψ, bodyE, [], (.ready (.inst root), 1), hg, rfl, rfl, rfl⟩
  refine hA _ _ _ hg hin hH ?_
  refine QueryDepthW.Rank.mu_lt ⟨5, 0, tied_κ hP⟩ ?_ ?_
  · simp [LeafW, bodyE]
  · intro r l h
    have := tied_κ_inv hP h
    exact ⟨2, 0, tied_op hP, Or.inl (by omega)⟩

end AboveCex

end OutcomeChain

end Lemma.Ir
