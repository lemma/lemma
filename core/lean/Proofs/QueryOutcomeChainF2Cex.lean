module

public import Specification.Ir.Static

/-! Part OE of goal 5, run 23: **the program of run 22's suspected counterexample to `ChainF2` has no
ranking** (Lean-checked), so it is no counterexample.

Run 22 suspected `ChainF2` false with this program (labels in brackets):

- the root (definition `0`): `xs` [0] `:= [3, 5]`, `es` [1] `:= map(xs, x => E(a := x, b := q))`,
  `q` [2] `:= first(es).m`;
- `E` (definition `1`): `m` [0] `:= [a]`, `a` [1] and `b` [2] `given`,
  `r` [3] `:= map(b, y => G(c := y))`;
- `G` (definition `2`): `c` [0] `given`.

A chain from the body of `r` in `E` at the position `2` through the element of `q`, which is pending in
the frame of `m` of `E` at the position `1`, holds two instances made by one application at the
positions `[2]` and `[1]`, which `ChainF2` excludes. Run 21 and run 22 ranked the program by hand with
the rank of `es` below the rank of `q`. That misses that the argument `b := q` is a part of the
application, which is a part of the body of `es`: `Ranked.apply` puts each argument below the
application (`hb`), `Ranked.body` the body below the operator (`hbb`), and `Ranked.name` the member
`q` below the name that reads it. So `q` is below `es`; and `q := first(es).m` puts `es` below `q`
(`Ranked.project`, `Ranked.plain`, `Ranked.name`). No annotations rank it (`not_rankedProgram`):
planning rejects the program (`Accepted.hranked`), so no setup has it.

What the refutation shows in general: the body of a list operator is ranked below the operator, so no
argument of an application in it reads a value that holds an instance the operator makes. That is the
ranking fact run 20's plan for (F2) rests on. -/

@[expose] public section

namespace Lemma.Ir

namespace OutcomeChain

namespace F2Cex

/-! ## The program -/

def esExpr : Expr := .map (.name 0) (.apply 1 0 [(1, .binder 0), (2, .name 2)])
def qExpr : Expr := .project (.first (.name 1)) 0 {1} (.list .number)

def mXs : MemberDecl := ⟨0, .list .number, 0, .list [.number 3, .number 5] .number⟩
def mEs : MemberDecl := ⟨1, .list (.inst {1}), 1, esExpr⟩
def mQ : MemberDecl := ⟨2, .list .number, 2, qExpr⟩

def mM : MemberDecl := ⟨0, .list .number, 0, .list [.name 1] .number⟩
def mA : MemberDecl := ⟨1, .elem .number, 1, .given 1 none⟩
def mB : MemberDecl := ⟨2, .list .number, 2, .given 2 none⟩
def mR : MemberDecl := ⟨3, .list (.inst {2}), 3, .map (.name 2) (.apply 2 0 [(0, .binder 0)])⟩

def mC : MemberDecl := ⟨0, .elem .number, 0, .given 0 none⟩

def D0 : Definition := ⟨[mXs, mEs, mQ], [], []⟩
def D1 : Definition := ⟨[mM, mA, mB, mR], [], []⟩
def D2 : Definition := ⟨[mC], [], []⟩

def P : Program := ⟨[D0, D1, D2], [], 0⟩

/-! ## No annotations rank it -/

theorem below_trans {a b c : Ann} (h₁ : Ann.Below a b) (h₂ : Ann.Below b c) : Ann.Below a c := by
  unfold Ann.Below at *
  omega

theorem below_irrefl (a : Ann) : ¬ Ann.Below a a := by
  unfold Ann.Below
  omega

/-- A ranking of `es` puts the member `q` below the member `es`. -/
theorem es_ranked {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)} {a : Ann}
    (hΓ : Γ.definition = 0) (h : Ranked P A Γ ops esExpr a) : Ann.Below (A.member 0 2) a := by
  cases h with
  | plain hp => exact absurd hp (by simp [esExpr, Expr.Plain])
  | keyed hx => rcases hx with hx | hx <;> cases hx
  | body ho hp hbl hbb hl hT hty hb =>
    simp only [esExpr, Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    cases hb with
    | keyed hx => rcases hx with hx | hx <;> cases hx
    | body ho' => simp [Expr.bodyOp?] at ho'
    | plain hp' => exact absurd hp' (by simp [Expr.Plain])
    | apply hl' hb' hr' hk' =>
      simp only [List.length_cons, List.length_nil] at hl'
      obtain ⟨x0, x1, hx⟩ := List.length_eq_two.mp hl'
      have hm : (((2 : Nat), Expr.name 2), x1) ∈
          ([(1, Expr.binder 0), (2, Expr.name 2)] : List (Nat × Expr)).zip [x0, x1] := by
        simp
      rw [← hx] at hm
      have hbx := hb' _ hm
      have hrx := hr' _ hm
      cases hrx with
      | plain hp'' => exact absurd hp'' (by simp [Expr.Plain])
      | body ho'' => simp [Expr.bodyOp?] at ho''
      | keyed hx => rcases hx with hx | hx <;> cases hx
      | name _ hbn =>
        simp only [Scope.push, hΓ] at hbn
        exact below_trans (below_trans hbn hbx) hbb

/-- A ranking of `q` puts the member `es` below the member `q`. -/
theorem q_ranked {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)} {a : Ann}
    (hΓ : Γ.definition = 0) (h : Ranked P A Γ ops qExpr a) : Ann.Below (A.member 0 1) a := by
  cases h with
  | plain hp => exact absurd hp (by simp [qExpr, Expr.Plain])
  | body ho => simp [qExpr, Expr.bodyOp?] at ho
  | keyed hx => rcases hx with hx | hx <;> cases hx
  | project hp hb hr hd =>
    cases hr with
    | plain hp' hl' hb' hr' =>
      simp only [Expr.parts, List.length_cons, List.length_nil] at hl'
      obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp hl'
      have hm : (Expr.name 1, y) ∈ (Expr.first (.name 1)).parts.zip [y] := by
        simp [Expr.parts]
      rw [← hy] at hm
      have hby := hb' _ hm
      cases hr' _ hm with
      | plain hp'' => exact absurd hp'' (by simp [Expr.Plain])
      | body ho'' => simp [Expr.bodyOp?] at ho''
      | keyed hx => rcases hx with hx | hx <;> cases hx
      | name _ hbn =>
        rw [hΓ] at hbn
        exact below_trans (below_trans hbn hby) hb
    | body ho => simp [Expr.bodyOp?] at ho
    | keyed hx => rcases hx with hx | hx <;> cases hx

/-- **No annotations rank the program of run 22's suspected counterexample.** -/
theorem not_rankedProgram (A : Annotations) : ¬ RankedProgram P A := by
  intro hR
  have h0 := (hR 0 D0 rfl).1
  have hes : ((esExpr, A.member 0 1) : Expr × Ann) ∈ D0.roots A 0 := by
    simp [Definition.roots, Definition.rootsOf, D0, mXs, mEs, mQ]
  have hq : ((qExpr, A.member 0 2) : Expr × Ann) ∈ D0.roots A 0 := by
    simp [Definition.roots, Definition.rootsOf, D0, mXs, mEs, mQ]
  have h1 := es_ranked rfl (h0 _ hes)
  have h2 := q_ranked rfl (h0 _ hq)
  exact below_irrefl _ (below_trans h1 h2)

end F2Cex

end OutcomeChain

end Lemma.Ir
