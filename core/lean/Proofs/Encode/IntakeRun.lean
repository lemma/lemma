module
public import Specification.Ir.Theorems

/-! The instance site of a path, read from the left: `Run` walks the parts of a key from the first,
as the loop of `Ctx::site` does, and agrees with `Site`, which builds a key from the right. -/

@[expose] public section

namespace Lemma.Ir

/-- The definition reached from `d` by the parts of a key, read from the first. -/
inductive Run (P : Program) (ev : Evidence) : Nat → Key → Nat → Prop where
  | nil (d : Nat) : Run P ev d [] d
  | app {d n f : Nat} {l : Option Nat} {args : List (Nat × Expr)} {ks : Key} {e : Nat}
      (ha : ev.application d n = some (l, .apply f n args)) (h : Run P ev f ks e) :
      Run P ev d (.application n :: ks) e
  | row {d l j f : Nat} {D : Definition} {m : MemberDecl} {ks : Key} {e : Nat}
      (hD : P.definitions[d]? = some D) (hm : D.member l = some m) (hg : m.expr.IsGiven)
      (ht : m.ty = .list (.inst {f}) ∨ m.ty = .list (.row f)) (hj : 1 ≤ j)
      (h : Run P ev f ks e) : Run P ev d (.label l :: .position j :: ks) e

theorem Run.append {P : Program} {ev : Evidence} {d d1 d2 : Nat} {k1 k2 : Key}
    (h1 : Run P ev d k1 d1) (h2 : Run P ev d1 k2 d2) : Run P ev d (k1 ++ k2) d2 := by
  induction h1 with
  | nil => simpa using h2
  | app ha _ ih => exact .app ha (ih h2)
  | row hD hm hg ht hj _ ih => exact .row hD hm hg ht hj (ih h2)

theorem Run.of_site {P : Program} {ev : Evidence} {k : Key} {d : Nat} (h : Site P ev k d) :
    Run P ev P.root k d := by
  induction h with
  | root => exact .nil _
  | app _ ha ih =>
    obtain ⟨l, hl⟩ := ha
    exact Run.append ih (.app hl (.nil _))
  | row _ hD hm hg ht hj ih => exact Run.append ih (.row hD hm hg ht hj (.nil _))

theorem Run.to_site {P : Program} {ev : Evidence} {d e : Nat} {ks : Key}
    (h : Run P ev d ks e) : ∀ {p : Key}, Site P ev p d → Site P ev (p ++ ks) e := by
  induction h with
  | nil => intro p hp; simpa using hp
  | @app d n f l args ks e ha _ ih =>
    intro p hp
    have := ih (Site.app hp ⟨l, ha⟩)
    simpa using this
  | @row d l j f D m ks e hD hm hg ht hj _ ih =>
    intro p hp
    have := ih (Site.row hp hD hm hg ht hj)
    simpa using this

theorem site_iff_run {P : Program} {ev : Evidence} {k : Key} {d : Nat} :
    Site P ev k d ↔ Run P ev P.root k d :=
  ⟨Run.of_site, fun h => by simpa using h.to_site Site.root⟩

/-- A run has no other end. -/
theorem Run.prefix {P : Program} {ev : Evidence} {d d1 e : Nat} {q r : Key}
    (hq : Run P ev d q d1) : ∀ {k : Key}, Run P ev d k e → k = q ++ r → Run P ev d1 r e := by
  induction hq generalizing r with
  | nil => intro k hk hkr; subst hkr; simpa using hk
  | @app d n f l args ks e' ha hr ih =>
    intro k hk hkr
    subst hkr
    cases hk with
    | app ha' hk' =>
      rw [ha] at ha'
      simp only [Option.some.injEq, Prod.mk.injEq, Expr.apply.injEq] at ha'
      obtain ⟨_, rfl, _, _⟩ := ha'
      exact ih hk' rfl
  | @row d l j f D m ks e' hD hm hg ht hj hr ih =>
    intro k hk hkr
    subst hkr
    cases hk with
    | @row _ _ _ f' _ _ _ _ hD' hm' hg' ht' hj' hk' =>
      rw [hD] at hD'
      obtain rfl := Option.some.inj hD'
      rw [hm] at hm'
      obtain rfl := Option.some.inj hm'
      have hf : f' = f := by
        rcases ht with h1 | h1 <;> rcases ht' with h2 | h2 <;> rw [h1] at h2 <;>
          simp only [Ty.list.injEq, Elem.inst.injEq, Elem.row.injEq, reduceCtorEq] at h2 <;>
          first
          | (rw [Finset.singleton_inj] at h2; exact h2.symm)
          | exact h2.symm
      subst hf
      exact ih hk' rfl

theorem Run.inv_app {P : Program} {ev : Evidence} {d n e : Nat} {ks : Key}
    (h : Run P ev d (.application n :: ks) e) :
    ∃ l f args, ev.application d n = some (l, .apply f n args) ∧ Run P ev f ks e := by
  cases h with
  | app ha h => exact ⟨_, _, _, ha, h⟩

theorem Run.inv_label {P : Program} {ev : Evidence} {d l e : Nat} {ks : Key}
    (h : Run P ev d (.label l :: ks) e) :
    ∃ j rest f D m, ks = .position j :: rest ∧ P.definitions[d]? = some D ∧ D.member l = some m ∧
      m.expr.IsGiven ∧ (m.ty = .list (.inst {f}) ∨ m.ty = .list (.row f)) ∧ 1 ≤ j ∧
      Run P ev f rest e := by
  cases h with
  | row hD hm hg ht hj h => exact ⟨_, _, _, _, _, rfl, hD, hm, hg, ht, hj, h⟩

theorem Run.not_position {P : Program} {ev : Evidence} {d j e : Nat} {ks : Key} :
    ¬ Run P ev d (.position j :: ks) e := by
  intro h; cases h

end Lemma.Ir
