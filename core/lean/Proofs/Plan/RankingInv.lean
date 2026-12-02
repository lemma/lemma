module
public import Proofs.Plan.TypingNarrowMain

/-! `Ranked` by the form of the expression: the rule that applies to a form is the only one that
can (`Expr.Plain` has the forms that no other rule is of), so each form has an equivalence. -/

@[expose] public section

namespace Lemma.Ir

variable {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)}

theorem Expr.plain_bodyOp {e : Expr} (h : e.Plain) : e.bodyOp? = none := by
  cases e <;> simp_all [Expr.Plain, Expr.bodyOp?]

theorem Expr.unique_index_eq {e x y : Expr} (h1 : e = .unique x ∨ e = .index x)
    (h2 : e = .unique y ∨ e = .index y) : x = y := by
  rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> cases h <;> rfl

theorem rkP_plain_iff {e : Expr} {a : Ann} (hp : e.Plain) :
    Ranked P A Γ ops e a ↔ a.parts.length = e.parts.length ∧
      (∀ p ∈ e.parts.zip a.parts, Ann.Below p.2 a) ∧
      ∀ p ∈ e.parts.zip a.parts, Ranked P A Γ ops p.1 p.2 := by
  constructor
  · intro h
    cases h with
    | plain _ hl hb h => exact ⟨hl, hb, h⟩
    | name _ _ => exact hp.elim
    | binder _ _ => exact hp.elim
    | project _ _ _ _ => exact hp.elim
    | apply _ _ _ _ => exact hp.elim
    | unit _ _ _ _ _ _ => exact hp.elim
    | given _ _ _ _ => exact hp.elim
    | body ho _ _ _ _ _ _ _ => rw [Expr.plain_bodyOp hp] at ho; cases ho
    | keyed hx _ _ _ _ _ _ => rcases hx with rfl | rfl <;> exact hp.elim
  · rintro ⟨hl, hb, h⟩
    exact Ranked.plain hp hl hb h

theorem rkP_name_iff {l : Nat} {a : Ann} :
    Ranked P A Γ ops (.name l) a ↔ a.parts = [] ∧ Ann.Below (A.member Γ.definition l) a := by
  constructor
  · intro h
    cases h with
    | plain hp _ _ _ => exact hp.elim
    | name hp hb => exact ⟨hp, hb⟩
    | body ho _ _ _ _ _ _ _ => simp [Expr.bodyOp?] at ho
    | keyed hx _ _ _ _ _ _ => rcases hx with hx | hx <;> cases hx
  · rintro ⟨hp, hb⟩
    exact Ranked.name hp hb

theorem rkP_binder_iff {k : Nat} {a : Ann} :
    Ranked P A Γ ops (.binder k) a ↔ a.parts = [] ∧
      ∀ r, ops[k]? = some r → ¬ (a.rank < r.1 ∨ (a.rank = r.1 ∧ a.layer < r.2)) := by
  constructor
  · intro h
    cases h with
    | plain hp _ _ _ => exact hp.elim
    | binder hp hb => exact ⟨hp, hb⟩
    | body ho _ _ _ _ _ _ _ => simp [Expr.bodyOp?] at ho
    | keyed hx _ _ _ _ _ _ => rcases hx with hx | hx <;> cases hx
  · rintro ⟨hp, hb⟩
    exact Ranked.binder hp hb

theorem rkP_project_iff {e : Expr} {l : Nat} {s : Finset Nat} {T : Ty} {a : Ann} :
    Ranked P A Γ ops (.project e l s T) a ↔ ∃ al, a.parts = [al] ∧ Ann.Below al a ∧
      Ranked P A Γ ops e al ∧ ∀ d ∈ s, (A.member d l).rank < a.rank ∨
        (Typed P Γ e (.elem (.row d)) ∧ (A.member d l).rank ≤ a.rank) := by
  constructor
  · intro h
    cases h with
    | plain hp _ _ _ => exact hp.elim
    | project hp hb hr hd => exact ⟨_, hp, hb, hr, hd⟩
    | body ho _ _ _ _ _ _ _ => simp [Expr.bodyOp?] at ho
    | keyed hx _ _ _ _ _ _ => rcases hx with hx | hx <;> cases hx
  · rintro ⟨al, hp, hb, hr, hd⟩
    exact Ranked.project hp hb hr hd

theorem rkP_apply_iff {f n : Nat} {args : List (Nat × Expr)} {a : Ann} :
    Ranked P A Γ ops (.apply f n args) a ↔ a.parts.length = args.length ∧
      (∀ p ∈ args.zip a.parts, Ann.Below p.2 a) ∧
      (∀ p ∈ args.zip a.parts, Ranked P A Γ ops p.1.2 p.2) ∧
      ∀ p ∈ args.zip a.parts, p.2.rank < (A.member f p.1.1).rank := by
  constructor
  · intro h
    cases h with
    | plain hp _ _ _ => exact hp.elim
    | apply hl hb hr hk => exact ⟨hl, hb, hr, hk⟩
    | body ho _ _ _ _ _ _ _ => simp [Expr.bodyOp?] at ho
    | keyed hx _ _ _ _ _ _ => rcases hx with hx | hx <;> cases hx
  · rintro ⟨hl, hb, hr, hk⟩
    exact Ranked.apply hl hb hr hk

theorem rkP_unit_iff {fs : List (Expr × Nat × Nat × Int)} {a : Ann} :
    Ranked P A Γ ops (.unit fs) a ↔ a.parts.length = fs.length ∧
      (∀ p ∈ fs.zip a.parts, Ann.Below p.2 a) ∧
      (∀ p ∈ fs.zip a.parts, Ranked P A Γ ops p.1.1 p.2) ∧
      ∃ ss : List (Finset Nat), ss.length = fs.length ∧
        (∀ p ∈ fs.zip ss, ∃ E, Typed.Least P Γ p.1.1 (.elem E) ∧ E.instDefs = some p.2) ∧
        ∀ p ∈ fs.zip ss, ∀ d ∈ p.2, A.unitRank d p.1.2.1 p.1.2.2.1 < a.rank := by
  constructor
  · intro h
    cases h with
    | plain hp _ _ _ => exact hp.elim
    | unit hl hb hr hss ht hu => exact ⟨hl, hb, hr, _, hss, ht, hu⟩
    | body ho _ _ _ _ _ _ _ => simp [Expr.bodyOp?] at ho
    | keyed hx _ _ _ _ _ _ => rcases hx with hx | hx <;> cases hx
  · rintro ⟨hl, hb, hr, ss, hss, ht, hu⟩
    exact Ranked.unit hl hb hr hss ht hu

theorem rkP_given_iff {l : Nat} {fb : Option Expr} {a : Ann} :
    Ranked P A Γ ops (.given l fb) a ↔ (∃ T, P.memberTy Γ.definition l = some T) ∧
      a.parts.length = fb.toList.length ∧
      (∀ p ∈ fb.toList.zip a.parts, p.2.rank < a.rank) ∧
      ∀ p ∈ fb.toList.zip a.parts, Ranked P A Γ ops p.1 p.2 := by
  constructor
  · intro h
    cases h with
    | plain hp _ _ _ => exact hp.elim
    | given hT hl hfb hfr => exact ⟨⟨_, hT⟩, hl, hfb, hfr⟩
    | body ho _ _ _ _ _ _ _ => simp [Expr.bodyOp?] at ho
    | keyed hx _ _ _ _ _ _ => rcases hx with hx | hx <;> cases hx
  · rintro ⟨⟨T, hT⟩, hl, hfb, hfr⟩
    exact Ranked.given hT hl hfb hfr

theorem rkP_body_iff {e l b : Expr} {a : Ann} (ho : e.bodyOp? = some (l, b)) :
    Ranked P A Γ ops e a ↔ ∃ al ab, a.parts = [al, ab] ∧ Ann.Below al a ∧ Ann.Below ab a ∧
      Ranked P A Γ ops l al ∧ ∃ E : Elem, Typed P Γ l (.list E) ∧ (∃ T₀, Typed P (Γ.push (.elem E)) b T₀) ∧
        Ranked P A (Γ.push (.elem E)) ((al.rank, al.layer) :: ops) b ab := by
  constructor
  · intro h
    cases h with
    | plain hp _ _ _ => rw [Expr.plain_bodyOp hp] at ho; cases ho
    | name _ _ => simp [Expr.bodyOp?] at ho
    | binder _ _ => simp [Expr.bodyOp?] at ho
    | project _ _ _ _ => simp [Expr.bodyOp?] at ho
    | apply _ _ _ _ => simp [Expr.bodyOp?] at ho
    | unit _ _ _ _ _ _ => simp [Expr.bodyOp?] at ho
    | given _ _ _ _ => simp [Expr.bodyOp?] at ho
    | body ho' hp hbl hbb hl hT hty hb =>
      rw [ho] at ho'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho')
      exact ⟨_, _, hp, hbl, hbb, hl, _, hT, ⟨_, hty⟩, hb⟩
    | keyed hx _ _ _ _ _ _ => rcases hx with rfl | rfl <;> simp [Expr.bodyOp?] at ho
  · rintro ⟨al, ab, hp, hbl, hbb, hl, E, hT, ⟨T₀, hty⟩, hb⟩
    exact Ranked.body ho hp hbl hbb hl hT hty hb

theorem rkP_keyed_iff {e x : Expr} {a : Ann} (hx : e = .unique x ∨ e = .index x) :
    Ranked P A Γ ops e a ↔ ∃ al, a.parts = [al] ∧ Ann.Below al a ∧ Ranked P A Γ ops x al ∧
      ∃ (E : Elem) (s : Finset Nat), Typed.LeastElem P Γ x E ∧ E.instDefs = some s ∧
        ∀ d ∈ s, ∀ D, P.definitions[d]? = some D → ∀ k ∈ D.key, (A.member d k).rank < a.rank := by
  constructor
  · intro h
    cases h with
    | plain hp _ _ _ => rcases hx with rfl | rfl <;> exact hp.elim
    | name _ _ => rcases hx with hx | hx <;> cases hx
    | binder _ _ => rcases hx with hx | hx <;> cases hx
    | project _ _ _ _ => rcases hx with hx | hx <;> cases hx
    | apply _ _ _ _ => rcases hx with hx | hx <;> cases hx
    | unit _ _ _ _ _ _ => rcases hx with hx | hx <;> cases hx
    | given _ _ _ _ => rcases hx with hx | hx <;> cases hx
    | body ho _ _ _ _ _ _ _ => rcases hx with rfl | rfl <;> simp [Expr.bodyOp?] at ho
    | keyed hx' hp hb hr hT hs hk =>
      have hxx := Expr.unique_index_eq hx hx'
      subst hxx
      exact ⟨_, hp, hb, hr, _, _, hT, hs, hk⟩
  · rintro ⟨al, hp, hb, hr, E, s, hT, hs, hk⟩
    exact Ranked.keyed hx hp hb hr hT hs hk

end Lemma.Ir
