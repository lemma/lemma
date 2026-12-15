module
public import Specification.Link.Steps
public import Proofs.Steps.GivenCells
public import Proofs.Table.Access

/-! The lookups of `engine/src/core/eval/context.rs` that the rule of `given` uses, against the Lean
`Definition.member` (package S2). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The position of the member of a definition with a label. -/
theorem given_member_index {ctx : eval.context.Ctx}
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d label : Usize) :
    eval.context.Ctx.member_index ctx d label ⦃ r =>
      match ctx.program.definitions.val[d.val]? with
      | none => r = none
      | some D => r.map (·.val) = D.members.val.findIdx? (fun m => decide (m.label = label)) ⦄ :=
  TableSpec.member_index_find hT d label

/-- The member of a definition with a label. -/
theorem given_member_find {ctx : eval.context.Ctx}
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d label : Usize) :
    eval.context.Ctx.member ctx d label ⦃ r =>
      match ctx.program.definitions.val[d.val]? with
      | none => r = none
      | some D => r = D.members.val.find? (fun m => decide (m.label = label)) ⦄ :=
  TableSpec.member_find hT d label

/-- Related lists have related items at every index. -/
theorem given_forall₂_getElem? {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (i : Nat) :
    match l₁[i]?, l₂[i]? with
    | none, none => True
    | some x, some y => R x y
    | _, _ => False := by
  induction h generalizing i with
  | nil => simp
  | cons hr _ ih =>
    cases i with
    | zero => simpa using hr
    | succ n => simpa using ih n

/-- Related lists have related first items that a related test finds. -/
theorem given_forall₂_find? {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    {p : α → Bool} {q : β → Bool} (h : List.Forall₂ R l₁ l₂)
    (hpq : ∀ x y, R x y → p x = q y) :
    match l₁.find? p, l₂.find? q with
    | none, none => True
    | some x, some y => R x y
    | _, _ => False := by
  induction h with
  | nil => simp
  | @cons x y xs ys hr _ ih =>
    have hp' : p x = q y := hpq x y hr
    simp only [List.find?_cons, hp']
    cases hq : q y with
    | true => simpa using hr
    | false => simpa using ih

/-- `Ctx::member` gives the member that `Definition.member` gives, as the Rust representation of
it. -/
theorem given_member {ctx : eval.context.Ctx} {P : Program} (hp : ProgramRep ctx.program P)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d label : Usize) :
    eval.context.Ctx.member ctx d label ⦃ r =>
      match P.definitions[d.val]? with
      | none => r = none
      | some D =>
        match D.member label.val with
        | none => r = none
        | some md => ∃ m, r = some m ∧ MemberRep ctx.program.exprs.nodes.val m md ⦄ := by
  apply spec_mono (given_member_find hT d label)
  intro r hr
  have h1 := given_forall₂_getElem? hp.1 d.val
  cases hD : ctx.program.definitions.val[d.val]? with
  | none =>
    rw [hD] at h1 hr
    cases hP : P.definitions[d.val]? with
    | none => simpa using hr
    | some D => rw [hP] at h1; simp at h1
  | some Dr =>
    rw [hD] at h1 hr
    cases hP : P.definitions[d.val]? with
    | none => rw [hP] at h1; simp at h1
    | some D =>
      rw [hP] at h1
      have hm := given_forall₂_find? (p := fun m => decide (m.label = label))
        (q := fun m => decide (m.label = label.val)) h1.1 (by
          intro x y hxy
          have h2 := hxy.1.1
          simp only [decide_eq_decide]
          constructor
          · intro h; rw [← h2, h]
          · intro h; exact UScalar.eq_of_val_eq (by omega))
      simp only [Ir.Definition.member]
      rw [hr]
      cases hf1 : Dr.members.val.find? (fun m => decide (m.label = label)) <;>
        cases hf2 : D.members.find? (fun m => decide (m.label = label.val)) <;>
        simp_all

end Lemma.Link
