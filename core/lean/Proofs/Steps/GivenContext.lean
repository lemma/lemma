module
public import Specification.Link.Steps
public import Proofs.Steps.GivenCells

/-! The lookups of `core/src/eval/context.rs` that the rule of `given` uses, against the Lean
`Definition.member` (package S2). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The position of the first member with a label. -/
theorem given_member_index_loop (v : alloc.vec.Vec ir.program.Definition) (d label : Usize)
    (found : Option Usize) (i : Usize) (hd : d.val < v.val.length)
    (hi : i.val ≤ (v.val[d.val]).members.val.length)
    (hf : found.map (·.val) = ((v.val[d.val]).members.val.findIdx?
      (fun m => decide (m.label = label))).bind (Option.guard fun k => decide (k < i.val))) :
    eval.context.Ctx.member_index_loop v d label found i
      ⦃ r => r.map (·.val) = (v.val[d.val]).members.val.findIdx?
        (fun m => decide (m.label = label)) ⦄ := by
  unfold eval.context.Ctx.member_index_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Option Usize × Usize) => (v.val[d.val]).members.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ (v.val[d.val]).members.val.length ∧
      q.1.map (·.val) = ((v.val[d.val]).members.val.findIdx?
        (fun m => decide (m.label = label))).bind (Option.guard fun k => decide (k < q.2.val)))
  · rintro ⟨fnd, j⟩ ⟨hj, hq⟩
    simp only at hj hq ⊢
    unfold eval.context.Ctx.member_index_loop.body
    generalize hF : (v.val[d.val]).members.val.findIdx? (fun m => decide (m.label = label)) = F
      at hq ⊢
    by_cases hn : fnd.isSome
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hn
      simp only [core.option.Option.is_none, hk, Option.isNone_some]
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      subst hk
      cases F with
      | none => simp at hq
      | some f =>
        by_cases hfj : f < j.val
        · simp [Option.guard, hfj] at hq
          simp [hq]
        · simp [Option.guard, hfj] at hq
    · have hn' : fnd = none := by simpa using hn
      subst hn'
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      have hF1 : ∀ k, F = some k → ∃ h : k < (v.val[d.val]).members.val.length,
          decide (((v.val[d.val]).members.val[k]).label = label) = true ∧
          ∀ (i : ℕ) (hi : i < k), ¬ decide (((v.val[d.val]).members.val[i]'(by omega)).label =
            label) = true := by
        intro k hk
        rw [← hF] at hk
        exact List.findIdx?_eq_some_iff_getElem.mp hk
      have hF0 : F = none → ∀ x ∈ (v.val[d.val]).members.val, decide (x.label = label) = false := by
        intro h
        rw [← hF] at h
        exact List.findIdx?_eq_none_iff.mp h
      have hge : ∀ f, F = some f → j.val ≤ f := by
        intro f hf'
        by_contra hlt
        rw [hf'] at hq
        simp [Option.guard, show f < j.val by omega] at hq
      step*
      · rename_i hlt
        subst d1_post
        subst m_post
        have hj' : j.val < (v.val[d.val]).members.val.length := by scalar_tac
        split
        · rename_i hl
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, by omega⟩
          simp only [Option.map_some]
          cases hFc : F with
          | none =>
            have := hF0 hFc _ (List.getElem_mem hj')
            simp [hl] at this
          | some f =>
            obtain ⟨hfl, hfp, hfb⟩ := hF1 f hFc
            have hjf := hge f hFc
            have : f = j.val := by
              by_contra hne
              exact hfb j.val (by omega) (by simp [hl])
            subst this
            simp [Option.guard, hi2]
        · rename_i hl
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, by omega⟩
          simp only [Option.map_none]
          cases hFc : F with
          | none => rfl
          | some f =>
            obtain ⟨hfl, hfp, hfb⟩ := hF1 f hFc
            have hjf := hge f hFc
            have : f ≠ j.val := by
              intro heq
              subst heq
              exact hl (by simpa using hfp)
            simp only [Option.bind_some, Option.guard, hi2]
            simp [show ¬ f < j.val + 1 by omega]
      · rename_i hlt
        subst d1_post
        have hj' : j.val = (v.val[d.val]).members.val.length := by scalar_tac
        cases hFc : F with
        | none => rfl
        | some f =>
          obtain ⟨hfl, _, _⟩ := hF1 f hFc
          have := hge f hFc
          omega
  · exact ⟨hi, hf⟩

/-- The position of the member of a definition with a label. -/
theorem given_member_index (ctx : eval.context.Ctx) (d label : Usize) :
    eval.context.Ctx.member_index ctx d label ⦃ r =>
      match ctx.program.definitions.val[d.val]? with
      | none => r = none
      | some D => r.map (·.val) = D.members.val.findIdx? (fun m => decide (m.label = label)) ⦄ := by
  unfold eval.context.Ctx.member_index
  by_cases hd : d.val < ctx.program.definitions.val.length
  · have hc : ¬ (d ≥ ctx.program.definitions.len) := by scalar_tac
    have := given_member_index_loop ctx.program.definitions d label none 0#usize hd
      (by simp) (by simp)
    rw [List.getElem?_eq_getElem hd]
    dsimp only
    simp only [hc, ↓reduceIte]
    exact this
  · have hc : d ≥ ctx.program.definitions.len := by scalar_tac
    have : ctx.program.definitions.val[d.val]? = none := List.getElem?_eq_none (by omega)
    rw [this]
    dsimp only
    simp only [hc, ↓reduceIte, spec_ok]

/-- The member of a definition with a label. -/
theorem given_member_find (ctx : eval.context.Ctx) (d label : Usize) :
    eval.context.Ctx.member ctx d label ⦃ r =>
      match ctx.program.definitions.val[d.val]? with
      | none => r = none
      | some D => r = D.members.val.find? (fun m => decide (m.label = label)) ⦄ := by
  unfold eval.context.Ctx.member
  have hi := given_member_index ctx d label
  step with hi as ⟨o, ho⟩
  cases hD : ctx.program.definitions.val[d.val]? with
  | none =>
    rw [hD] at ho
    subst ho
    simp [spec_ok]
  | some D =>
    rw [hD] at ho
    have hd : d.val < ctx.program.definitions.val.length := (List.getElem?_eq_some_iff.mp hD).1
    have hDe : ctx.program.definitions.val[d.val] = D := (List.getElem?_eq_some_iff.mp hD).2
    cases o with
    | none =>
      have : D.members.val.findIdx? (fun m => decide (m.label = label)) = none := by
        simpa using ho.symm
      simp only [spec_ok]
      symm
      rw [List.find?_eq_none]
      intro x hx
      have := List.findIdx?_eq_none_iff.mp this x hx
      simp_all
    | some k =>
      have hk : D.members.val.findIdx? (fun m => decide (m.label = label)) = some k.val := by
        simpa using ho.symm
      obtain ⟨hkl, hpk, hbefore⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
      step*
      subst d1_post
      subst m_post
      subst hDe
      symm
      apply List.find?_eq_some_iff_getElem.mpr
      refine ⟨hpk, k.val, hkl, rfl, ?_⟩
      intro j hj
      simpa using hbefore j hj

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
    (d label : Usize) :
    eval.context.Ctx.member ctx d label ⦃ r =>
      match P.definitions[d.val]? with
      | none => r = none
      | some D =>
        match D.member label.val with
        | none => r = none
        | some md => ∃ m, r = some m ∧ MemberRep ctx.program.exprs.nodes.val m md ⦄ := by
  apply spec_mono (given_member_find ctx d label)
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
