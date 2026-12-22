module
public import Proofs.Plan.TypingFormsA

/-! `comb` is the least head: forms without a body (2). -/

@[expose] public section

namespace Lemma.Ir.Typing

open Lemma.Ir
open Classical

variable {P : Program} {Γ : Scope}

theorem formOk_apply (hΓ : Scope.WF P Γ) (f n : Nat) (args : List (Nat × Expr)) (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) (args.map (·.2)) kids) :
    FormOk P Γ (.apply f n args) kids := by
  have hk' := forall₂_map_left hk
  have hlen : args.length = kids.length := hk'.length_eq
  have key := zip_iff (as := args) (ks := kids)
    (S := fun a k => ∃ T, P.memberTy f a.1 = some T ∧
      (((P.definitions[f]?).bind (·.member a.1)).any (·.expr.IsGiven)) ∧ check P Γ.definition k T)
    (U := fun a => ((∃ T, P.memberTy f a.1 = some T) ∧
      (((P.definitions[f]?).bind (·.member a.1)).any (·.expr.IsGiven))) ∧
      ∀ T, P.memberTy f a.1 = some T → Typed P Γ a.2 T) hk' (by
    intro a k hr
    constructor
    · rintro ⟨T, hT, hg, hc⟩
      refine ⟨⟨⟨T, hT⟩, hg⟩, fun T' hT' => ?_⟩
      rw [hT] at hT'; cases hT'
      exact (typed_iff_check hΓ hr).mpr hc
    · rintro ⟨⟨⟨T, hT⟩, hg⟩, hb⟩
      exact ⟨T, hT, hg, (typed_iff_check hΓ hr).mp (hb T hT)⟩)
  have hsplit : (∀ a ∈ args, ((∃ T, P.memberTy f a.1 = some T) ∧
      (((P.definitions[f]?).bind (·.member a.1)).any (·.expr.IsGiven))) ∧
      ∀ T, P.memberTy f a.1 = some T → Typed P Γ a.2 T) ↔
      ((∀ a ∈ args, (∃ T, P.memberTy f a.1 = some T) ∧
        (((P.definitions[f]?).bind (·.member a.1)).any (·.expr.IsGiven))) ∧
      (∀ a ∈ args, ∀ T, P.memberTy f a.1 = some T → Typed P Γ a.2 T)) :=
    ⟨fun h => ⟨fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩,
      fun h a ha => ⟨h.1 a ha, h.2 a ha⟩⟩
  refine ⟨fun T0 h => ⟨T0, ?_, Ty.Sub.refl _⟩, fun L h => ?_⟩
  · obtain ⟨h1, h2, h3, rfl⟩ := h
    simp only [comb]
    rw [ite_of ⟨hlen, key.mpr (hsplit.mpr ⟨h1, h2⟩), h3⟩]
  · simp only [comb] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      have := hsplit.mp (key.mp hc.2.1)
      exact ⟨this.1, this.2, hc.2.2, rfl⟩
    · simp at h

theorem formOk_range (lo hi : Expr) (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) [lo, hi] kids) :
    FormOk P Γ (.range lo hi) kids := by
  obtain ⟨k1, k2, rfl, h1, h2⟩ := forall₂_two hk
  refine ⟨fun T0 h => ⟨T0, ?_, Ty.Sub.refl _⟩, fun L h => ?_⟩
  · obtain ⟨r, ha, hb, rfl⟩ := h
    have e1 := least_noInstance (E := r.elem) h1 (by cases r <;> trivial) ha
    have e2 := least_noInstance (E := r.elem) h2 (by cases r <;> trivial) hb
    subst e1 e2
    cases r <;> simp [comb, RangeOf.elem]
  · rcases k1 with a | _ | _ <;> rcases k2 with b | _ | _
    all_goals try (simp [comb] at h; done)
    by_cases hab : a = b
    · subst hab
      rcases a with _ | _ | _ | m | _ | _ | _ <;> simp [comb] at h
      · subst h
        exact ⟨.number, h1.1, h2.1, rfl⟩
      · subst h
        exact ⟨.measure m, h1.1, h2.1, rfl⟩
    · simp [comb, hab] at h

theorem formOk_isVeto (e : Expr) (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) [e] kids) :
    FormOk P Γ (.isVeto e) kids := by
  obtain ⟨k, rfl, least⟩ := forall₂_one hk
  constructor
  · rintro T ⟨_, _, rfl⟩
    exact ⟨_, rfl, Ty.Sub.refl _⟩
  · intro L h
    simp [comb] at h
    subst h
    exact ⟨k, least.1, rfl⟩

theorem formOk_lower (e : Expr) (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) [e] kids) :
    FormOk P Γ (.lower e) kids := by
  obtain ⟨k1, rfl, h1⟩ := forall₂_one hk
  refine ⟨fun T0 h => ⟨T0, ?_, Ty.Sub.refl _⟩, fun L h => ?_⟩
  · obtain ⟨r, ha, rfl⟩ := h
    have e1 := least_noInstance (E := .range r) h1 trivial ha
    subst e1
    simp [comb]
  · rcases k1 with a | _ | _
    all_goals try (simp [comb] at h; done)
    rcases a with _ | _ | _ | _ | r | _ | _ <;> simp [comb] at h
    subst h
    exact ⟨r, h1.1, rfl⟩

theorem formOk_upper (e : Expr) (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) [e] kids) :
    FormOk P Γ (.upper e) kids := by
  obtain ⟨k1, rfl, h1⟩ := forall₂_one hk
  refine ⟨fun T0 h => ⟨T0, ?_, Ty.Sub.refl _⟩, fun L h => ?_⟩
  · obtain ⟨r, ha, rfl⟩ := h
    have e1 := least_noInstance (E := .range r) h1 trivial ha
    subst e1
    simp [comb]
  · rcases k1 with a | _ | _
    all_goals try (simp [comb] at h; done)
    rcases a with _ | _ | _ | _ | r | _ | _ <;> simp [comb] at h
    subst h
    exact ⟨r, h1.1, rfl⟩

theorem formOk_member (x e : Expr) (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) [x, e] kids) :
    FormOk P Γ (.member x e) kids := by
  obtain ⟨k1, k2, rfl, h1, h2⟩ := forall₂_two hk
  refine ⟨fun T0 h => ⟨T0, ?_, Ty.Sub.refl _⟩, fun L h => ?_⟩
  · obtain ⟨r, ha, hb, rfl⟩ := h
    have e1 := least_noInstance (E := r.elem) h1 (by cases r <;> trivial) ha
    have e2 := least_noInstance (E := .range r) h2 trivial hb
    subst e1 e2
    simp [comb]
  · rcases k1 with a | _ | _ <;> rcases k2 with b | _ | _
    all_goals try (simp [comb] at h; done)
    rcases b with _ | _ | _ | _ | r | _ | _ <;> simp [comb] at h
    obtain ⟨hab, rfl⟩ := h
    exact ⟨r, hab ▸ h1.1, h2.1, rfl⟩

theorem formOk_and (es : List Expr) (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) es kids) :
    FormOk P Γ (.and es) kids := by
  have key := forall₂_forall_right (Q := fun k => k = .elem .boolean)
    (U := fun e => Typed P Γ e (.elem .boolean)) hk (fun a k hr =>
      (typed_noInstance_iff (E := .boolean) hr trivial).symm)
  refine ⟨fun T0 h => ⟨T0, ?_, Ty.Sub.refl _⟩, fun L h => ?_⟩
  · obtain ⟨h1, rfl⟩ := h
    simp only [comb]; rw [ite_of (key.mpr h1)]
  · simp only [comb] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      exact ⟨key.mp hc, rfl⟩
    · simp at h

theorem formOk_or (es : List Expr) (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) es kids) :
    FormOk P Γ (.or es) kids := by
  have key := forall₂_forall_right (Q := fun k => k = .elem .boolean)
    (U := fun e => Typed P Γ e (.elem .boolean)) hk (fun a k hr =>
      (typed_noInstance_iff (E := .boolean) hr trivial).symm)
  refine ⟨fun T0 h => ⟨T0, ?_, Ty.Sub.refl _⟩, fun L h => ?_⟩
  · obtain ⟨h1, rfl⟩ := h
    simp only [comb]; rw [ite_of (key.mpr h1)]
  · simp only [comb] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      exact ⟨key.mp hc, rfl⟩
    · simp at h

theorem formOk_list (hΓ : Scope.WF P Γ) (es : List Expr) (E : Elem) (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) es kids) :
    FormOk P Γ (.list es E) kids := by
  have key := forall₂_forall_right (Q := fun k => check P Γ.definition k (.elem E))
    (U := fun e => Typed P Γ e (.elem E)) hk (fun a k hr => (typed_iff_check hΓ hr).symm)
  have hlen : es.length = kids.length := hk.length_eq
  refine ⟨fun T0 h => ⟨T0, ?_, Ty.Sub.refl _⟩, fun L h => ?_⟩
  · obtain ⟨h1, h2, rfl⟩ := h
    simp only [comb]; rw [ite_of ⟨hlen, key.mpr h1, h2⟩]
  · simp only [comb] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      exact ⟨key.mp hc.2.1, hc.2.2, rfl⟩
    · simp at h

theorem formOk_violate (g : Nat) (es : List Expr) (T : Ty) (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) es kids) :
    FormOk P Γ (.violate g es T) kids := by
  have hlen : es.length = kids.length := hk.length_eq
  refine ⟨fun T0 h => ⟨T0, ?_, Ty.Sub.refl _⟩, fun L h => ?_⟩
  · obtain ⟨⟨Es, h1, h2, h3⟩, h4, rfl⟩ := h
    have hkE := kids_of_typed_zip hk Es h1 h2 (fun E hE => isArgument_noInstance (h3 E hE))
    have hall : ∀ k ∈ kids, ∃ E, k = Ty.elem E ∧ E.IsArgument := by
      intro k hk'
      rw [hkE] at hk'
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hk'
      exact ⟨E, rfl, h3 E hE⟩
    simp only [comb]
    rw [ite_of ⟨hlen, hall, h4⟩]
  · simp only [comb] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      have hel : ∀ k ∈ kids, ∃ E, k = .elem E := fun k hk' =>
        (hc.2.1 k hk').elim fun E hE => ⟨E, hE.1⟩
      obtain ⟨Es, hEs⟩ : ∃ Es : List Elem, kids = Es.map Ty.elem := by
        clear hc hk hlen
        induction kids with
        | nil => exact ⟨[], rfl⟩
        | cons k ks ih =>
          obtain ⟨E, rfl⟩ := hel k (by simp)
          obtain ⟨Es, h⟩ := ih (fun k hk => hel k (by simp [hk]))
          exact ⟨E :: Es, by simp [h]⟩
      subst hEs
      obtain ⟨hl, hz⟩ := typed_zip_of_kids hk
      refine ⟨⟨Es, hl, hz, fun E hE => ?_⟩, hc.2.2, rfl⟩
      obtain ⟨E', hE'⟩ := hc.2.1 (.elem E) (List.mem_map.mpr ⟨E, hE, rfl⟩)
      cases hE'.1
      exact hE'.2
    · simp at h


theorem choose_zip {R : Expr → Ty → Prop} {QA QB : Ty → Prop} {UA UB : Expr → Prop}
    (bs : List (Expr × Expr)) (T : Ty) {kids : List Ty}
    (h : List.Forall₂ R (bs.flatMap fun b => [b.1, b.2]) kids)
    (hA : ∀ e k, R e k → (QA k ↔ UA e)) (hB : ∀ e k, R e k → (QB k ↔ UB e)) :
    (kids.length = 2 * bs.length ∧
      ∀ i, i < bs.length → QA (kids.getD (2 * i) T) ∧ QB (kids.getD (2 * i + 1) T)) ↔
      ∀ b ∈ bs, UA b.1 ∧ UB b.2 := by
  induction bs generalizing kids with
  | nil =>
    simp only [List.flatMap_nil] at h
    have := List.forall₂_nil_left_iff.mp h
    subst this
    simp
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      List.forall₂_cons_left_iff] at h
    obtain ⟨k1, ks, hr1, ⟨k2, kids, hr2, hrest, rfl⟩, rfl⟩ := h
    have key := ih hrest
    have e0 := hA _ _ hr1
    have e1 := hB _ _ hr2
    have g0 : (k1 :: k2 :: kids).getD 0 T = k1 := rfl
    have g1 : (k1 :: k2 :: kids).getD 1 T = k2 := rfl
    have g2 : ∀ i, (k1 :: k2 :: kids).getD (2 * (i + 1)) T = kids.getD (2 * i) T := fun i => by
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]; simp
    have g3 : ∀ i, (k1 :: k2 :: kids).getD (2 * (i + 1) + 1) T = kids.getD (2 * i + 1) T :=
      fun i => by
        rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by omega]; simp
    simp only [List.mem_cons, forall_eq_or_imp, List.length_cons]
    constructor
    · rintro ⟨hl, hi⟩
      have h0 := hi 0 (by omega)
      rw [show 2 * 0 = 0 by rfl, g0, show 2 * 0 + 1 = 1 by rfl, g1] at h0
      refine ⟨⟨e0.mp h0.1, e1.mp h0.2⟩, key.mp ⟨by omega, fun i hi' => ?_⟩⟩
      have := hi (i + 1) (by omega)
      rwa [g2, g3] at this
    · rintro ⟨⟨a, b'⟩, hb⟩
      obtain ⟨hl, hi⟩ := key.mpr hb
      refine ⟨by omega, fun i hi' => ?_⟩
      cases i with
      | zero => exact ⟨e0.mpr a, e1.mpr b'⟩
      | succ i =>
        rw [g2, g3]
        exact hi i (by omega)


theorem formOk_choose (hΓ : Scope.WF P Γ) (d : Expr) (bs : List (Expr × Expr)) (T : Ty)
    (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k)
      (d :: bs.flatMap fun b => [b.1, b.2]) kids) :
    FormOk P Γ (.choose d bs T) kids := by
  obtain ⟨k0, ks, hr0, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp hk
  have key := choose_zip (QA := fun k => check P Γ.definition k (.elem .boolean))
    (QB := fun k => check P Γ.definition k T) (UA := fun e => Typed P Γ e (.elem .boolean))
    (UB := fun e => Typed P Γ e T) bs T hrest (fun e k hr => (typed_iff_check hΓ hr).symm)
    (fun e k hr => (typed_iff_check hΓ hr).symm)
  have hsplit : (∀ b ∈ bs, Typed P Γ b.1 (.elem .boolean) ∧ Typed P Γ b.2 T) ↔
      ((∀ b ∈ bs, Typed P Γ b.1 (.elem .boolean)) ∧ ∀ b ∈ bs, Typed P Γ b.2 T) :=
    ⟨fun h => ⟨fun b hb => (h b hb).1, fun b hb => (h b hb).2⟩,
      fun h b hb => ⟨h.1 b hb, h.2 b hb⟩⟩
  refine ⟨fun T0 h => ⟨T0, ?_, Ty.Sub.refl _⟩, fun L h => ?_⟩
  · obtain ⟨h1, h2, h3, h4, rfl⟩ := h
    simp only [comb]
    have hz := key.mpr (hsplit.mpr ⟨h2, h3⟩)
    rw [ite_of ⟨(typed_iff_check hΓ hr0).mp h1, hz.1, hz.2, h4⟩]
  · simp only [comb] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      have := hsplit.mp (key.mp ⟨hc.2.1, hc.2.2.1⟩)
      exact ⟨(typed_iff_check hΓ hr0).mpr hc.1, this.1, this.2, hc.2.2.2, rfl⟩
    · simp at h

end Lemma.Ir.Typing
