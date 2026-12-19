module
public import Proofs.OccurrenceShape
public import Proofs.TypeSound.Infra

/-! The local soundness lemma of the forms that seek in a list: `find`, `any`, `all`, `first`, `last`
and `top`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace FSeek

/-- An outcome that is no value has every type. -/
theorem noValue_ty {P : Program} {A : Annotations} {Φ : Frame} {T : Ty}
    {o : Outcome} (hn : o.NoValue) : OutcomeTy P A Φ T o := by
  cases o with
  | val v => exact (hn v rfl).elim
  | violation => trivial

/-- A violation raised by a rule has every type. -/
theorem raise_ty {P : Program} {A : Annotations} {Φ : Frame} {T : Ty} (c : Ctx)
    (Φ' : Frame) (r : Requirement) : OutcomeTy P A Φ T (c.raise Φ' r) := trivial

theorem violationOf_ty {P : Program} {A : Annotations} {Φ : Frame} {T : Ty}
    {S : List Source} {o : Outcome} (h : violationOf S = some o) : OutcomeTy P A Φ T o := by
  unfold violationOf at h
  split at h
  · cases h
  · cases h; trivial

/-- The outcome of a junction of booleans is a boolean or a violation. -/
theorem junction_ty {P : Program} {A : Annotations} {Φ : Frame} {b : Bool}
    {os : List Outcome} {o : Outcome} (h : junction b os = some o) :
    OutcomeTy P A Φ (.elem .boolean) o := by
  unfold junction at h
  split_ifs at h
  · cases h; exact ValTy.scalar trivial
  · cases h; exact ValTy.scalar trivial
  · unfold Outcome.combined at h
    exact violationOf_ty h

theorem strict_cases {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (h : strict os f = some o) :
    (∃ S hS, o = .violation S hS) ∨ ∃ vs, os.mapM Outcome.value? = some vs ∧ f vs = some o := by
  unfold strict at h
  split_ifs at h
  · cases hm : os.mapM Outcome.value? with
    | none => simp [hm] at h
    | some vs =>
      rw [hm] at h
      exact Or.inr ⟨vs, rfl, by simpa using h⟩
  · unfold Outcome.combined violationOf at h
    split at h
    · cases h
    · cases h
      exact Or.inl ⟨_, _, rfl⟩

/-- The operand of an operator with a body, typed. -/
theorem seek_operand {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame}
    {Γ : Scope} {d : Nat} {e : Expr} {a : Ann} {l cond : Expr} {E : Elem}
    (H : LocalHyp c A Mi Φ Γ) (hocc : Occ c.prog A d Γ e a)
    (hb : e.bodyOp? = some (l, cond)) (hpl : e.parts = [l, cond])
    (hl : Typed c.prog Γ l (.list E)) :
    ∀ o, Mi ⟨Φ, l⟩ = some o → OutcomeTy c.prog A Φ (.list E) o := by
  have hlen := hocc.arity (H.setup).shaped
  rw [hpl] at hlen
  obtain ⟨al, ab, hp⟩ := List.length_eq_two.mp hlen
  intro o hm
  exact H.sound _ _ hm d Γ al _ H.frame (Occ.operand hocc hb hp) hl

theorem finds_ty (I : Infra) {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame} {E : Elem}
    {cond : Expr} {k : Nat} (hsound : SoundIn c A Mi)
    {ts : List Thunk} {rs : List Place} {o : Outcome}
    (hts : ∀ t ∈ ts, ThunkTy c.prog A Φ t (.elem E)) (h : Finds c Mi op Φ cond k ts rs o) :
    OutcomeTy c.prog A Φ (.elem E) o := by
  induction h with
  | nil => exact raise_ty _ _ _
  | isTrue hc hf =>
    rename_i k' t _ rt o
    exact I.forcesTyped c A Mi Φ t _ rt o hsound hf (hts t (by simp))
  | isFalse hc hr ih =>
    exact ih (fun t ht => hts t (List.mem_cons_of_mem _ ht))
  | other hc hn => exact noValue_ty hn

theorem force_ty (I : Infra) {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame} {E : Elem}
    (hsound : SoundIn c A Mi) {t : Thunk} {rt : List Place} {o : Outcome}
    (ht : ThunkTy c.prog A Φ t (.elem E)) (hf : Forces Mi t rt o) :
    OutcomeTy c.prog A Φ (.elem E) o :=
  I.forcesTyped c A Mi Φ t _ rt o hsound hf ht

end FSeek

open FSeek

theorem soundFam_seek (I : Infra) : SoundFam Fam.seek := by
  intro c A Mi Φ Γ d e a T rs o hfam hyp hocc hP hstep
  have hl := hocc.arity (hyp.setup).shaped
  cases hP with
  | find hl1 hc1 =>
    rename_i l cond E
    have hlo := seek_operand hyp hocc rfl rfl hl1
    cases hstep with
    | find hm hva hf =>
      have hv : ValTy c.prog A Φ _ (.list E) := hlo _ hm
      exact finds_ty I hyp.sound (hv.elements hva) hf
    | findNone hm hn => exact noValue_ty hn
  | any hl1 hc1 =>
    rename_i l cond E
    cases hstep with
    | any hm _ hg ho => exact junction_ty ho
    | anyNone hm hn => exact noValue_ty hn
  | all hl1 hc1 =>
    rename_i l cond E
    cases hstep with
    | all hm _ hg ho => exact junction_ty ho
    | allNone hm hn => exact noValue_ty hn
  | first hl1 =>
    rename_i l E
    have hl2 : a.parts.length = 1 := hl
    obtain ⟨al, hp⟩ := List.length_eq_one_iff.mp hl2
    have hocc' : Occ c.prog A d Γ l al :=
      Occ.part hocc (by rw [hp]; simp [Expr.parts]) (by simp [Expr.bodyOp?])
        (by simp [Expr.IsGiven])
    cases hstep with
    | first hm hva hf =>
      have hv : ValTy c.prog A Φ _ (.list E) :=
        hyp.sound _ _ hm d Γ al _ hyp.frame hocc' hl1
      exact force_ty I hyp.sound (hv.elements hva _ (by simp)) hf
    | firstEmpty hm _ => exact raise_ty _ _ _
    | firstNone hm hn => exact noValue_ty hn
  | last hl1 =>
    rename_i l E
    have hl2 : a.parts.length = 1 := hl
    obtain ⟨al, hp⟩ := List.length_eq_one_iff.mp hl2
    have hocc' : Occ c.prog A d Γ l al :=
      Occ.part hocc (by rw [hp]; simp [Expr.parts]) (by simp [Expr.bodyOp?])
        (by simp [Expr.IsGiven])
    cases hstep with
    | last hm hva ht hf =>
      have hv : ValTy c.prog A Φ _ (.list E) :=
        hyp.sound _ _ hm d Γ al _ hyp.frame hocc' hl1
      exact force_ty I hyp.sound (hv.elements hva _ (List.mem_of_getLast? ht)) hf
    | lastEmpty hm _ => exact raise_ty _ _ _
    | lastNone hm hn => exact noValue_ty hn
  | top hl1 hc1 =>
    rename_i l n E
    have hl2 : a.parts.length = 2 := hl
    obtain ⟨al, an, hp⟩ := List.length_eq_two.mp hl2
    have hocc1 : Occ c.prog A d Γ l al :=
      Occ.part hocc (by rw [hp]; simp [Expr.parts]) (by simp [Expr.bodyOp?])
        (by simp [Expr.IsGiven])
    cases hstep with
    | top hg ho =>
      rename_i os
      cases hg with
      | cons hm1 hr =>
      rename_i o₁ os'
      cases hr with
      | cons hm2 hr2 =>
      rename_i o₂ os''
      cases hr2
      have hv1 := hyp.sound _ _ hm1 d Γ al _ hyp.frame hocc1 hl1
      rcases strict_cases ho with ⟨S, hS, rfl⟩ | ⟨vs, hvs, hf⟩
      · trivial
      · cases o₁ with
        | violation _ _ => simp [Outcome.value?] at hvs
        | val v1 =>
          cases o₂ with
          | violation _ _ => simp [Outcome.value?] at hvs
          | val v2 =>
            simp [Outcome.value?] at hvs
            subst hvs
            unfold topOut at hf
            split at hf
            · rename_i va q heq
              simp only [List.cons.injEq, and_true] at heq
              obtain ⟨rfl, -⟩ := heq
              obtain ⟨ts', hts', hf⟩ := Option.map_eq_some_iff.mp hf
              have hts := hv1.elements hts'
              split_ifs at hf
              · cases hf
                exact ValTy.list (fun t ht => hts t (List.mem_of_mem_take ht))
              · cases hf; trivial
            · simp at hf
  | _ => exact hfam.elim

end Lemma.Ir
