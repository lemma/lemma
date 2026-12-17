module
public import Proofs.OccurrenceShape
public import Proofs.TypeSound.Infra

/-! The local soundness lemma of the forms that seek in a list: `find`, `any`, `all`, `first`, `last`
and `top`. -/

@[expose] public section

namespace Lemma.Ir

variable {mode : LengthMode}

open Classical

namespace FSeek

/-- An outcome that is no value has every type. -/
theorem noValue_ty {P : Program} {A : Annotations} {Φ : Frame} {T : Ty} {n : Nat}
    {o : Outcome} (hn : o.NoValue) : OutcomeTyFor mode P A Φ T n o := by
  cases o with
  | val v => exact (hn v rfl).elim
  | violation => trivial

/-- An outcome within a length is within a larger length. -/
theorem outTy_mono (I : InfraFor mode) {P : Program} {A : Annotations} {Φ : Frame} {T : Ty} {n n' : Nat}
    {o : Outcome} (h : OutcomeTyFor mode P A Φ T n o) (hn : mode.fits n n') : OutcomeTyFor mode P A Φ T n' o := by
  cases o with
  | val v => exact I.valTyMono.1 _ _ _ _ _ _ _ h hn
  | violation => trivial

/-- A violation raised by a rule has every type. -/
theorem raise_ty {P : Program} {A : Annotations} {Φ : Frame} {T : Ty} {n : Nat} (c : Ctx)
    (Φ' : Frame) (r : Requirement) : OutcomeTyFor mode P A Φ T n (c.raise Φ' r) := trivial

theorem violationOf_ty {P : Program} {A : Annotations} {Φ : Frame} {T : Ty} {n : Nat}
    {S : List Source} {o : Outcome} (h : violationOf S = some o) : OutcomeTyFor mode P A Φ T n o := by
  unfold violationOf at h
  split at h
  · cases h
  · cases h; trivial

/-- The outcome of a junction of booleans is a boolean or a violation. -/
theorem junction_ty {P : Program} {A : Annotations} {Φ : Frame} {n : Nat} {b : Bool}
    {os : List Outcome} {o : Outcome} (h : junction b os = some o) :
    OutcomeTyFor mode P A Φ (.elem .boolean) n o := by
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
theorem seek_operand {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame}
    {Γ : Scope} {ns : List Nat} {d : Nat} {e : Expr} {a : Ann} {l cond : Expr} {E : Elem}
    (H : LocalHypFor mode c A L Mi Φ Γ ns) (hocc : Occ c.prog A d Γ ns e a)
    (hb : e.bodyOp? = some (l, cond)) (hpl : e.parts = [l, cond])
    (hl : Typed c.prog Γ l (.list E)) :
    ∃ al : Ann, ∀ o, Mi ⟨Φ, l⟩ = some o → OutcomeTyFor mode c.prog A Φ (.list E) al.length o := by
  have hlen := hocc.arity (LengthMode.structure_of_check H.setup).shaped
  rw [hpl] at hlen
  obtain ⟨al, ab, hp⟩ := List.length_eq_two.mp hlen
  refine ⟨al, ?_⟩
  intro o hm
  exact H.sound _ _ hm d Γ al ns _ H.frame (Occ.operand hocc hb hp) hl

theorem finds_ty (I : InfraFor mode) {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame} {E : Elem}
    {cond : Expr} {m k : Nat} (hsound : SoundInFor mode c A Mi)
    {ts : List Thunk} {rs : List Place} {o : Outcome}
    (hts : ∀ t ∈ ts, ThunkTyFor mode c.prog A Φ t (.elem E) 0) (h : Finds c Mi op Φ cond k ts rs o) :
    OutcomeTyFor mode c.prog A Φ (.elem E) m o := by
  induction h with
  | nil => exact raise_ty _ _ _
  | isTrue hc hf =>
    rename_i k' t _ rt o
    exact outTy_mono I (I.forcesTyped c A Mi Φ t _ 0 rt o hsound hf (hts t (by simp))) (LengthMode.of_le (Nat.zero_le _))
  | isFalse hc hr ih =>
    exact ih (fun t ht => hts t (List.mem_cons_of_mem _ ht))
  | other hc hn => exact noValue_ty hn

theorem force_ty (I : InfraFor mode) {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame} {E : Elem}
    {m : Nat} (hsound : SoundInFor mode c A Mi) {t : Thunk} {rt : List Place} {o : Outcome}
    (ht : ThunkTyFor mode c.prog A Φ t (.elem E) 0) (hf : Forces Mi t rt o) :
    OutcomeTyFor mode c.prog A Φ (.elem E) m o :=
  outTy_mono I (I.forcesTyped c A Mi Φ t _ 0 rt o hsound hf ht) (LengthMode.of_le (Nat.zero_le _))

end FSeek

open FSeek

theorem soundFam_seek (I : InfraFor mode) : SoundFamFor mode Fam.seek := by
  intro c A L Mi Φ Γ ns d e a T rs o hfam hyp hocc hP hstep
  have hl := hocc.arity (LengthMode.structure_of_check hyp.setup).shaped
  cases hP with
  | find hl1 hc1 =>
    rename_i l cond E
    obtain ⟨al, hlo⟩ := seek_operand hyp hocc rfl rfl hl1
    cases hstep with
    | find hm hva hf =>
      have hv : ValTyFor mode c.prog A Φ _ (.list E) al.length := hlo _ hm
      exact finds_ty I hyp.sound (hv.elements hva).2 hf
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
    have hocc' : Occ c.prog A d Γ ns l al :=
      Occ.part hocc (by rw [hp]; simp [Expr.parts]) (by simp [Expr.bodyOp?])
        (by simp [Expr.IsGiven])
    cases hstep with
    | first hm hva hf =>
      have hv : ValTyFor mode c.prog A Φ _ (.list E) al.length :=
        hyp.sound _ _ hm d Γ al ns _ hyp.frame hocc' hl1
      exact force_ty I hyp.sound ((hv.elements hva).2 _ (by simp)) hf
    | firstEmpty hm _ => exact raise_ty _ _ _
    | firstNone hm hn => exact noValue_ty hn
  | last hl1 =>
    rename_i l E
    have hl2 : a.parts.length = 1 := hl
    obtain ⟨al, hp⟩ := List.length_eq_one_iff.mp hl2
    have hocc' : Occ c.prog A d Γ ns l al :=
      Occ.part hocc (by rw [hp]; simp [Expr.parts]) (by simp [Expr.bodyOp?])
        (by simp [Expr.IsGiven])
    cases hstep with
    | last hm hva ht hf =>
      have hv : ValTyFor mode c.prog A Φ _ (.list E) al.length :=
        hyp.sound _ _ hm d Γ al ns _ hyp.frame hocc' hl1
      exact force_ty I hyp.sound ((hv.elements hva).2 _ (List.mem_of_getLast? ht)) hf
    | lastEmpty hm _ => exact raise_ty _ _ _
    | lastNone hm hn => exact noValue_ty hn
  | top hl1 hc1 =>
    rename_i l n E
    have hl2 : a.parts.length = 2 := hl
    obtain ⟨al, an, hp⟩ := List.length_eq_two.mp hl2
    have hocc1 : Occ c.prog A d Γ ns l al :=
      Occ.part hocc (by rw [hp]; simp [Expr.parts]) (by simp [Expr.bodyOp?])
        (by simp [Expr.IsGiven])
    have hlen : mode.fits al.length a.length := LengthMode.of_bound hyp.setup fun bounded =>
      I.self_bound bounded hocc al an hp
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
      have hv1 := hyp.sound _ _ hm1 d Γ al ns _ hyp.frame hocc1 hl1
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
            obtain ⟨_, -, hf⟩ := Option.bind_eq_some_iff.mp hf
            obtain ⟨ts', hts', hf⟩ := Option.map_eq_some_iff.mp hf
            obtain ⟨hlt, hts⟩ := hv1.elements hts'
            split_ifs at hf
            · cases hf
              exact ValTy.list (LengthMode.trans (LengthMode.of_le (List.length_take_le' _ _)) (LengthMode.trans hlt hlen))
                (fun t ht => hts t (List.mem_of_mem_take ht))
            · cases hf; trivial
  | _ => exact hfam.elim

end Lemma.Ir
