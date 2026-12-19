module
public import Proofs.OccurrenceShape
public import Proofs.TypeSound.P_TypedWF
public import Proofs.TypeSound.Infra

/-! Local soundness of the list operators with a body: `map`, `filter` and `sort`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace FIter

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

/-- The kept elements are elements. -/
theorem keep_mem {ts : List Thunk} {vs : List Value} {t : Thunk} (h : t ∈ keep ts vs) :
    t ∈ ts := by
  unfold keep at h
  obtain ⟨p, hp, hq⟩ := List.mem_filterMap.mp h
  split at hq
  · cases hq
    exact (List.of_mem_zip hp).1
  · cases hq

theorem keep_length (ts : List Thunk) (vs : List Value) : (keep ts vs).length ≤ ts.length := by
  unfold keep
  refine le_trans (List.length_filterMap_le _ _) ?_
  simp [List.length_zip]

theorem insertStable_perm (desc : Bool) (x : Value × Thunk) (l : List (Value × Thunk)) :
    (insertStable desc x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertStable
    split_ifs
    · exact ((List.Perm.cons y ih).trans (List.Perm.swap x y ys))
    · exact List.Perm.refl _
    · exact ((List.Perm.cons y ih).trans (List.Perm.swap x y ys))
    · exact List.Perm.refl _

theorem foldl_insert_perm (desc : Bool) (xs acc : List (Value × Thunk)) :
    (xs.foldl (fun a x => insertStable desc x a) acc).Perm (xs.reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact (ih _).trans (List.Perm.append_left _ (insertStable_perm desc x acc))

theorem sortThunks_mem {desc : Bool} {ts : List Thunk} {ks : List Value} {t : Thunk}
    (h : t ∈ sortThunks desc ts ks) : t ∈ ts := by
  unfold sortThunks at h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  have := (foldl_insert_perm desc (ks.zip ts) []).mem_iff.mp hp
  simp only [List.append_nil, List.mem_reverse] at this
  exact (List.of_mem_zip this).2

theorem sortThunks_length (desc : Bool) (ts : List Thunk) (ks : List Value) :
    (sortThunks desc ts ks).length ≤ ts.length := by
  unfold sortThunks
  rw [List.length_map, (foldl_insert_perm desc (ks.zip ts) []).length_eq]
  simp [List.length_zip]

/-- The frame of an element of the operand of an operator with a body. -/
theorem body_frame_of_typed (I : Infra) {op : Expr} {c : Ctx} {A : Annotations} {Φ : Frame}
    {Γ : Scope} {l : Expr} {E : Elem} {ts : List Thunk} {v : Value}
    (typed : WellTyped c.prog A) (frame : FrameTy c.prog A Φ Γ) (hl : Typed c.prog Γ l (.list E))
    (hv : ValTy c.prog A Φ v (.list E)) (hva : v.asList? = some ts) :
    ∀ t ∈ ts, ∀ j, FrameTy c.prog A (Φ.extend op t j) (Γ.push (.elem E)) := by
  intro t ht j
  obtain ⟨u, hu, h⟩ := hv.asList
  rw [hva] at hu
  cases hu
  have hw : Ty.WF c.prog Γ.definition (.list E) := by
    refine typed.expression_wf ?_ hl
    cases frame with
    | mk hw _ _ _ _ => exact hw
  exact I.frameExtend c.prog A Φ Γ op t (.elem E) j frame (h t ht) hw

theorem body_frame (I : Infra) {op : Expr} {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame}
    {Γ : Scope} {l : Expr} {E : Elem} {ts : List Thunk} {v : Value}
    (H : LocalHyp c A Mi Φ Γ) (hl : Typed c.prog Γ l (.list E))
    (hv : ValTy c.prog A Φ v (.list E)) (hva : v.asList? = some ts) :
    ∀ t ∈ ts, ∀ j, FrameTy c.prog A (Φ.extend op t j) (Γ.push (.elem E)) :=
  body_frame_of_typed I (H.setup).typed H.frame hl hv hva

/-- The elements of the operand, kept, sorted or mapped, are typed as the operand's elements. -/
theorem operand_list {c : Ctx} {A : Annotations} {Φ : Frame} {E : Elem} {ts : List Thunk}
    {v : Value} (hv : ValTy c.prog A Φ v (.list E)) (hva : v.asList? = some ts) :
    ∀ t ∈ ts, ThunkTy c.prog A Φ t (.elem E) :=
  hv.elements hva

/-- A list of elements of the operand is typed as it. -/
theorem sub_list {c : Ctx} {A : Annotations} {Φ : Frame} {E : Elem} {ts us : List Thunk}
    {v : Value} (hv : ValTy c.prog A Φ v (.list E)) (hva : v.asList? = some ts)
    (hsub : ∀ t ∈ us, t ∈ ts) : ValTy c.prog A Φ (.list us) (.list E) :=
  ValTy.list fun t ht => operand_list hv hva t (hsub t ht)

/-- An outcome that is no value has every type. -/
theorem noValue_ty {P : Program} {A : Annotations} {Φ : Frame} {T : Ty}
    {o : Outcome} (hn : o.NoValue) : OutcomeTy P A Φ T o := by
  cases o with
  | val v => exact (hn v rfl).elim
  | violation => trivial

theorem soundFam_iter (I : Infra) : SoundFam Fam.iter := by
  intro c A Mi Φ Γ d e a T rs o hfam hyp hocc hP hstep
  have hl := hocc.arity (hyp.setup).shaped
  have hl2 : a.parts.length = 2 := by
    rw [hl]; cases e <;> simp_all [Fam.iter, Expr.parts]
  obtain ⟨al, ax, hp⟩ := List.length_eq_two.mp hl2
  cases hP with
  | map hl' hb' =>
    rename_i l bd E E'
    have hbo : (Expr.map l bd).bodyOp? = some (l, bd) := rfl
    have hocL : Occ c.prog A d Γ l al := Occ.operand hocc hbo hp
    cases hstep with
    | map hm hva =>
      rename_i ts
      have hv : ValTy c.prog A Φ _ (.list E) :=
        hyp.sound _ _ hm d Γ al _ hyp.frame hocL hl'
      refine ValTy.list ?_
      intro t' ht'
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ht'
      refine ThunkTy.pending (body_frame I hyp hl' hv hva _ (List.getElem_mem hi) (i + 1))
        (Occ.body hocc hbo hp hl' hb') hb' ⟨Ty.Sub.refl _, ?_⟩
      rintro ⟨D, hD⟩
      rcases hD with hD | hD
      · cases hD; rfl
      · cases hD
    | mapNone hm hn => exact noValue_ty hn
  | filter hl' hc' =>
    rename_i l cd E
    have hbo : (Expr.filter l cd).bodyOp? = some (l, cd) := rfl
    have hocL : Occ c.prog A d Γ l al := Occ.operand hocc hbo hp
    cases hstep with
    | filter hm hva _ hs =>
      rename_i ts os _ _
      have hv : ValTy c.prog A Φ _ (.list E) :=
        hyp.sound _ _ hm d Γ al _ hyp.frame hocL hl'
      rcases strict_cases hs with ⟨S, hS, rfl⟩ | ⟨vs, -, hvs⟩
      · trivial
      · cases hvs
        exact sub_list hv hva (fun t ht => keep_mem ht)
    | filterNone hm hn => exact noValue_ty hn
  | sort hl' hk' ho' =>
    rename_i l ky E K dir
    have hbo : (Expr.sort l ky dir).bodyOp? = some (l, ky) := rfl
    have hocL : Occ c.prog A d Γ l al := Occ.operand hocc hbo hp
    cases hstep with
    | sort hm hva _ hs =>
      rename_i ts os _ _
      have hv : ValTy c.prog A Φ _ (.list E) :=
        hyp.sound _ _ hm d Γ al _ hyp.frame hocL hl'
      rcases strict_cases hs with ⟨S, hS, rfl⟩ | ⟨vs, -, hvs⟩
      · trivial
      · cases hvs
        exact sub_list hv hva (fun t ht => sortThunks_mem ht)
    | sortNone hm hn => exact noValue_ty hn
  | _ => exact hfam.elim

end FIter

theorem soundFam_iter (I : Infra) : SoundFam Fam.iter := FIter.soundFam_iter I

end Lemma.Ir
