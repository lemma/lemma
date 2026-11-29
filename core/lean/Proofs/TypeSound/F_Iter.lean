module
public import Proofs.TypeSound.Infra

/-! Local soundness of the list operators with a body: `map`, `filter` and `sort` (`CORE.md` 7.10,
7.13). -/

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
  · unfold Outcome.needed violationOf at h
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
theorem body_frame (I : Infra) {op : Expr} {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame}
    {Γ : Scope} {ns : List Nat} {l : Expr} {E : Elem} {ts : List Thunk} {n : Nat} {v : Value}
    (H : LocalHyp c A L Mi Φ Γ ns) (hl : Typed c.prog Γ l (.list E))
    (hv : ValTy c.prog A Φ v (.list E) n) (hva : v.asList? = some ts) :
    ∀ t ∈ ts, ∀ j, FrameTy c.prog A (Φ.extend op t j) (Γ.push (.elem E)) (0 :: ns) := by
  intro t ht j
  obtain ⟨u, hu, -, h⟩ := hv.asList
  rw [hva] at hu
  cases hu
  have hw : Ty.WF c.prog Γ.definition (.list E) := by
    refine I.typedWF c A L Γ l _ H.setup ?_ hl
    cases H.frame with
    | mk hw _ _ _ _ _ => exact hw
  exact I.frameExtend c.prog A Φ Γ ns op t (.elem E) 0 j H.frame (h t ht) hw

/-- The elements of the operand, kept, sorted or mapped, are typed as the operand's elements. -/
theorem operand_list {c : Ctx} {A : Annotations} {Φ : Frame} {E : Elem} {ts : List Thunk} {n : Nat}
    {v : Value} (hv : ValTy c.prog A Φ v (.list E) n) (hva : v.asList? = some ts) :
    ts.length ≤ n ∧ ∀ t ∈ ts, ThunkTy c.prog A Φ t (.elem E) 0 :=
  hv.elements hva

/-- A list of elements of the operand, within the length of the operand, is typed as it. -/
theorem sub_list {c : Ctx} {A : Annotations} {Φ : Frame} {E : Elem} {ts us : List Thunk}
    {n m : Nat} {v : Value} (hv : ValTy c.prog A Φ v (.list E) n) (hva : v.asList? = some ts)
    (hsub : ∀ t ∈ us, t ∈ ts)
    (hlen : us.length ≤ ts.length) (hnm : n ≤ m) : ValTy c.prog A Φ (.list us) (.list E) m := by
  obtain ⟨h1, h2⟩ := operand_list hv hva
  exact ValTy.list (by omega) fun t ht => h2 t (hsub t ht)

/-- An outcome that is no value has every type. -/
theorem noValue_ty {P : Program} {A : Annotations} {Φ : Frame} {T : Ty} {n : Nat}
    {o : Outcome} (hn : o.NoValue) : OutcomeTy P A Φ T n o := by
  cases o with
  | val v => exact (hn v rfl).elim
  | violation => trivial

theorem soundFam_iter (I : Infra) : SoundFam Fam.iter := by
  intro c A L Mi Φ Γ ns d e a T rs o hfam hyp hocc hP hstep
  obtain ⟨F, b, hlong⟩ := I.occLong c A L d Γ ns e a hyp.setup hocc
  cases hlong with
  | node hl hloc hparts =>
  have hself := hloc.2
  have hl2 : a.parts.length = 2 := by
    rw [hl]; cases e <;> simp_all [Fam.iter, Expr.parts]
  obtain ⟨al, ax, hp⟩ := List.length_eq_two.mp hl2
  cases hP with
  | map hl' hb' =>
    rename_i l bd E E'
    have hbo : (Expr.map l bd).bodyOp? = some (l, bd) := rfl
    have hocL : Occ c.prog A d Γ ns l al := Occ.operand hocc hbo hp
    have hlen : ∀ x y, a.parts = [x, y] → x.length ≤ a.length := hself
    have hal : al.length ≤ a.length := hlen al ax hp
    cases hstep with
    | map hm hva =>
      rename_i ts
      have hv : ValTy c.prog A Φ _ (.list E) al.length :=
        hyp.sound _ _ hm d Γ al ns _ hyp.frame hocL hl'
      obtain ⟨h1, h2⟩ := operand_list hv hva
      refine ValTy.list (by simpa using le_trans h1 hal) ?_
      intro t' ht'
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ht'
      refine ThunkTy.pending (body_frame I hyp hl' hv hva _ (List.getElem_mem hi) (i + 1))
        (Occ.body hocc hbo hp hl' hb') hb'
        (fun h => absurd h (by simp [Ty.IsSeq])) ⟨Ty.Sub.refl _, ?_⟩
      rintro ⟨D, hD⟩
      rcases hD with hD | hD
      · cases hD; rfl
      · cases hD
    | mapNone hm hn => exact noValue_ty hn
  | filter hl' hc' =>
    rename_i l cd E
    have hbo : (Expr.filter l cd).bodyOp? = some (l, cd) := rfl
    have hocL : Occ c.prog A d Γ ns l al := Occ.operand hocc hbo hp
    have hlen : ∀ x y, a.parts = [x, y] → x.length ≤ a.length := hself
    have hal : al.length ≤ a.length := hlen al ax hp
    cases hstep with
    | filter hm hva _ hs =>
      rename_i ts os _ _
      have hv : ValTy c.prog A Φ _ (.list E) al.length :=
        hyp.sound _ _ hm d Γ al ns _ hyp.frame hocL hl'
      rcases strict_cases hs with ⟨S, hS, rfl⟩ | ⟨vs, -, hvs⟩
      · trivial
      · cases hvs
        exact sub_list hv hva (fun t ht => keep_mem ht) (keep_length ts vs) hal
    | filterNone hm hn => exact noValue_ty hn
  | sort hl' hk' ho' =>
    rename_i l ky E K dir
    have hbo : (Expr.sort l ky dir).bodyOp? = some (l, ky) := rfl
    have hocL : Occ c.prog A d Γ ns l al := Occ.operand hocc hbo hp
    have hlen : ∀ x y, a.parts = [x, y] → x.length ≤ a.length := hself
    have hal : al.length ≤ a.length := hlen al ax hp
    cases hstep with
    | sort hm hva _ hs =>
      rename_i ts os _ _
      have hv : ValTy c.prog A Φ _ (.list E) al.length :=
        hyp.sound _ _ hm d Γ al ns _ hyp.frame hocL hl'
      rcases strict_cases hs with ⟨S, hS, rfl⟩ | ⟨vs, -, hvs⟩
      · trivial
      · cases hvs
        exact sub_list hv hva (fun t ht => sortThunks_mem ht)
          (sortThunks_length _ ts vs) hal
    | sortNone hm hn => exact noValue_ty hn
  | _ => exact hfam.elim

end FIter

theorem soundFam_iter (I : Infra) : SoundFam Fam.iter := FIter.soundFam_iter I

end Lemma.Ir
