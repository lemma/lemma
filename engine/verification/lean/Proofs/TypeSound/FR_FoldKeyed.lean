module
public import Proofs.OccurrenceShape
public import Proofs.TypeSound.Spec2
public import Proofs.TypeSound.Infra
public import Proofs.TypeSound.F_Fold
public import Proofs.TypeSound.F_Keyed
public import Proofs.TypeSound.FR_Read

/-! The framing lemma of the folds (`sum`, `product`) and of the keyed operations (`unique`,
`index`, `lookup`): the places that they read are places of the program in well-typed frames. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace FRFoldKeyed

/-- The place of a member of a well-typed instance is a place of the program in a well-typed frame. -/
theorem member_place (I : Infra) {c : Ctx} {A : Annotations}
    (hs : StructuralSetup c A) {i : Instance} (hi : InstTy c.prog A i) {D : Definition} {l : Nat}
    {m : MemberDecl} (hD : c.prog.definitions[i.definition]? = some D)
    (hm : D.member l = some m) : Framed c A ⟨i.frame l, m.expr⟩ := by
  have hmem : m ∈ D.members := List.mem_of_find?_eq_some hm
  have hlab : m.label = l := by
    have := List.find?_some hm
    simpa using this
  subst hlab
  obtain ⟨d', Γ', a', h1, h2, h3⟩ := framed_member_place I (hs).typed hi hD hmem
  exact ⟨d', Γ', a', h1, h2, h3⟩

/-- The places read when forcing a thunk of a type. -/
theorem forces_placed {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame} {t : Thunk} {T : Ty}
    {rt : List Place} {o : Outcome} (h : Forces Mi t rt o)
    (ht : ThunkTy c.prog A Φ t T) : ∀ r ∈ rt, Framed c A r := by
  cases h with
  | ready => simp
  | pending hm =>
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    cases ht with
    | pending hf' ho' ht' _ => exact ⟨_, _, _, hf', ho', _, ht'⟩

theorem mapM_mem {α β : Type} {f : α → Option β} {l : List α} {r : List β}
    (h : l.mapM f = some r) : ∀ y ∈ r, ∃ x ∈ l, f x = some y := by
  induction l generalizing r with
  | nil => simp at h; subst h; simp
  | cons a l ih =>
    simp only [List.mapM_cons] at h
    cases hfa : f a with
    | none => rw [hfa] at h; simp at h
    | some b =>
      rw [hfa] at h
      cases hr : l.mapM f with
      | none => rw [hr] at h; simp at h
      | some r' =>
        rw [hr] at h
        simp at h
        subst h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨a, by simp, hfa⟩
        · obtain ⟨x, hx, hf⟩ := ih hr y hy
          exact ⟨x, List.mem_cons_of_mem _ hx, hf⟩

/-- The places of the members of the key of a well-typed instance. -/
theorem keyPlaces_placed (I : Infra) {c : Ctx} {A : Annotations}
    (hS : StructuralSetup c A) {j : Instance} (hj : InstTy c.prog A j) {ps : List Place}
    (hp : keyPlaces c.prog j = some ps) : ∀ r ∈ ps, Framed c A r := by
  intro r hr
  simp only [keyPlaces] at hp
  cases hD : c.prog.definitions[j.definition]? with
  | none => rw [hD] at hp; simp at hp
  | some D =>
    rw [hD] at hp
    simp only [Option.bind_some] at hp
    obtain ⟨l, -, hl⟩ := mapM_mem hp r hr
    cases hm : D.member l with
    | none => rw [hm] at hl; simp at hl
    | some m =>
      rw [hm] at hl
      simp only [Option.map_some, Option.some.injEq] at hl
      subst hl
      exact member_place I hS hj hD hm

/-- The places that `Keys` reads. -/
theorem keys_placed (I : Infra) {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame}
    (hS : StructuralSetup c A) (hSd : SoundIn c A Mi) {E : Elem} {s : Finset Nat}
    (hs : E.instDefs = some s) {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (hts : ∀ t ∈ ts, ThunkTy c.prog A Φ t (.elem E)) (h : Keys c Mi ts rs os) :
    ∀ r ∈ rs, Framed c A r := by
  induction h with
  | nil => simp
  | @cons t rest j ps rt rr oks os hf hp hkp hr ih =>
    have hts' : ∀ t' ∈ rest, ThunkTy c.prog A Φ t' (.elem E) :=
      fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')
    have ht := hts t (by simp)
    have hty := I.forcesTyped c A Mi Φ t (.elem E) rt _ hSd hf ht
    obtain ⟨hj, -⟩ := FKeyed.valty_inst hty hs
    intro r hr'
    rcases List.mem_append.mp hr' with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact forces_placed hf ht r h2
      · exact keyPlaces_placed I hS hj hp r h2
    · exact ih hts' r h1
  | @none t rest o rt rr os hf hn hr ih =>
    have hts' : ∀ t' ∈ rest, ThunkTy c.prog A Φ t' (.elem E) :=
      fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')
    intro r hr'
    rcases List.mem_append.mp hr' with h1 | h1
    · exact forces_placed hf (hts t (by simp)) r h1
    · exact ih hts' r h1

/-- A part of an expression, in the same frame. -/
theorem part_placed {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame}
    {Γ : Scope} {d : Nat} {e : Expr} {a : Ann} {ps : List Expr}
    (H : LocalHyp c A Mi Φ Γ) (ho : Occ c.prog A d Γ e a) (hps : e.parts = ps)
    (hl : a.parts.length = ps.length) (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) {x : Expr}
    (hx : x ∈ ps) {T : Ty} (hT : Typed c.prog Γ x T) : Framed c A ⟨Φ, x⟩ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hp : (ps[i], a.parts[i]'(by omega)) ∈ e.parts.zip a.parts := by
    subst hps
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp; omega, by simp⟩
  exact ⟨d, Γ, _, H.frame, Occ.part ho hp hn hg, T, hT⟩

/-- The places a fold reads. -/
theorem fold_placed (I : Infra) {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame}
    {Γ : Scope} {d : Nat} {e l b : Expr} {a al ab : Ann} {E : Elem}
    (H : LocalHyp c A Mi Φ Γ) (hocc : Occ c.prog A d Γ e a)
    (hbo : e.bodyOp? = some (l, b)) (hp : a.parts = [al, ab])
    (hlT : Typed c.prog Γ l (.list E)) {T₀ : Ty} (hbT : Typed c.prog (Γ.push (.elem E)) b T₀)
    {ts : List Thunk} {v : Value}
    (hl : Mi ⟨Φ, l⟩ = some (.val v)) (hva : v.asList? = some ts) :
    ∀ r ∈ ⟨Φ, l⟩ :: elementPlaces e Φ ts b, Framed c A r := by
  have hbw : ∀ T' ∈ Γ.binders, T'.WF c.prog Γ.definition := by
    cases H.frame with
    | mk hw' _ _ _ _ => exact hw'
  have hwE : Ty.WF c.prog Γ.definition (.elem E) :=
    (H.setup).typed.expression_wf (T := .list E) hbw hlT
  have hoccl : Occ c.prog A d Γ l al := Occ.operand hocc hbo hp
  have hoccb : Occ c.prog A d (Γ.push (.elem E)) b ab := Occ.body hocc hbo hp hlT hbT
  have hv := H.sound _ _ hl d Γ al (.list E) H.frame hoccl hlT
  have hv' : ValTy c.prog A Φ v (.list E) := hv
  have hth : ∀ t ∈ ts, ThunkTy c.prog A Φ t (.elem E) :=
    hv'.elements hva
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨d, Γ, al, H.frame, hoccl, _, hlT⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hr
    have hfr := I.frameExtend c.prog A Φ Γ e ts[i] (.elem E) (i + 1) H.frame
      (hth _ (List.getElem_mem hi)) hwE
    exact ⟨d, _, ab, hfr, hoccb, _, hbT⟩

end FRFoldKeyed

theorem framedFam_fold (I : Infra) : FramedFam Fam.fold := by
  intro c A Mi Φ Γ d e a T rs o hfam hyp hocc hP hstep r hr
  have hl := hocc.arity (hyp.setup).shaped
  have hl2 : a.parts.length = 2 := by
    cases e <;> simp [Fam.fold, Expr.parts] at hfam hl ⊢ <;> omega
  obtain ⟨al, ab, hp⟩ : ∃ al ab, a.parts = [al, ab] := by
    match h : a.parts, hl2 with
    | [x, y], _ => exact ⟨x, y, rfl⟩
  cases hP with
  | sum hlT hbT hT hw =>
    cases hstep with
    | sum hlm hva h ho =>
      exact FRFoldKeyed.fold_placed I hyp hocc (by rfl) hp hlT hbT hlm hva r hr
    | sumNone hlm hn =>
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨d, Γ, al, hyp.frame, Occ.operand hocc (by rfl) hp, _, hlT⟩
  | product hlT hbT hT =>
    cases hstep with
    | product hlm hva h ho =>
      exact FRFoldKeyed.fold_placed I hyp hocc (by rfl) hp hlT hbT hlm hva r hr
    | productNone hlm hn =>
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨d, Γ, al, hyp.frame, Occ.operand hocc (by rfl) hp, _, hlT⟩
  | _ => exact hfam.elim

theorem framedFam_keyed (I : Infra) : FramedFam Fam.keyed := by
  intro c A Mi Φ Γ d e a T rs o hfam hL hocc hP hstep r hr
  have hS := hL.setup
  have hlen := hocc.arity (hS).shaped
  cases e with
  | unique l =>
    cases hP with
    | unique hl hs hk =>
      obtain ⟨al, hap⟩ := List.length_eq_one_iff.mp (by simpa [Expr.parts] using hlen)
      have hocl : Occ c.prog A d Γ l al :=
        Occ.part hocc (by rw [hap]; simp [Expr.parts]) (by simp [Expr.bodyOp?])
          (by simp [Expr.IsGiven])
      cases hstep with
      | unique hlm hva h ho =>
        have hts := FKeyed.operand_list hL hocc rfl hap rfl (by simp [Expr.IsGiven]) hl hlm hva
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨d, Γ, al, hL.frame, hocl, _, hl⟩
        · exact FRFoldKeyed.keys_placed I hS hL.sound hs hts h r hr
      | uniqueNone hlm hn =>
        simp only [List.mem_singleton] at hr
        subst hr
        exact ⟨d, Γ, al, hL.frame, hocl, _, hl⟩
  | index l =>
    cases hP with
    | index hl hs hk hw =>
      obtain ⟨al, hap⟩ := List.length_eq_one_iff.mp (by simpa [Expr.parts] using hlen)
      have hocl : Occ c.prog A d Γ l al :=
        Occ.part hocc (by rw [hap]; simp [Expr.parts]) (by simp [Expr.bodyOp?])
          (by simp [Expr.IsGiven])
      cases hstep with
      | index hlm hva h ho =>
        have hts := FKeyed.operand_list hL hocc rfl hap rfl (by simp [Expr.IsGiven]) hl hlm hva
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨d, Γ, al, hL.frame, hocl, _, hl⟩
        · exact FRFoldKeyed.keys_placed I hS hL.sound hs hts h r hr
      | indexNone hlm hn =>
        simp only [List.mem_singleton] at hr
        subst hr
        exact ⟨d, Γ, al, hL.frame, hocl, _, hl⟩
  | lookup t ks =>
    cases hP with
    | lookup ht hl hk hw =>
      have hlen' : a.parts.length = (t :: ks).length := by simpa [Expr.parts] using hlen
      cases hstep with
      | lookup h ho =>
        have hr' := hr
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact FRFoldKeyed.part_placed hL hocc (ps := t :: ks) rfl hlen' (by simp [Expr.bodyOp?])
            (by simp [Expr.IsGiven]) (by simp) ht
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr'
          obtain ⟨q, hq⟩ := FKeyed.exists_mem_zip hl.symm hx
          exact FRFoldKeyed.part_placed hL hocc (ps := t :: ks) rfl hlen' (by simp [Expr.bodyOp?])
            (by simp [Expr.IsGiven]) (List.mem_cons_of_mem _ hx) (hk _ hq)
  | _ => exact hfam.elim

end Lemma.Ir
