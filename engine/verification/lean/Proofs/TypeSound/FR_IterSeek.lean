module
public import Proofs.TypeSound.Spec2
public import Proofs.TypeSound.Infra
public import Proofs.TypeSound.F_Iter
public import Proofs.TypeSound.F_Seek

/-! The framing lemma of the list operators with a body and of the forms that seek in a list. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace FRIterSeek

/-- A place of the program in a well-typed frame, with a typed expression. -/
def Framed (c : Ctx) (A : Annotations) (r : Place) : Prop :=
  ∃ (d' : Nat) (Γ' : Scope) (a' : Ann) (ns' : List Nat),
    FrameTy c.prog A r.frame Γ' ns' ∧ Occ c.prog A d' Γ' ns' r.expr a' ∧
    ∃ T', Typed c.prog Γ' r.expr T'

theorem elementPlaces_mem {op : Expr} {Φ : Frame} {ts : List Thunk} {e : Expr} {r : Place}
    (h : r ∈ elementPlaces op Φ ts e) : ∃ t ∈ ts, ∃ j, r = ⟨Φ.extend op t j, e⟩ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp h
  exact ⟨ts[i], List.getElem_mem hi, i + 1, rfl⟩

theorem getJunction_sub {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) : ∀ r ∈ rs, r ∈ ps := by
  induction h with
  | nil => simp
  | hit _ _ => intro r hr; simp at hr; simp [hr]
  | next _ _ _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih r hr)

/-- The places read to force a typed thunk are framed. -/
theorem forces_framed {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame} {t : Thunk} {T : Ty}
    {n : Nat} {rt : List Place} {o : Outcome} (ht : ThunkTy c.prog A Φ t T n)
    (hf : Forces Mi t rt o) : ∀ r ∈ rt, Framed c A r := by
  intro r hr
  cases hf with
  | ready => simp at hr
  | pending _ =>
    simp only [List.mem_singleton] at hr
    subst hr
    cases ht with
    | pending hf' ho' ht' _ _ => exact ⟨_, _, _, _, hf', ho', _, ht'⟩

/-- The operand place of an operator with a body is framed. -/
theorem operand_framed {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame}
    {Γ : Scope} {ns : List Nat} {d : Nat} {e l x : Expr} {a al ax : Ann} {E : Elem}
    (H : LocalHyp c A L Mi Φ Γ ns) (ho : Occ c.prog A d Γ ns e a) (hb : e.bodyOp? = some (l, x))
    (hp : a.parts = [al, ax]) (hl : Typed c.prog Γ l (.list E)) : Framed c A ⟨Φ, l⟩ :=
  ⟨d, Γ, al, ns, H.frame, Occ.operand ho hb hp, _, hl⟩

/-- The body places of the elements of the operand are framed. -/
theorem body_framed (I : Infra) {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame}
    {Γ : Scope} {ns : List Nat} {d : Nat} {e l x : Expr} {a al ax : Ann} {E : Elem} {T : Ty}
    {ts : List Thunk} {n : Nat} {v : Value}
    (H : LocalHyp c A L Mi Φ Γ ns) (ho : Occ c.prog A d Γ ns e a) (hb : e.bodyOp? = some (l, x))
    (hp : a.parts = [al, ax]) (hl : Typed c.prog Γ l (.list E))
    (hv : ValTy c.prog A Φ v (.list E) n) (hva : v.asList? = some ts) (hx : Typed c.prog (Γ.push (.elem E)) x T) :
    ∀ t ∈ ts, ∀ j, Framed c A ⟨Φ.extend op t j, x⟩ := by
  intro t ht j
  exact ⟨d, Γ.push (.elem E), ax, 0 :: ns, FIter.body_frame I H hl hv hva t ht j,
    Occ.body ho hb hp hl hx, _, hx⟩

/-- The operand of a family with one part is an occurrence. -/
theorem part_occ {c : Ctx} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat} {e : Expr}
    {a : Ann} {l : Expr} {al : Ann} (hocc : Occ c.prog A d Γ ns e a) (hp : a.parts = [al])
    (hpart : e.parts = [l]) (hb : e.bodyOp? = none) (hg : ¬ e.IsGiven) :
    Occ c.prog A d Γ ns l al :=
  Occ.part hocc (by rw [hp, hpart]; simp) hb hg

/-- The places a search reads: the condition at an element, or a place to force an element. -/
theorem finds_places {c : Ctx} {Mi : Memo} {Φ : Frame} {cond : Expr} {k : Nat} {ts : List Thunk}
    {rs : List Place} {o : Outcome} (h : Finds c Mi op Φ cond k ts rs o) :
    ∀ r ∈ rs, (∃ t ∈ ts, ∃ j, r = ⟨Φ.extend op t j, cond⟩) ∨
      ∃ t ∈ ts, ∃ rt o', Forces Mi t rt o' ∧ r ∈ rt := by
  induction h with
  | nil => simp
  | @isTrue k t rest rt o hc hf =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Or.inl ⟨t, List.mem_cons_self, k, rfl⟩
    · exact Or.inr ⟨t, List.mem_cons_self, rt, o, hf, hr⟩
  | @isFalse k t rest rs' o hc hr' ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Or.inl ⟨t, List.mem_cons_self, k, rfl⟩
    · rcases ih r hr with ⟨t', ht', j, e⟩ | ⟨t', ht', rest'⟩
      · exact Or.inl ⟨t', List.mem_cons_of_mem _ ht', j, e⟩
      · exact Or.inr ⟨t', List.mem_cons_of_mem _ ht', rest'⟩
  | @other k t rest o hc hn =>
    intro r hr
    simp only [List.mem_singleton] at hr
    exact Or.inl ⟨t, List.mem_cons_self, k, hr⟩

end FRIterSeek

open FRIterSeek

theorem framedFam_iter (I : Infra) : FramedFam Fam.iter := by
  intro c A L Mi Φ Γ ns d e a T rs o hfam hyp hocc hP hstep r hr
  obtain ⟨F, b, hlong⟩ := I.occLong c A L d Γ ns e a hyp.setup hocc
  cases hlong with
  | node hl hloc hparts =>
  have hl2 : a.parts.length = 2 := by
    rw [hl]; cases e <;> simp_all [Fam.iter, Expr.parts]
  obtain ⟨al, ax, hp⟩ := List.length_eq_two.mp hl2
  cases hP with
  | map hl' hb' =>
    rename_i l bd E E'
    have hbo : (Expr.map l bd).bodyOp? = some (l, bd) := rfl
    cases hstep with
    | map hm =>
      simp only [List.mem_singleton] at hr
      subst hr
      exact operand_framed hyp hocc hbo hp hl'
    | mapNone hm hn =>
      simp only [List.mem_singleton] at hr
      subst hr
      exact operand_framed hyp hocc hbo hp hl'
  | filter hl' hc' =>
    rename_i l cd E
    have hbo : (Expr.filter l cd).bodyOp? = some (l, cd) := rfl
    cases hstep with
    | filter hm hva hG hs =>
      rename_i ts os
      have hv : ValTy c.prog A Φ _ (.list E) al.length :=
        hyp.sound _ _ hm d Γ al ns _ hyp.frame (Occ.operand hocc hbo hp) hl'
      rcases List.mem_cons.mp hr with rfl | hr
      · exact operand_framed hyp hocc hbo hp hl'
      · obtain ⟨t, ht, j, rfl⟩ := elementPlaces_mem hr
        exact body_framed I hyp hocc hbo hp hl' hv hva hc' t ht j
    | filterNone hm hn =>
      simp only [List.mem_singleton] at hr
      subst hr
      exact operand_framed hyp hocc hbo hp hl'
  | sort hl' hk' ho' =>
    rename_i l ky E K dir
    have hbo : (Expr.sort l ky dir).bodyOp? = some (l, ky) := rfl
    cases hstep with
    | sort hm hva hG hs =>
      rename_i ts os
      have hv : ValTy c.prog A Φ _ (.list E) al.length :=
        hyp.sound _ _ hm d Γ al ns _ hyp.frame (Occ.operand hocc hbo hp) hl'
      rcases List.mem_cons.mp hr with rfl | hr
      · exact operand_framed hyp hocc hbo hp hl'
      · obtain ⟨t, ht, j, rfl⟩ := elementPlaces_mem hr
        exact body_framed I hyp hocc hbo hp hl' hv hva hk' t ht j
    | sortNone hm hn =>
      simp only [List.mem_singleton] at hr
      subst hr
      exact operand_framed hyp hocc hbo hp hl'
  | _ => exact hfam.elim

theorem framedFam_seek (I : Infra) : FramedFam Fam.seek := by
  intro c A L Mi Φ Γ ns d e a T rs o hfam hyp hocc hP hstep r hr
  obtain ⟨F, b, hlong⟩ := I.occLong c A L d Γ ns e a hyp.setup hocc
  cases hlong with
  | node hl hloc hparts =>
  cases hP with
  | find hl1 hc1 =>
    rename_i l cond E
    have hbo : (Expr.find l cond).bodyOp? = some (l, cond) := rfl
    have hl2 : a.parts.length = 2 := hl
    obtain ⟨al, ab, hp⟩ := List.length_eq_two.mp hl2
    cases hstep with
    | find hm hva hf =>
      rename_i ts rs'
      have hv : ValTy c.prog A Φ _ (.list E) al.length :=
        hyp.sound _ _ hm d Γ al ns _ hyp.frame (Occ.operand hocc hbo hp) hl1
      rcases List.mem_cons.mp hr with rfl | hr
      · exact operand_framed hyp hocc hbo hp hl1
      · rcases finds_places hf r hr with ⟨t, ht, j, rfl⟩ | ⟨t, ht, rt, o', hF, hrt⟩
        · exact body_framed I hyp hocc hbo hp hl1 hv hva hc1 t ht j
        · exact forces_framed ((FIter.operand_list hv hva).2 t ht) hF r hrt
    | findNone hm hn =>
      simp only [List.mem_singleton] at hr
      subst hr
      exact operand_framed hyp hocc hbo hp hl1
  | any hl1 hc1 =>
    rename_i l cond E
    have hbo : (Expr.any l cond).bodyOp? = some (l, cond) := rfl
    have hl2 : a.parts.length = 2 := hl
    obtain ⟨al, ab, hp⟩ := List.length_eq_two.mp hl2
    cases hstep with
    | any hm hva hg =>
      rename_i ts rs' os' hj
      have hv : ValTy c.prog A Φ _ (.list E) al.length :=
        hyp.sound _ _ hm d Γ al ns _ hyp.frame (Occ.operand hocc hbo hp) hl1
      rcases List.mem_cons.mp hr with rfl | hr
      · exact operand_framed hyp hocc hbo hp hl1
      · obtain ⟨t, ht, j, rfl⟩ := elementPlaces_mem (getJunction_sub hg r hr)
        exact body_framed I hyp hocc hbo hp hl1 hv hva hc1 t ht j
    | anyNone hm hn =>
      simp only [List.mem_singleton] at hr
      subst hr
      exact operand_framed hyp hocc hbo hp hl1
  | all hl1 hc1 =>
    rename_i l cond E
    have hbo : (Expr.all l cond).bodyOp? = some (l, cond) := rfl
    have hl2 : a.parts.length = 2 := hl
    obtain ⟨al, ab, hp⟩ := List.length_eq_two.mp hl2
    cases hstep with
    | all hm hva hg =>
      rename_i ts rs' os' hj
      have hv : ValTy c.prog A Φ _ (.list E) al.length :=
        hyp.sound _ _ hm d Γ al ns _ hyp.frame (Occ.operand hocc hbo hp) hl1
      rcases List.mem_cons.mp hr with rfl | hr
      · exact operand_framed hyp hocc hbo hp hl1
      · obtain ⟨t, ht, j, rfl⟩ := elementPlaces_mem (getJunction_sub hg r hr)
        exact body_framed I hyp hocc hbo hp hl1 hv hva hc1 t ht j
    | allNone hm hn =>
      simp only [List.mem_singleton] at hr
      subst hr
      exact operand_framed hyp hocc hbo hp hl1
  | first hl1 =>
    rename_i l E
    have hl2 : a.parts.length = 1 := hl
    obtain ⟨al, hp⟩ := List.length_eq_one_iff.mp hl2
    have hocc' : Occ c.prog A d Γ ns l al :=
      part_occ hocc hp rfl rfl (by simp [Expr.IsGiven])
    cases hstep with
    | first hm hva hf =>
      have hv := hyp.sound _ _ hm d Γ al ns _ hyp.frame hocc' hl1
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨d, Γ, al, ns, hyp.frame, hocc', _, hl1⟩
      · exact forces_framed ((FIter.operand_list hv hva).2 _ (by simp)) hf r hr
    | firstEmpty hm _ =>
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨d, Γ, al, ns, hyp.frame, hocc', _, hl1⟩
    | firstNone hm hn =>
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨d, Γ, al, ns, hyp.frame, hocc', _, hl1⟩
  | last hl1 =>
    rename_i l E
    have hl2 : a.parts.length = 1 := hl
    obtain ⟨al, hp⟩ := List.length_eq_one_iff.mp hl2
    have hocc' : Occ c.prog A d Γ ns l al :=
      part_occ hocc hp rfl rfl (by simp [Expr.IsGiven])
    cases hstep with
    | last hm hva ht hf =>
      have hv := hyp.sound _ _ hm d Γ al ns _ hyp.frame hocc' hl1
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨d, Γ, al, ns, hyp.frame, hocc', _, hl1⟩
      · exact forces_framed ((FIter.operand_list hv hva).2 _ (List.mem_of_getLast? ht)) hf r hr
    | lastEmpty hm _ =>
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨d, Γ, al, ns, hyp.frame, hocc', _, hl1⟩
    | lastNone hm hn =>
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨d, Γ, al, ns, hyp.frame, hocc', _, hl1⟩
  | top hl1 hc1 =>
    rename_i l n E
    have hl2 : a.parts.length = 2 := hl
    obtain ⟨al, an, hp⟩ := List.length_eq_two.mp hl2
    have hocc1 : Occ c.prog A d Γ ns l al :=
      Occ.part hocc (by rw [hp]; simp [Expr.parts]) (by simp [Expr.bodyOp?])
        (by simp [Expr.IsGiven])
    have hocc2 : Occ c.prog A d Γ ns n an :=
      Occ.part hocc (by rw [hp]; simp [Expr.parts]) (by simp [Expr.bodyOp?])
        (by simp [Expr.IsGiven])
    cases hstep with
    | top hg ho =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨d, Γ, al, ns, hyp.frame, hocc1, _, hl1⟩
      · exact ⟨d, Γ, an, ns, hyp.frame, hocc2, _, hc1⟩
  | _ => exact hfam.elim

end Lemma.Ir
