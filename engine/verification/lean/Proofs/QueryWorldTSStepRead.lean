module
public import Proofs.QueryWorldTSParts

/-! Part TS of the finite world (`sim_plan.md` section F): the rules of the leaves, of the forms that
read (a member, a binder at a position of `1` or more, a projection), of an application and of the
size of a unit read what is well typed and give values of the types of their places. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace TS

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Leaves -/

theorem stepOK_leaf (H : Hyp w A L) {M : Memo} {Φ : Frame} {e : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, e⟩ rs o) (hf : Fam.leaf e) : StepOK w A M ⟨Φ, e⟩ rs o := by
  intro hr
  cases h with
  | boolean => exact ⟨fun _ _ _ _ _ r hr' => by simp at hr',
      outOK_rigid (fun v hv => by cases hv; exact .scalar (by simp [view]))⟩
  | number => exact ⟨fun _ _ _ _ _ r hr' => by simp at hr',
      outOK_rigid (fun v hv => by cases hv; exact .scalar (by simp [view]))⟩
  | text => exact ⟨fun _ _ _ _ _ r hr' => by simp at hr',
      outOK_rigid (fun v hv => by cases hv; exact .scalar (by simp [view]))⟩
  | self =>
    refine ⟨fun _ _ _ _ _ r hr' => by simp at hr', outOK_of ?_⟩
    intro v hv _ d Γ ns a hP T hT
    cases hv
    cases hT with
    | self hw =>
      obtain ⟨-, hi, hd, -⟩ := frameW_inv hP.2
      exact ValTyW.inst hi (by simp [hd])
  | violate h ho =>
    rename_i g es ty os
    refine ⟨fun d Γ ns a hP r hr' => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr'
      obtain ⟨pa, hpa⟩ := occ_part H hP.1 rfl (by simp [Expr.IsGiven])
        (show x ∈ (Expr.violate g es ty).parts by simpa [Expr.parts] using hx)
      exact readConcl_noflow ⟨hpa, hP.2⟩ (by simp [Place.Flows])
    · obtain ⟨S, h', rfl⟩ := strict_raise_violation ho
      exact outOK_violation
  | list =>
    rename_i es E
    refine ⟨fun _ _ _ _ _ r hr' => by simp at hr', outOK_of ?_⟩
    intro v hv _ d Γ ns a hP T hT
    cases hv
    cases hT with
    | list hh hw =>
      have hself : es.length ≤ a.length := occ_self H hP.1
      refine ValTyW.list (by simpa using hself) ?_
      intro t ht
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 ht
      obtain ⟨pa, hpa⟩ := occ_part H hP.1 rfl (fun hg => hg)
        (show e' ∈ (Expr.list es E).parts by simpa [Expr.parts] using he')
      exact ThunkTyW.pending hP.2 hpa (hh _ he') (by intro hs; exact hs.elim)
        ⟨Ty.Sub.refl _, fun _ => rfl⟩
  | _ => exact absurd hf (by simp [Fam.leaf])

/-! ## Reading a member, a binder and a projection -/

/-- A subsumption from the type of a member as a callee transports it from the frame of any
instance. -/
theorem sub_elemRow_left {X : Ty} {D : Nat} (h : Ty.Sub X (.elem (.row D))) :
    X = .elem (.row D) := by
  cases h with
  | refl => rfl
  | elem h => cases h; rfl

theorem sub_listRow_left {X : Ty} {D : Nat} (h : Ty.Sub X (.list (.row D))) :
    X = .list (.row D) := by
  cases h with
  | refl => rfl
  | list h => cases h; rfl
  | keyedList h => cases h

theorem transports_callee {Ψ Φ : Frame} {T' T : Ty} (hs : Ty.Sub T'.callee T) :
    Transports Ψ Φ T' T := by
  refine ⟨(ty_sub_callee T').trans hs, fun ⟨D, hD⟩ => ?_⟩
  exfalso
  apply callee_not_row T'
  refine ⟨D, ?_⟩
  rcases hD with rfl | rfl
  · exact Or.inl (sub_elemRow_left hs)
  · exact Or.inr (sub_listRow_left hs)

theorem binders_getElem {Φ : Frame} {k : Nat} {t : Thunk} (h : Φ.binders[k]? = some t) :
    ∃ j op, Φ.bound[k]? = some ((t, j), op) ∧ Φ.positions[k]? = some j := by
  unfold Frame.binders at h
  rw [List.getElem?_map] at h
  cases hb : Φ.bound[k]? with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨b.1.2, b.2, rfl, ?_⟩
    unfold Frame.positions
    rw [List.getElem?_map, hb]
    rfl

/-- The rules that read, for any predicate `R` that holds of every value that is not rigid. -/
theorem stepOKP_read (H : Hyp w A L) {R : Value → Prop} (hR : ∀ v, ¬ v.Rigid → R v) {M : Memo}
    {Φ : Frame} {e : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, e⟩ rs o) (hf : Fam.read e)
    (he : ¬ Place.IsElement ⟨Φ, e⟩) : StepOKP R w A M ⟨Φ, e⟩ rs o := by
  intro hr
  cases h with
  | name hD hm hM =>
    rename_i l D m
    have hMr := hr _ (List.mem_singleton_self _) _ hM
    have key : ∀ d Γ ns a, PlaceTyW w.ctx.prog A ⟨Φ, .name l⟩ d Γ ns a →
        PlaceTyW w.ctx.prog A ⟨Φ.instance.frame l, m.expr⟩ Φ.instance.definition
          ⟨Φ.instance.definition, []⟩ [] (A.member Φ.instance.definition l) ∧
        Typed w.ctx.prog ⟨Φ.instance.definition, []⟩ m.expr m.ty ∧
        ∀ T0, TypedP w.ctx.prog Γ (.name l) T0 → m.ty = T0 := by
      intro d Γ ns a hP
      obtain ⟨hP', hT'⟩ := placed_member H (frameW_inv hP.2).2.1 hD hm
      refine ⟨hP', hT', fun T0 hT0 => ?_⟩
      cases hT0 with
      | name hT =>
        rw [← (place_def hP).2] at hT
        simpa [Program.memberTy, hD, hm] using hT
    refine ⟨fun d Γ ns a hP r hr' => ?_, outOKP_of ?_⟩
    · simp only [List.mem_singleton] at hr'
      subst hr'
      obtain ⟨hP', hT', hty⟩ := key d Γ ns a hP
      refine readConcl_typed hP' hT' (fun _ T hT t ht => ?_)
      obtain ⟨T0, hs, hP0⟩ := Typed.principal hT
      rw [hty T0 hP0] at ht
      exact elemTy_transport ht (transports_same hs rfl)
    · intro v hv hrig d Γ ns a hP T0 hT0
      subst hv
      obtain ⟨hP', hT', hty⟩ := key d Γ ns a hP
      have hv := hMr v rfl hrig _ _ _ _ hP' _ hT'
      rw [hty T0 hT0] at hv
      have hlen : (A.member Φ.instance.definition l).length ≤ a.length := by
        have hs : (A.member d l).length ≤ a.length := occ_self H hP.1
        rwa [(place_def hP).2, (place_def hP).1]
      exact valTyW_mono (valTyW_frame (Φ := Φ.instance.frame l) (Φ' := Φ) (Or.inl rfl) hv) hlen
  | binder ht hF =>
    rename_i k t
    obtain ⟨j, op, hb, hpos⟩ := binders_getElem ht
    have hj : j ≠ 0 := by
      rintro rfl
      exact he ⟨k, rfl, hpos⟩
    have key : ∀ d Γ ns a, PlaceTyW w.ctx.prog A ⟨Φ, .binder k⟩ d Γ ns a →
        ∀ T0, TypedP w.ctx.prog Γ (.binder k) T0 →
        ∃ E, T0 = .elem E ∧ ∃ n, ThunkTyW w.ctx.prog A Φ t T0 n := by
      intro d Γ ns a hP T0 hT0
      cases hT0 with
      | binder hk =>
        obtain ⟨E, hE⟩ := occ_binders hP.1 T0 (List.mem_of_getElem? hk)
        exact ⟨E, hE, (frameW_binder hP.2 hb hk).1 hj⟩
    refine ⟨fun d Γ ns a hP r hr' => ?_, outOKP_of ?_⟩
    · have hT0 : ∃ T0, TypedP w.ctx.prog Γ (.binder k) T0 := by
        obtain ⟨T, hT⟩ := infra.occTyped w.ctx A L d Γ ns _ a H.setup hP.1
          (by simp [Expr.IsSizeOf])
        obtain ⟨T0, -, hP0⟩ := Typed.principal hT
        exact ⟨T0, hP0⟩
      obtain ⟨T0, hP0⟩ := hT0
      obtain ⟨E, rfl, n, hth⟩ := key d Γ ns a hP T0 hP0
      exact readConcl_thunk ((forces_ok hF hr hth).1 r hr')
        (fun _ h0 => (elemTy_of_elem h0).elim)
    · intro v hv hrig d Γ ns a hP T0 hT0
      obtain ⟨E, rfl, n, hth⟩ := key d Γ ns a hP T0 hT0
      exact valTyW_len _ ((forces_ok hF hr hth).2 v hv hrig) (fun h0 => h0)
  | project he' hD hm hM =>
    rename_i e1 l ds ty j D m
    have hrig : ¬ (Value.inst j).Rigid := fun h0 => rigid_not_inst h0 j rfl
    have hOe := hr _ (by simp) _ he'
    have hMr := hr _ (by simp) _ hM
    have key : ∀ d Γ ns a, PlaceTyW w.ctx.prog A ⟨Φ, .project e1 l ds ty⟩ d Γ ns a →
        (∃ pa, PlaceTyW w.ctx.prog A ⟨Φ, e1⟩ d Γ ns pa) ∧
        ∀ T0, TypedP w.ctx.prog Γ (.project e1 l ds ty) T0 →
          InstTyW w.ctx.prog A j ∧ j.definition ∈ ds ∧ Ty.Sub m.ty.callee T0 := by
      intro d Γ ns a hP
      obtain ⟨pa, hpa⟩ := occ_part H hP.1 rfl (by simp [Expr.IsGiven])
        (show e1 ∈ (Expr.project e1 l ds ty).parts by simp [Expr.parts])
      refine ⟨⟨pa, hpa, hP.2⟩, fun T0 hT0 => ?_⟩
      cases hT0 with
      | project hT1 hmT hw =>
        obtain ⟨j', hj', hi, S, hS, hjS⟩ := outOK_elem_val (hOe.mono hR) hrig ⟨hpa, hP.2⟩ hT1
        cases hj'
        simp only [Elem.instDefs, Option.some.injEq] at hS
        subst hS
        obtain ⟨T', hT', hsub⟩ := hmT _ hjS
        have hty : m.ty = T' := by simpa [Program.memberTy, hD, hm] using hT'
        exact ⟨hi, hjS, hty ▸ hsub⟩
    refine ⟨fun d Γ ns a hP r hr' => ?_, outOKP_of ?_⟩
    · obtain ⟨⟨pa, hpa⟩, hk⟩ := key d Γ ns a hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact readConcl_noflow hpa (by simp [Place.Flows])
      · have hT0 : ∃ T0, TypedP w.ctx.prog Γ (.project e1 l ds ty) T0 := by
          obtain ⟨T, hT⟩ := infra.occTyped w.ctx A L d Γ ns _ a H.setup hP.1
            (by simp [Expr.IsSizeOf])
          obtain ⟨T0, -, hP0⟩ := Typed.principal hT
          exact ⟨T0, hP0⟩
        obtain ⟨T0, hP0⟩ := hT0
        obtain ⟨hi, -, -⟩ := hk T0 hP0
        obtain ⟨hP', hT'⟩ := placed_member H hi hD hm
        refine readConcl_typed hP' hT' (fun _ T hT t ht => ?_)
        obtain ⟨T1, hs, hP1⟩ := Typed.principal hT
        obtain ⟨-, -, hsub⟩ := hk T1 hP1
        exact elemTy_transport ht (transports_callee (hsub.trans hs))
    · intro v hv hrig' d Γ ns a hP T0 hT0
      subst hv
      obtain ⟨-, hk⟩ := key d Γ ns a hP
      obtain ⟨hi, hjS, hsub⟩ := hk T0 hT0
      obtain ⟨hP', hT'⟩ := placed_member H hi hD hm
      have hv := hMr v rfl hrig' _ _ _ _ hP' _ hT'
      have hlen : (A.member j.definition l).length ≤ a.length := occ_self H hP.1 _ hjS
      exact valTyW_mono (valTyW_transport hv (transports_callee hsub)) hlen
  | projectNone he' hn =>
    rename_i e1 l ds ty
    refine ⟨fun d Γ ns a hP r hr' => ?_, fun v hv _ => (hn v hv).elim⟩
    simp only [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨pa, hpa⟩ := occ_part H hP.1 rfl (by simp [Expr.IsGiven])
      (show e1 ∈ (Expr.project e1 l ds ty).parts by simp [Expr.parts])
    exact readConcl_noflow ⟨hpa, hP.2⟩ (by simp [Place.Flows])
  | _ => exact absurd hf (by simp [Fam.read])

theorem stepOK_read (H : Hyp w A L) {M : Memo} {Φ : Frame} {e : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, e⟩ rs o) (hf : Fam.read e)
    (he : ¬ Place.IsElement ⟨Φ, e⟩) : StepOK w A M ⟨Φ, e⟩ rs o :=
  stepOKP_read H (fun _ h => h) h hf he

/-! ## An application -/

theorem stepOK_apply (H : Hyp w A L) {M : Memo} {Φ : Frame} {e : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, e⟩ rs o) (hf : Fam.apply e) :
    StepOK w A M ⟨Φ, e⟩ rs o := by
  intro hr0
  cases h with
  | apply =>
    rename_i f n args
    refine ⟨fun _ _ _ _ _ r hr' => by simp at hr', outOK_of ?_⟩
    intro v hv _ d Γ ns a hP T hT
    cases hv
    cases hT with
    | apply ha hb hw =>
    have hS := H.setup
    have hself : ∀ p ∈ args.zip a.parts, p.2.length ≤ (A.member f p.1.1).length :=
      occ_self H hP.1
    have hlen : a.parts.length = args.length := by
      simpa [Expr.parts] using PlacedFramed.ann_parts infra hS hP.1
    have hbw := place_wf hP
    refine ValTyW.inst (InstTyW.mk ?_ ?_) (Finset.mem_singleton.mpr rfl)
    · intro p hp
      obtain ⟨⟨l, e⟩, hmem, rfl⟩ := List.mem_map.mp hp
      obtain ⟨⟨T0, hT0⟩, hg⟩ := ha _ hmem
      obtain ⟨D, m, hD, hm, -⟩ := memberTy_decomp hT0
      refine ⟨D, m, hD, hm, ?_⟩
      simpa [hD, hm] using hg
    · intro p hp D m hD hm
      obtain ⟨⟨l, e⟩, hmem, rfl⟩ := List.mem_map.mp hp
      have hT : w.ctx.prog.memberTy f l = some m.ty := by simp [Program.memberTy, hD, hm]
      have hnr := member_not_row hS hD (List.mem_of_find?_eq_some hm)
      obtain ⟨pa, hpa⟩ := exists_mem_zip hlen hmem
      have hpart : (e, pa) ∈ (Expr.apply f n args).parts.zip a.parts :=
        mem_zip_map (fun x : Nat × Expr => x.2) hpa
      have hocc : Occ w.ctx.prog A d Γ ns e pa :=
        Occ.part hP.1 hpart rfl (by simp [Expr.IsGiven])
      have hlist : ∀ D', m.ty = .list (.row D') → Ty.WF w.ctx.prog Γ.definition m.ty → False := by
        intro D' h hwf
        have h1 := hnr.2 D' h
        rw [h] at hwf
        have h2 : D' = Γ.definition := hwf.1
        have h3 := (place_def hP).1
        have h4 := apply_lt hS hP.1
        have h5 : f = d := by omega
        subst h5
        exact Nat.lt_irrefl _ h4
      have hrow : (∃ D', m.ty = .elem (.row D') ∨ m.ty = .list (.row D')) →
          Ty.WF w.ctx.prog Γ.definition m.ty → False := by
        rintro ⟨D', h | h⟩ hwf
        · exact hnr.1 D' h
        · exact hlist D' h hwf
      have hty := hb _ hmem m.ty hT
      refine ThunkTyW.pending hP.2 hocc hty (fun _ => hself _ hpa) ⟨Ty.Sub.refl _, ?_⟩
      intro hr
      exact (hrow hr (infra.typedWF w.ctx A L Γ e m.ty hS hbw hty)).elim
  | _ => exact absurd hf (by simp [Fam.apply])

/-! ## The size of a unit -/

theorem size_mem {D : Definition} {m u : Nat} {e : Expr} (h : D.size m u = some e) :
    ∃ t ∈ D.tables, ∃ r ∈ t.rows, r.size = e := by
  unfold Definition.size at h
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨t, List.mem_of_find?_eq_some ht, r, List.mem_of_find?_eq_some hr, rfl⟩

theorem stepOK_sizeOf {M : Memo} {Φ : Frame} {e : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, e⟩ rs o) (hf : ∃ m u, e = .sizeOf m u) :
    StepOK w A M ⟨Φ, e⟩ rs o := by
  obtain ⟨m0, u0, rfl⟩ := hf
  intro _
  cases h with
  | sizeOf hΦ hD he hM ho =>
    rename_i D e1 oe
    refine ⟨fun d Γ ns a hP r hr' => ?_, outOK_rigid (fun v hv => ?_)⟩
    · simp only [List.mem_singleton] at hr'
      subst hr'
      obtain ⟨t, ht, r, hrr, rfl⟩ := size_mem he
      have hi := (frameW_inv hP.2).2.1
      have hfr : FrameTyW w.ctx.prog A Φ ⟨Φ.instance.definition, []⟩ [] := by
        rw [hΦ]
        exact frameW_size hi
      exact readConcl_noflow ⟨Occ.size hD ht hrr, hfr⟩ (by simp [Place.Flows])
    · subst hv
      obtain ⟨q, hq, -, -⟩ := sizeOut_val ho
      exact QuerySimStepStrict.numOf_rigid (by simp [hq])

end TS

end QueryDepthW

end Lemma.Ir
