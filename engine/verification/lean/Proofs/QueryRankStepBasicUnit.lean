module
public import Proofs.QueryRankStepBasicBase

/-! The rules of a place of the basic group that
make or read instances: an application makes a good instance (its path passes through the rows of
the frame, its arguments are good and of a lower rank than the members they bind); a unit reads the
sizes of its units in the instances of its operands, of the unit rank, below it; the size of a unit
reads its row in the table, below it. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations}

/-! ## An application -/

/-- The path of an application passes through the rows of the path of its frame. -/
theorem RKB.rows_app (k : Key) (n : Nat) :
    ∀ ps : List Nat, Key.rows (k ++ [.application n] ++ ps.map .position) = Key.rows k := by
  intro ps
  induction ps using List.reverseRecOn with
  | nil =>
    simp only [List.map_nil, List.append_nil]
    rcases Key.rows_snoc k (.application n) with h | ⟨q, l, j, -, hs, -⟩
    · exact h
    · cases hs
  | append_singleton qs x ih =>
    rw [List.map_append, ← List.append_assoc]
    rcases Key.rows_snoc (k ++ [.application n] ++ qs.map .position) (.position x) with
      h | ⟨q, l, j, hq, -, -⟩
    · simp only [List.map_cons, List.map_nil]
      rw [h, ih]
    · exfalso
      have hl := congrArg List.reverse hq
      rcases List.eq_nil_or_concat qs with rfl | ⟨ys, y, rfl⟩
      · simp at hl
      · simp at hl

/-- The instance that an application in a good place makes is good. -/
theorem RKB.apply_inst (H : TS.Hyp w A) {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}
    (hG : GoodP w A ⟨Φ, .apply f n args⟩) :
    GoodI w A (.mk f (Φ.instance.path ++ [.application n] ++ Φ.positions.map .position)
      (args.map fun a => (a.1, Thunk.pending a.2 Φ))) := by
  have hR := H.setup.planned.hranked
  obtain ⟨⟨r0, l0, ht0⟩, hF⟩ := hG.inv
  obtain ⟨d, Γ, ops, an, hd, hocc, hFT, -, -⟩ :=
    tiedW_inv (π := ⟨Φ, .apply f n args⟩) (fun _ _ h => Expr.noConfusion h) ht0
  have hg : ¬ (Expr.apply f n args).IsGiven := by simp [Expr.IsGiven]
  refine GoodI.mk ?_ ?_ (Ren.ms_apply H.setup ⟨r0, l0, ht0⟩ (RKB.frame_inst hF).atSite) ?_
  · rw [RKB.rows_app]
    exact RKB.inst_rows (RKB.frame_inst hF)
  · rw [List.append_assoc]
    exact RKB.zero_append (RKB.inst_zero (RKB.frame_inst hF)) (by simp)
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have hRk := hocc.ranked hR
    cases hRk with
    | plain hp => simp [Expr.Plain] at hp
    | apply hl hb hr hk =>
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hi' : i < an.parts.length := by omega
      have hmem : (args[i], an.parts[i]) ∈ args.zip an.parts :=
        List.mem_iff_getElem.mpr ⟨i, by simp [List.length_zip]; omega, by simp⟩
      have hmem2 : (args[i].2, an.parts[i]) ∈ (Expr.apply f n args).parts.zip an.parts := by
        simp only [Expr.parts]
        rw [List.zip_map_left]
        exact List.mem_map.mpr ⟨_, hmem, rfl⟩
      have hpart : args[i].2 ∈ (Expr.apply f n args).parts := (List.of_mem_zip hmem2).1
      have ht := tiedW_of (π := ⟨Φ, args[i].2⟩)
        (hocc.part_not_sizeOf H.setup.structural hpart rfl hg) hd (OccR.part hocc hmem2 rfl hg) hFT
      exact GoodA.mk (GoodP.mk (π := ⟨Φ, args[i].2⟩) ⟨_, _, ht⟩ hF)
        (lt_of_le_of_lt (rankW_le ht) (hk _ hmem))
    | body ho => simp [Expr.bodyOp?] at ho
    | keyed hx => rcases hx with hx | hx <;> cases hx

theorem RKB.stepR_apply (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {f n : Nat}
    {args : List (Nat × Expr)} {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .apply f n args⟩ rs o) : RKStep w A M ⟨Φ, .apply f n args⟩ rs o := by
  intro hG _
  cases h with
  | apply =>
    refine ⟨fun r hr => by simp at hr, ?_⟩
    intro v hv
    cases hv
    exact .inst (RKB.apply_inst H hG)

/-! ## The size of a unit -/

/-- The place of the size of a unit in a well-typed instance whose definition has it is tied at the
unit rank. -/
theorem RKB.sizeOf_tied {j : Instance} {m u : Nat} {D : Definition} {e : Expr}
    (hi : InstTyW w.ctx.prog A j) (hD : w.ctx.prog.definitions[j.definition]? = some D)
    (he : D.size m u = some e) :
    TiedW w A ⟨j.sizeFrame, .sizeOf m u⟩ (A.unitRank j.definition m u) 0 := by
  obtain ⟨t, ht, r, hr, rfl, rfl, -⟩ := Definition.size_mem he
  exact ⟨j.definition, ⟨j.definition, []⟩, [], _, rfl, OccR.sizeOf hD ht hr,
    TS.frameW_size hi, rfl, rfl⟩

/-- The place of the size of a unit in a good, well-typed instance whose definition has it is good. -/
theorem RKB.sizeOf_good {j : Instance} {m u : Nat} {D : Definition} {e : Expr}
    (hj : GoodI w A j) (hi : InstTyW w.ctx.prog A j)
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (he : D.size m u = some e) :
    GoodP w A ⟨j.sizeFrame, .sizeOf m u⟩ :=
  GoodP.mk ⟨_, _, RKB.sizeOf_tied hi hD he⟩
    (GoodF.mk (bs := []) (ow := none) hj (fun k t jj op hk => by simp at hk))

theorem RKB.stepR_sizeOf (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {m u : Nat}
    {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .sizeOf m u⟩ rs o) : RKStep w A M ⟨Φ, .sizeOf m u⟩ rs o := by
  intro hG _
  have hR := H.setup.planned.hranked
  cases h with
  | @sizeOf Φ' m' u' D e oe o' hΦ hD he hM ho =>
    obtain ⟨⟨r0, l0, ht0⟩, hF⟩ := hG.inv
    rcases Φ with ⟨i, bs, ow⟩
    have h1 : bs = [] := congrArg Frame.bound hΦ
    have h2 : ow = none := congrArg Frame.owner hΦ
    subst h1 h2
    obtain ⟨d0, Γ0, ops0, a0, hd0, hocc0, hFT0, hm0⟩ := ht0
    have hi := (TS.frameW_inv hFT0).2.1
    have hne := StructuralSetup.size_not_sizeOf H.setup.structural hD he
    obtain ⟨t, ht, r, hr, rfl, rfl, rfl⟩ := Definition.size_mem he
    have hrow : TiedW w A ⟨.mk i [] none, r.size⟩ (A.size i.definition t.measure r.name).rank
        (A.size i.definition t.measure r.name).layer :=
      tiedW_of (π := ⟨.mk i [] none, r.size⟩) hne rfl (OccR.size hD ht hr) (TS.frameW_size hi)
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [List.mem_singleton] at hx
      subst hx
      refine ⟨GoodP.mk (π := ⟨.mk i [] none, r.size⟩) ⟨_, _, hrow⟩ hF, ?_⟩
      refine mu_lt ⟨r0, l0, d0, Γ0, ops0, a0, hd0, hocc0, hFT0, hm0⟩
        (not_leaf (π := ⟨.mk i [] none, .sizeOf t.measure r.name⟩)
          (fun _ _ _ h => Expr.noConfusion h) (by simp [Expr.IsGiven]))
        (fun r' l' h' => ?_)
      obtain ⟨-, -, -, -, -, -, -, h1, -⟩ := h'
      refine ⟨_, _, hrow, Or.inl ?_⟩
      rw [h1]
      exact (hR _ D hD).2 t ht r hr
    · intro v hv
      subst hv
      obtain ⟨q, hq, -, -⟩ := sizeOut_val ho
      exact goodV_rigid (QuerySimStepStrict.numOf_rigid (by simp [hq]))

/-! ## A unit -/

theorem RKB.sizePlaces_mem {names : List (Nat × Nat)} {os : List Outcome} {r : Place}
    (h : r ∈ sizePlaces names os) : ∃ (k : Nat) (nm : Nat × Nat) (j : Instance),
      names[k]? = some nm ∧ os[k]? = some (.val (.inst j)) ∧
      r = (⟨j.sizeFrame, .sizeOf nm.1 nm.2⟩ : Place) := by
  unfold sizePlaces at h
  obtain ⟨⟨nm, o⟩, hp, hr⟩ := List.mem_filterMap.mp h
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
  rw [List.getElem?_zip_eq_some] at hk
  simp only at hr
  cases o with
  | violation S hS => simp at hr
  | val v =>
    cases v with
    | inst j =>
      simp only [Option.some.injEq] at hr
      exact ⟨k, nm, j, hk.1, hk.2, hr.symm⟩
    | _ => simp at hr

/-- What a unit takes of the outcome of a part: an instance that is good. -/
theorem RKB.inst_memo {x : Place} {o : Outcome} (h : MayOut w x o ∧ RKOut w A x o) :
    MayOut w x o ∧ ∀ j, o = .val (.inst j) → GoodP w A x → GoodI w A j := by
  refine ⟨h.1, fun j hj hg => ?_⟩
  have := h.2 hg (.inst j) hj
  cases this with
  | inst h => exact h

/-- A size that a unit reads is good and below it. -/
theorem RKB.unit_size (H : TS.Hyp w A) {M : Memo} {Φ : Frame}
    {fs : List (Expr × Nat × Nat × Int)} {os : List Outcome} {r : Place}
    (hG : GoodP w A ⟨Φ, .unit fs⟩)
    (hgs : Gets M (fs.map fun f => (⟨Φ, f.1⟩ : Place)) os)
    (hpart : ∀ x ∈ fs.map (fun f => (⟨Φ, f.1⟩ : Place)),
      GoodP w A x ∧ μ w A x < μ w A ⟨Φ, .unit fs⟩)
    (hm : ∀ x ∈ fs.map (fun f => (⟨Φ, f.1⟩ : Place)), ∀ o', M x = some o' →
      MayOut w x o' ∧ ∀ j, o' = .val (.inst j) → GoodP w A x → GoodI w A j)
    (hr : r ∈ sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os) :
    GoodP w A r ∧ μ w A r < μ w A ⟨Φ, .unit fs⟩ := by
  have hR := H.setup.planned.hranked
  obtain ⟨k, nm, j, hnm, hos, rfl⟩ := RKB.sizePlaces_mem hr
  obtain ⟨f, hfk, rfl⟩ : ∃ f, fs[k]? = some f ∧ (f.2.1, f.2.2.1) = nm := by
    simpa [List.getElem?_map] using hnm
  obtain ⟨p, hpk, hM⟩ := RKB.gets_get hgs k _ hos
  have hp : p = ⟨Φ, f.1⟩ := by
    simp only [List.getElem?_map, hfk, Option.map_some, Option.some.injEq] at hpk
    exact hpk.symm
  subst hp
  have hfm : f ∈ fs := List.mem_of_getElem? hfk
  have hpm : (⟨Φ, f.1⟩ : Place) ∈ fs.map (fun f => (⟨Φ, f.1⟩ : Place)) :=
    List.mem_map_of_mem hfm
  obtain ⟨hgp, hlt⟩ := hpart _ hpm
  obtain ⟨hmay, hrk⟩ := hm _ hpm _ hM
  have hgj : GoodI w A j := hrk j rfl hgp
  have hout := TS.mayOut_ok H hmay
  have hnr : ¬ (Value.inst j).Rigid := fun h0 => TS.rigid_not_inst h0 j rfl
  have hg : ¬ (Expr.unit fs).IsGiven := by simp [Expr.IsGiven]
  -- For every tied occurrence of the unit: the rank of the size is below it, and the size exists.
  have hocc_facts : ∀ r0 l0, TiedW w A ⟨Φ, .unit fs⟩ r0 l0 →
      InstTyW w.ctx.prog A j ∧ A.unitRank j.definition f.2.1 f.2.2.1 < r0 ∧
      ∃ D e, w.ctx.prog.definitions[j.definition]? = some D ∧ D.size f.2.1 f.2.2.1 = some e := by
    intro r0 l0 ht0
    obtain ⟨d, Γ, ops, an, hd, hocc, hFT, hr0, -⟩ :=
      tiedW_inv (π := ⟨Φ, .unit fs⟩) (fun _ _ h => Expr.noConfusion h) ht0
    have hRk := hocc.ranked hR
    cases hRk with
    | plain hp => simp [Expr.Plain] at hp
    | @unit _ _ _ ss _ hl hb hrr hss htl hu =>
      obtain ⟨i, hi, hfi⟩ := List.getElem_of_mem hfm
      have hmem : (fs[i], an.parts[i]'(by omega)) ∈ fs.zip an.parts :=
        List.mem_iff_getElem.mpr ⟨i, by simp [List.length_zip]; omega, by simp⟩
      have hmem2 : (fs[i].1, an.parts[i]'(by omega)) ∈ (Expr.unit fs).parts.zip an.parts := by
        simp only [Expr.parts]
        rw [List.zip_map_left]
        exact List.mem_map.mpr ⟨_, hmem, rfl⟩
      have hocc' := OccR.part hocc hmem2 rfl hg
      have hmemS : (fs[i], ss[i]'(by omega)) ∈ fs.zip ss :=
        List.mem_iff_getElem.mpr ⟨i, by simp [List.length_zip]; omega, by simp⟩
      obtain ⟨E, hLe, hE⟩ := htl _ hmemS
      subst hfi
      have hv := hout _ rfl hnr d Γ _ ⟨hocc'.toOcc, hFT⟩ _ hLe.1
      obtain ⟨j', hj', hij, S, hS, hjS⟩ := TS.valTyW_elem_inst hv hnr
      cases hj'
      rw [hE] at hS
      cases hS
      refine ⟨hij, hr0 ▸ hu _ hmemS _ hjS, ?_⟩
      -- the size exists: from the typing of the unit
      obtain ⟨T, hT⟩ := occTyped w.ctx A d Γ _ an H.setup hocc.toOcc (by simp [Expr.IsSizeOf])
      obtain ⟨T', -, hP⟩ := Typed.principal hT
      cases hP with
      | @unit _ ss' hne hf hss' hi' ht' hone hdim hw =>
        have hmemS' : (fs[i], ss'[i]'(by omega)) ∈ fs.zip ss' :=
          List.mem_iff_getElem.mpr ⟨i, by simp [List.length_zip]; omega, by simp⟩
        have hv' := hout _ rfl hnr d Γ _ ⟨hocc'.toOcc, hFT⟩ _ (hi' _ hmemS')
        obtain ⟨j'', hj'', -, S', hS', hjS'⟩ := TS.valTyW_elem_inst hv' hnr
        cases hj''
        simp only [Elem.instDefs, Option.some.injEq] at hS'
        subst hS'
        have hsome := ht' _ hmemS' _ hjS'
        cases hD : w.ctx.prog.definitions[j.definition]? with
        | none => simp [hD] at hsome
        | some D =>
          simp only [hD, Option.bind_some, Option.isSome_iff_exists] at hsome
          obtain ⟨e, he⟩ := hsome
          exact ⟨D, e, rfl, he⟩
    | body ho => simp [Expr.bodyOp?] at ho
    | keyed hx => rcases hx with hx | hx <;> cases hx
  obtain ⟨r0, l0, ht0⟩ := hG.inv.1
  obtain ⟨hij, -, D, e, hD, he⟩ := hocc_facts r0 l0 ht0
  have hst := RKB.sizeOf_tied hij hD he
  refine ⟨RKB.sizeOf_good hgj hij hD he, ?_⟩
  exact mu_lt ⟨r0, l0, ht0⟩
    (not_leaf (π := ⟨Φ, .unit fs⟩) (fun _ _ _ h => Expr.noConfusion h) hg)
    (fun r' l' h' => ⟨_, _, hst, Or.inl (hocc_facts r' l' h').2.1⟩)

theorem RKB.stepR_unit (H : TS.Hyp w A) {M : Memo} {Φ : Frame}
    {fs : List (Expr × Nat × Nat × Int)} {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Φ, .unit fs⟩ rs o) : RKStep w A M ⟨Φ, .unit fs⟩ rs o := by
  intro hG hm
  cases h with
  | unit hgs hs ho =>
    have hpart := RKB.reads_parts (rs := fs.map fun f => (⟨Φ, f.1⟩ : Place)) H hG rfl
      (by simp [Expr.IsGiven]) (fun _ _ h => Expr.noConfusion h)
      (fun _ _ _ h => Expr.noConfusion h)
      (fun r hr => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
        exact ⟨f.1, List.mem_map_of_mem hf, rfl⟩)
    refine ⟨fun r hr => ?_, ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact hpart r hr
      · exact RKB.unit_size H hG hgs hpart
          (fun x hx o' hM => RKB.inst_memo (hm x (List.mem_append_left _ hx) o' hM)) hr
    · rcases RKB.strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, -, hu⟩
      · intro v hv
        cases hv
      · intro v hv
        subst hv
        exact goodV_rigid (QuerySimStepStrict.unitOut_scalar hu)

end Rank

end QueryDepthW

end Lemma.Ir
