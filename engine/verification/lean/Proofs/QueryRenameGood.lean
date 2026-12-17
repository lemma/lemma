module
public import Proofs.QueryRenameReach
public import Proofs.QueryFix

/-! The order of the world at the places of two regions, renamed: the types of the frames
(`frameTyW_ren`), the occurrences tied to a place (`tiedW_ren`), its rank and layer, whether it is a
leaf, its measure `μ` (`μ_ren`), whether it is good (`goodP_ren`), and so the places that change
(`chOfW_ren`): a place of the regions changes exactly when the renamed place does. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Ren

variable {fk : Key → Key} {K : Key → Prop}

theorem ofElem_rV : ∀ {v : Value} {E : Elem}, v.OfElem E → rV fk v = v
  | .bool _, _, _ => rfl
  | .num _, _, _ => rfl
  | .radical _ _, _, _ => rfl
  | .amt _ _, _, _ => rfl
  | .text _, _, _ => rfl
  | .range lo hi, .range r, h => by
    simp only [Value.OfElem] at h
    rw [rV_range, ofElem_rV h.1, ofElem_rV h.2.1]
  | .range _ _, .boolean, h => by simp [Value.OfElem] at h
  | .range _ _, .number, h => by simp [Value.OfElem] at h
  | .range _ _, .text, h => by simp [Value.OfElem] at h
  | .range _ _, .measure _, h => by simp [Value.OfElem] at h
  | .range _ _, .inst _, h => by simp [Value.OfElem] at h
  | .range _ _, .row _, h => by simp [Value.OfElem] at h
  | .list _, _, h => by cases ‹Elem› <;> simp [Value.OfElem] at h
  | .inst _, _, h => by cases ‹Elem› <;> simp [Value.OfElem] at h
  | .keyed _, _, h => by cases ‹Elem› <;> simp [Value.OfElem] at h

theorem rBs_drop (bs : List ((Thunk × Nat) × Expr)) (n : Nat) :
    rBs fk (bs.drop n) = (rBs fk bs).drop n := by
  rw [rBs_eq, rBs_eq, List.map_drop]

theorem rF_outside (i : Instance) (bs : List ((Thunk × Nat) × Expr)) (ow : Option Nat) (k : Nat) :
    rF fk (outside i bs ow k) = outside (rI fk i) (rBs fk bs) ow k := by
  simp only [outside, rF, rBs_drop]

theorem oF_outside {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat}
    (hi : oI K i) (hb : ∀ b ∈ bs, oT K b.1.1) (k : Nat) : oF K (outside i bs ow k) := by
  rw [oF_iff]
  exact ⟨hi, fun b h => hb b (List.mem_of_mem_drop h)⟩

/-! ## Types of frames -/

section Types

variable {P : Program} {A : Annotations}

mutual

theorem valTyW_ren (happ : ∀ k x, K k → fk (k ++ x) = fk k ++ x) {Φ : Frame} {v : Value} {T : Ty} {n : Nat} (h : ValTyW P A Φ v T n) :
    oF K Φ → oV K v → ValTyW P A (rF fk Φ) (rV fk v) T n :=
  match h with
  | .scalar hv => fun _ _ => by rw [ofElem_rV hv]; exact .scalar hv
  | @ValTyW.list _ _ Φ ts E n hl ht => fun hΦ hv => by
    rw [rV_list]
    refine .list (by simpa using hl) fun t' ht' => ?_
    obtain ⟨t, htm, rfl⟩ := List.mem_map.mp ht'
    exact thunkTyW_ren happ (ht t htm) hΦ ((oV_list K ts).1 hv t htm)
  | @ValTyW.keyed _ _ Φ rows S ps n hl hd hi hs hk => fun hΦ hv => by
    have hv' := (oV_keyed K rows).1 hv
    rw [rV_keyed' (fk := fk)]
    refine .keyed (by simpa using hl) ((distinct_rV rows).2 hd) ?_ ?_ ?_
    · intro r hr
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact instTyW_ren happ (hi r0 hr0) (hv'.1 r0 hr0).1
    · intro r hr
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      simpa [rRow] using hs r0 hr0
    · intro r hr
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      simpa [rRow] using hk r0 hr0
  | @ValTyW.keyedList _ _ Φ rows S n hl hi hs => fun hΦ hv => by
    have hv' := (oV_keyed K rows).1 hv
    rw [rV_keyed' (fk := fk)]
    refine .keyedList (by simpa using hl) ?_ ?_
    · intro r hr
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact instTyW_ren happ (hi r0 hr0) (hv'.1 r0 hr0).1
    · intro r hr
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      simpa [rRow] using hs r0 hr0
  | @ValTyW.inst _ _ Φ i S n hi hs => fun _ hv => by
    rw [rV_inst]
    exact .inst (instTyW_ren happ hi ((oV_inst K i).1 hv)) (by simpa using hs)
  | @ValTyW.row _ _ Φ i D n hi hd hr => fun hΦ hv => by
    rw [rV_inst]
    refine .row (instTyW_ren happ hi ((oV_inst K i).1 hv)) (by simpa using hd) ?_
    obtain ⟨D', m, j, hD', hm, hty, rfl⟩ := hr
    refine ⟨D', m, j, by simpa using hD', hm, by simpa using hty, ?_⟩
    have hK := oI_path K (oF_instance K hΦ)
    simp [rI_mk, happ _ _ hK]
termination_by structural h

theorem thunkTyW_ren (happ : ∀ k x, K k → fk (k ++ x) = fk k ++ x) {Φ : Frame} {t : Thunk} {T : Ty} {n : Nat} (h : ThunkTyW P A Φ t T n) :
    oF K Φ → oT K t → ThunkTyW P A (rF fk Φ) (rT fk t) T n :=
  match h with
  | .ready hv => fun hΦ ht => by
    rw [rT_ready]
    exact .ready (valTyW_ren happ hv hΦ ((oT_ready K _).1 ht))
  | @ThunkTyW.pending _ _ Φ Φ' Γ' ns d a e T' T n hf ho hty hl htr => fun _ ht => by
    rw [rT_pending]
    refine .pending (frameTyW_ren happ hf ((oT_pending K e Φ').1 ht)) ho hty hl ⟨htr.1, ?_⟩
    intro hrow
    rw [rF_instance, rF_instance, htr.2 hrow]
termination_by structural h

theorem instTyW_ren (happ : ∀ k x, K k → fk (k ++ x) = fk k ++ x) {i : Instance} (h : InstTyW P A i) : oI K i → InstTyW P A (rI fk i) :=
  match h with
  | @InstTyW.mk _ _ d p args hb hs => fun hi => by
    rw [rI_mk]
    have hi' := (oI_mk K d p args).1 hi
    refine .mk ?_ ?_
    · intro a ha
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
      exact hb a0 ha0
    · intro a ha D m hD hm
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
      have := thunkTyW_ren happ (hs a0 ha0 D m hD hm)
        (oI_frame K ((oI_mk K d p args).2 hi') a0.1) (hi'.2 a0 ha0)
      rw [rI_frame, rI_mk] at this
      exact this
termination_by structural h

theorem frameTyW_ren (happ : ∀ k x, K k → fk (k ++ x) = fk k ++ x) {Φ : Frame} {Γ : Scope} {ns : List Nat} (h : FrameTyW P A Φ Γ ns) :
    oF K Φ → FrameTyW P A (rF fk Φ) Γ ns :=
  match h with
  | .mk hw hi hd hl hn hb hz => fun hΦ => by
    have hΦ' := (oF_iff K _).1 hΦ
    refine .mk hw (by rw [rF_instance]; exact instTyW_ren happ hi hΦ'.1)
      (by rw [rF_instance, rI_definition]; exact hd) (by rw [rF_bound]; simpa using hl) hn ?_ ?_
    · intro p hp hne
      rw [rF_bound, List.zip_map_left] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact thunkTyW_ren happ (hb q hq hne) hΦ (hΦ'.2 _ (List.of_mem_zip hq).1)
    · intro p hp hz' E hE
      rw [rF_bound, List.zip_map_left] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact thunkTyW_ren happ (hz q hq hz' E hE) hΦ (hΦ'.2 _ (List.of_mem_zip hq).1)
termination_by structural h

end

end Types

/-! ## Tied occurrences, ranks, layers and leaves -/

section Order

variable {w : World} {A : Annotations}

theorem tiedW_ren (hL : Laws w.ctx fk K) {π : Place} {r l : Nat} (hπ : oP K π)
    (h : TiedW w A π r l) : TiedW w A (rP fk π) r l := by
  obtain ⟨d, Γ, ns, ops, a, hd, ho, hf, hm⟩ := h
  refine ⟨d, Γ, ns, ops, a, by simpa [rP] using hd, by simpa [rP] using ho,
    frameTyW_ren hL.app hf hπ, ?_⟩
  simpa [rP] using hm

theorem tiedW_iff (hL : Laws w.ctx fk K) {π : Place} (hπ : oP K π) (r l : Nat) :
    TiedW w A (rP fk π) r l ↔ TiedW w A π r l := by
  refine ⟨fun h => ?_, tiedW_ren hL hπ⟩
  have := tiedW_ren hL (oP_rP hL.keep hπ) h
  rwa [rP_rP hL.inv] at this

theorem rankW_ren (hL : Laws w.ctx fk K) {π : Place} (hπ : oP K π) :
    rankW w A (rP fk π) = rankW w A π := by
  unfold rankW
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, tiedW_iff hL hπ]

theorem layerW_ren (hL : Laws w.ctx fk K) {π : Place} (hπ : oP K π) :
    layerW w A (rP fk π) = layerW w A π := by
  unfold layerW
  rw [rankW_ren hL hπ]
  congr 1
  ext l
  simp only [Set.mem_ofPred_eq, tiedW_iff hL hπ]

theorem leafW_ren (hL : Laws w.ctx fk K) {π : Place} (hπ : oP K π) :
    LeafW w (rP fk π) ↔ LeafW w π := by
  obtain ⟨Φ, e⟩ := π
  have hΦ : oF K Φ := hπ
  have hreq : ∀ l, w.ctx.req (Φ.keyOf l) = none := req_keyOf hL hΦ
  have hreq' : ∀ l, w.ctx.req ((rF fk Φ).keyOf l) = none := req_keyOf_rF hL hΦ
  simp only [LeafW, rP_mk, rF_instance, rI_argument, rI_definition, hreq, hreq']
  constructor
  · rintro (h | ⟨l, fb, D, m, dd, h1, h2, h3, h4, h5, h6⟩)
    · exact Or.inl h
    · refine Or.inr ⟨l, fb, D, m, dd, h1, ?_, h3, h4, h5, h6⟩
      simpa using h2
  · rintro (h | ⟨l, fb, D, m, dd, h1, h2, h3, h4, h5, h6⟩)
    · exact Or.inl h
    · exact Or.inr ⟨l, fb, D, m, dd, h1, by simp [h2], h3, h4, h5, h6⟩

theorem μ_ren (hL : Laws w.ctx fk K) (hrows : ∀ k, K k → Key.rows (fk k) = Key.rows k) {π : Place}
    (hπ : oP K π) : μ w A (rP fk π) = μ w A π := by
  have hp : K π.frame.instance.path := oI_path K (oF_instance K hπ)
  unfold μ
  rw [leafW_ren hL hπ |> propext, rankW_ren hL hπ, layerW_ren hL hπ]
  simp only [rP, rF_instance, rI_path, rF_bound, List.length_map, hrows _ hp]

end Order

/-! ## Good places -/

section Good

variable {w : World} {A : Annotations}

mutual

theorem goodP_ren (hL : Laws w.ctx fk K) (hrows : ∀ k, K k → Key.rows (fk k) = Key.rows k) {π : Place} (h : GoodP w A π) : oP K π → GoodP w A (rP fk π) :=
  match h with
  | .mk ht hf => fun hπ => by
    obtain ⟨r, l, ht⟩ := ht
    exact .mk ⟨r, l, tiedW_ren hL hπ ht⟩ (goodF_ren hL hrows hf hπ)
termination_by structural h

theorem goodF_ren (hL : Laws w.ctx fk K) (hrows : ∀ k, K k → Key.rows (fk k) = Key.rows k) {Φ : Frame} (h : GoodF w A Φ) : oF K Φ → GoodF w A (rF fk Φ) :=
  match h with
  | @GoodF.mk _ _ i bs ow hi hb => fun hΦ => by
    have hΦ' := (oF_iff K (.mk i bs ow)).1 hΦ
    simp only [Frame.instance, Frame.bound] at hΦ'
    refine .mk (goodI_ren hL hrows hi hΦ'.1) fun k t j op hk => ?_
    rw [rBs_eq, List.getElem?_map] at hk
    obtain ⟨b, hb', hbe⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨⟨t0, j0⟩, op0⟩ := b
    simp only [Prod.mk.injEq] at hbe
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hbe
    have := goodB_ren hL hrows (hb k t0 _ _ hb') hΦ'.1 (fun b h => hΦ'.2 b h)
      (hΦ'.2 _ (List.mem_of_getElem? hb'))
    exact this
termination_by structural h

theorem goodB_ren (hL : Laws w.ctx fk K) (hrows : ∀ k, K k → Key.rows (fk k) = Key.rows k) {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} {k : Nat}
    {t : Thunk} {j : Nat} {op : Expr} (h : GoodB w A i bs ow k t j op) :
    oI K i → (∀ b ∈ bs, oT K b.1.1) → oT K t →
    GoodB w A (rI fk i) (rBs fk bs) ow k (rT fk t) j op :=
  match h with
  | .zero hb hg => fun hi hbs _ => by
    rw [rT_pending, rF_outside]
    refine .zero hb ?_
    have := goodP_ren hL hrows hg (oF_outside hi hbs k)
    rwa [rP_mk, rF_outside] at this
  | .pos hb hj ht => fun hi hbs htt => by
    refine .pos hb hj ?_
    have := goodT_ren hL hrows ht (oF_outside hi hbs k) htt
    rwa [rP_mk, rF_outside] at this
termination_by structural h

theorem goodI_ren (hL : Laws w.ctx fk K) (hrows : ∀ k, K k → Key.rows (fk k) = Key.rows k) {i : Instance} (h : GoodI w A i) : oI K i → GoodI w A (rI fk i) :=
  match h with
  | @GoodI.mk _ _ d p args hr ha => fun hi => by
    have hi' := (oI_mk K d p args).1 hi
    rw [rI_mk]
    refine .mk (by rw [hrows _ hi'.1]; exact hr) fun x hx => ?_
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
    exact goodA_ren hL hrows (ha x0 hx0) (hi'.2 x0 hx0)
termination_by structural h

theorem goodA_ren (hL : Laws w.ctx fk K) (hrows : ∀ k, K k → Key.rows (fk k) = Key.rows k) {d : Nat} {x : Nat × Thunk} (h : GoodA w A d x) :
    oT K x.2 → GoodA w A d (x.1, rT fk x.2) :=
  match h with
  | @GoodA.mk _ _ d l e Ψ hg hr => fun hx => by
    have hΨ : oF K Ψ := (oT_pending K e Ψ).1 hx
    rw [rT_pending]
    refine .mk (goodP_ren hL hrows hg hΨ) ?_
    rw [← rP_mk, rankW_ren hL (show oP K ⟨Ψ, e⟩ from hΨ)]
    exact hr
termination_by structural h

theorem goodT_ren (hL : Laws w.ctx fk K) (hrows : ∀ k, K k → Key.rows (fk k) = Key.rows k) {κ : Place} {t : Thunk} (h : GoodT w A κ t) :
    oP K κ → oT K t → GoodT w A (rP fk κ) (rT fk t) :=
  match h with
  | .ready hv => fun hκ ht => by
    rw [rT_ready]
    exact .ready (goodV_ren hL hrows hv hκ ((oT_ready K _).1 ht))
  | @GoodT.pending _ _ κ e Ψ hg hle => fun hκ ht => by
    have hΨ : oF K Ψ := (oT_pending K e Ψ).1 ht
    rw [rT_pending]
    refine .pending (goodP_ren hL hrows hg hΨ) ?_
    rw [← rP_mk, μ_ren hL hrows (show oP K ⟨Ψ, e⟩ from hΨ), μ_ren hL hrows hκ]
    exact hle
termination_by structural h

theorem goodV_ren (hL : Laws w.ctx fk K) (hrows : ∀ k, K k → Key.rows (fk k) = Key.rows k) {κ : Place} {v : Value} (h : GoodV w A κ v) :
    oP K κ → oV K v → GoodV w A (rP fk κ) (rV fk v) :=
  match h with
  | .bool => fun _ _ => .bool
  | .num => fun _ _ => .num
  | .radical => fun _ _ => .radical
  | .amt => fun _ _ => .amt
  | .text => fun _ _ => .text
  | .range ha hb => fun hκ hv => by
    rw [rV_range]
    have hv' := (oV_range K _ _).1 hv
    exact .range (goodV_ren hL hrows ha hκ hv'.1) (goodV_ren hL hrows hb hκ hv'.2)
  | @GoodV.list _ _ κ ts ht => fun hκ hv => by
    rw [rV_list]
    refine .list fun t' ht' => ?_
    obtain ⟨t, htm, rfl⟩ := List.mem_map.mp ht'
    exact goodT_ren hL hrows (ht t htm) hκ ((oV_list K ts).1 hv t htm)
  | @GoodV.inst _ _ κ i hi => fun _ hv => by
    rw [rV_inst]
    exact .inst (goodI_ren hL hrows hi ((oV_inst K i).1 hv))
  | @GoodV.keyed _ _ κ rows hi hv => fun hκ hvv => by
    have hv' := (oV_keyed K rows).1 hvv
    rw [rV_keyed]
    refine .keyed (fun r hr => ?_) (fun r hr x hx => ?_)
    · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact goodI_ren hL hrows (hi r0 hr0) (hv'.1 r0 hr0).1
    · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
      exact goodV_ren hL hrows (hv r0 hr0 x0 hx0) hκ ((hv'.1 r0 hr0).2 x0 hx0)
termination_by structural h

end

theorem goodP_iff (hL : Laws w.ctx fk K) (hrows : ∀ k, K k → Key.rows (fk k) = Key.rows k) {π : Place} (hπ : oP K π) : GoodP w A (rP fk π) ↔ GoodP w A π := by
  refine ⟨fun h => ?_, fun h => goodP_ren hL hrows h hπ⟩
  have := goodP_ren hL hrows h (oP_rP hL.keep hπ)
  rwa [rP_rP hL.inv] at this

end Good

/-! ## The places that change -/

section Changes

variable {w : World} {A : Annotations}

/-- **A place of the regions changes exactly when the renamed place changes.** -/
theorem chOfW_ren (hL : Laws w.ctx fk K)
    (hsup : ∀ Φ l, oF K Φ → w.Supplies Φ l → w.Supplies (rF fk Φ) l)
    (hrows : ∀ k, K k → Key.rows (fk k) = Key.rows k) :
    ∀ π, oP K π → chOfW w A π → chOfW w A (rP fk π) := by
  intro π
  induction π using (InvImage.wf (μ w A) wellFounded_lt).induction with
  | h π ih =>
    intro hπ hc
    rw [QueryDepthW.Fix.chOfW_eq] at hc ⊢
    obtain ⟨hg, hm⟩ := hc
    refine ⟨goodP_ren hL hrows hg hπ, ?_⟩
    rw [μ_ren hL hrows hπ]
    have hW : WLaws (w.withChanges fun ρ => μ w A ρ < μ w A π ∧ chOfW w A ρ) fk K :=
      { laws := hL
        sup := hsup
        ch := fun ρ hρ hc => by
          obtain ⟨hlt, hcρ⟩ := hc
          exact ⟨by rw [μ_ren hL hrows hρ]; exact hlt, ih ρ hlt hρ hcρ⟩
        rows := hrows }
    exact mayBePresent_ren hW hπ hm

theorem chOfW_iff (hL : Laws w.ctx fk K)
    (hsup : ∀ Φ l, oF K Φ → w.Supplies Φ l → w.Supplies (rF fk Φ) l)
    (hrows : ∀ k, K k → Key.rows (fk k) = Key.rows k) {π : Place} (hπ : oP K π) :
    chOfW w A (rP fk π) ↔ chOfW w A π := by
  refine ⟨fun h => ?_, chOfW_ren hL hsup hrows π hπ⟩
  have := chOfW_ren hL hsup hrows _ (oP_rP hL.keep hπ) h
  rwa [rP_rP hL.inv] at this

end Changes

end Ren

end Lemma.Ir
