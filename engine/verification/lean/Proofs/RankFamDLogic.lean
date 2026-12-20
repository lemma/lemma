module
public import Proofs.RankFamD0
public import Proofs.TypeSound.FR_Logic
public import Proofs.AnswerFinal

/-! Rank preservation for the logic forms: `and`, `or`, `choose` and `append`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace RankFamD

/-- The places that a step reads are framed, for a framed place that is no size. -/
theorem framedG_reads {c : Ctx} {A : Annotations} {M : Memo} {Φ : Frame} {e : Expr}
    {rs : List Place} {o : Outcome} (hS : StructuralSetup c A) (hF : FramedG c A ⟨Φ, e⟩)
    (hns : ∀ m u, e ≠ .sizeOf m u) (hM : MemoR c A M) (hstep : Step c M ⟨Φ, e⟩ rs o) :
    ∀ r ∈ rs, FramedG c A r := by
  rcases hF with ⟨d, Γ, a, hF', hocc, T, ht⟩ | ⟨m, u, j, hp, -⟩
  · have hmo : ∀ π o, M π = some o → OkO c A π o := fun π o h => (hM π o h).2.1
    exact stepFramed (framedFamilies) ⟨hS, hF', OkO.sound hmo, OkO.lit hmo⟩ hocc ht hstep
  · simp only [Place.mk.injEq] at hp
    exact absurd hp.2 (hns m u)

theorem chooses_val {M : Memo} {Φ : Frame} {bs : List (Expr × Expr)} {dd : Expr}
    {rs : List Place} {o : Outcome} (h : Chooses M Φ bs dd rs o) :
    (∀ r ∈ rs, ∃ x, r = ⟨Φ, x⟩ ∧ (x = dd ∨ ∃ cond body, (cond, body) ∈ bs ∧
      (x = cond ∨ x = body))) ∧
    ∀ v, o = .val v → ∃ x, ⟨Φ, x⟩ ∈ rs ∧ M ⟨Φ, x⟩ = some (.val v) := by
  induction h with
  | default hm =>
    refine ⟨?_, ?_⟩
    · intro r hr; simp at hr; subst hr; exact ⟨_, rfl, Or.inl rfl⟩
    · intro v hv; subst hv; exact ⟨_, by simp, hm⟩
  | @isTrue cond body rest d o hc hb =>
    refine ⟨?_, ?_⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, rfl, Or.inr ⟨cond, body, List.mem_cons_self .., Or.inl rfl⟩⟩
      · exact ⟨_, rfl, Or.inr ⟨cond, body, List.mem_cons_self .., Or.inr rfl⟩⟩
    · intro v hv; subst hv; exact ⟨_, by simp, hb⟩
  | @isFalse cond body rest d rs o hc hr ih =>
    refine ⟨?_, ?_⟩
    · intro r hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨_, rfl, Or.inr ⟨cond, body, List.mem_cons_self .., Or.inl rfl⟩⟩
      · obtain ⟨x, rfl, hx⟩ := ih.1 r hr'
        refine ⟨x, rfl, ?_⟩
        rcases hx with hx | ⟨c', b', hm, hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨c', b', List.mem_cons_of_mem _ hm, hx⟩
    · intro v hv
      obtain ⟨x, hx, hm⟩ := ih.2 v hv
      exact ⟨x, List.mem_cons_of_mem _ hx, hm⟩
  | @other cond body rest d o hc hn =>
    refine ⟨?_, ?_⟩
    · intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨_, rfl, Or.inr ⟨cond, body, List.mem_cons_self .., Or.inl rfl⟩⟩
    · intro v hv; exact absurd hv (hn v)

/-- The places that a logic form reads are parts of it in its frame. -/
theorem logic_reads {c : Ctx} {M : Memo} {Φ : Frame} {e : Expr} {rs : List Place} {o : Outcome}
    (hfam : Fam.logic e) (hstep : Step c M ⟨Φ, e⟩ rs o) :
    ∀ r ∈ rs, ∃ x, r = ⟨Φ, x⟩ ∧ x ∈ e.parts := by
  cases e with
  | and es =>
    cases hstep with
    | and hG ho =>
      intro r hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (Lemma.Ir.QueryDepthW.TS.seekGetJunction_sub hG r hr)
      exact ⟨x, rfl, by simpa [Expr.parts] using hx⟩
  | or es =>
    cases hstep with
    | or hG ho =>
      intro r hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (Lemma.Ir.QueryDepthW.TS.seekGetJunction_sub hG r hr)
      exact ⟨x, rfl, by simpa [Expr.parts] using hx⟩
  | choose dd bs ty =>
    cases hstep with
    | choose hC =>
      intro r hr
      obtain ⟨x, rfl, hx⟩ := (chooses_val hC).1 r hr
      refine ⟨x, rfl, ?_⟩
      rcases hx with rfl | ⟨cond, body, hm, hx⟩
      · simp [Expr.parts]
      · have hm' := List.mem_reverse.mp hm
        simp only [Expr.parts, List.mem_cons, List.mem_flatMap]
        refine Or.inr ⟨(cond, body), hm', ?_⟩
        rcases hx with rfl | rfl <;> simp
  | append a b =>
    cases hstep with
    | append hG ho =>
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨_, rfl, by simp [Expr.parts]⟩
  | _ => exact hfam.elim

end RankFamD

open RankFamD

theorem rankFam_logic : RankFam Fam.logic := by
  intro c A M Φ e rs o hS hfam hF hM hlow hstep
  have hR := hS.ranked
  have hn : e.bodyOp? = none := by cases e <;> simp_all [Fam.logic, Expr.bodyOp?]
  have hg : ¬ e.IsGiven := by cases e <;> simp_all [Fam.logic, Expr.IsGiven]
  have hns : ∀ m u, e ≠ .sizeOf m u := by
    intro m u h; subst h; exact hfam
  obtain ⟨hG, hT, hTy, hFr⟩ := hF
  have hreads := logic_reads hfam hstep
  have hG' := framedG_reads hS hG hns hM hstep
  have hFrames : ∀ r ∈ rs, FramedR c A r := by
    intro r hr
    obtain ⟨x, rfl, hx⟩ := hreads r hr
    refine ⟨hG' _ hr, ?_, tiedTy_frame hTy x, hFr⟩
    obtain ⟨r0, l0, d, Γ, ops, a, hd, hocc, hm⟩ := hT
    obtain ⟨pa, ht, -⟩ := Ctx.tied_part hR hd hocc hx hn hg (hocc.part_not_sizeOf hS hx hn hg)
    exact ⟨_, _, ht⟩
  refine ⟨hFrames, ?_⟩
  intro v hv
  have hbool : ∀ {b : Bool} {os : List Outcome}, junction b os = some o →
      ∃ S : Frame → Prop, (∀ Ψ, S Ψ → FrameClosed c A S Ψ) ∧ ValRk c A S ⟨Φ, e⟩ v := by
    intro b os ho
    have hb := FLogic.junction_bool b ho
    rw [hv] at hb
    obtain ⟨x, rfl⟩ : ∃ x, v = .bool x := hb
    exact ⟨fun _ => False, fun _ h => h.elim, .bool⟩
  cases e with
  | and es => cases hstep with
    | and hG ho => exact hbool ho
  | or es => cases hstep with
    | or hG ho => exact hbool ho
  | choose dd bs ty =>
    cases hstep with
    | choose hC =>
      obtain ⟨x, hx, hm⟩ := (chooses_val hC).2 v hv
      obtain ⟨S, hcl, hvr⟩ := (hM _ _ hm).2.2 v rfl
      exact ⟨S, hcl, valRk_mono (fun _ h => h) (lower_up (hlow _ hx)) hvr⟩
  | append a b =>
    cases hstep with
    | append hG ho =>
      rcases Lemma.Ir.FSeek.strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, hvs, hap⟩
      · simp at hv
      · obtain ⟨va, vb, t1, t2, rfl, hva, hvb, rfl⟩ := FLogic.appendOut_cases hap
        have hF2 := Lemma.Ir.FPrim.Gets.values hG hvs
        cases hF2 with
        | cons h1 t =>
          cases t with
          | cons h2 _ =>
            simp only [Outcome.val.injEq] at hv
            subst hv
            obtain ⟨S1, c1, v1⟩ := (hM _ _ h1).2.2 va rfl
            obtain ⟨S2, c2, v2⟩ := (hM _ _ h2).2.2 vb rfl
            have l1 := lower_up (hlow ⟨Φ, a⟩ (by simp))
            have l2 := lower_up (hlow ⟨Φ, b⟩ (by simp))
            have s1 : ∀ Ψ, S1 Ψ → (S1 Ψ ∨ S2 Ψ) := fun _ h => Or.inl h
            have s2 : ∀ Ψ, S2 Ψ → (S1 Ψ ∨ S2 Ψ) := fun _ h => Or.inr h
            refine ⟨fun Ψ => S1 Ψ ∨ S2 Ψ, ?_, ?_⟩
            · intro Ψ hΨ
              rcases hΨ with h | h
              · exact Lemma.Ir.FrameClosed.mono s1 (c1 Ψ h)
              · exact Lemma.Ir.FrameClosed.mono s2 (c2 Ψ h)
            · refine .list fun t ht => ?_
              rcases List.mem_append.mp ht with ht | ht
              · exact thunkRk_mono s1 l1 (valRk_asList v1 hva t ht)
              · exact thunkRk_mono s2 l2 (valRk_asList v2 hvb t ht)
  | _ => exact hfam.elim

end Lemma.Ir
