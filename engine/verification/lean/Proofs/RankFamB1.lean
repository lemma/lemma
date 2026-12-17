module
public import Proofs.RankInvSpec

/-! The preservation lemma of the forms that read: a member, a binder and a projection. Every place
they read is a hit of the memo, so it is framed and ranked by the memo; what is left is that the
thunks of the value of a read place are below the place that reads it. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- What is below a place that holds a value is below every place that is above it. -/
theorem ValRk.up {c : Ctx} {A : Annotations} {S : Frame → Prop} {κ κ' : Place}
    (h : ∀ x, c.Lower A x κ → c.Lower A x κ') {v : Value} (hv : ValRk c A S κ v) :
    ValRk c A S κ' v := by
  refine ValRk.rec (motive_1 := fun v0 _ => ValRk c A S κ' v0)
    (motive_2 := fun t0 _ => ThunkRk c A S κ' t0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hv
  · exact .bool
  · exact .num
  · exact .amt
  · exact .radical
  · exact .text
  · intro _ _ _ _ ih1 ih2; exact .range ih1 ih2
  · intro _ _ ih; exact .list fun t hmem => ih t hmem
  · intro _ hs hr; exact .inst hs hr
  · intro _ h1 h2 _ ih; exact .keyed h1 h2 fun r hr v hv => ih r hr v hv
  · intro _ _ ih; exact .ready ih
  · intro _ _ hp hl; exact .pending hp (h _ hl)

theorem ThunkRk.up {c : Ctx} {A : Annotations} {S : Frame → Prop} {κ κ' : Place}
    (h : ∀ x, c.Lower A x κ → c.Lower A x κ') {t : Thunk} (ht : ThunkRk c A S κ t) :
    ThunkRk c A S κ' t := by
  cases ht with
  | ready hv => exact .ready (ValRk.up h hv)
  | pending hp hl => exact .pending hp (h _ hl)

/-- The value of a place that is read by a higher place is ranked for that place. -/
theorem RankV.lower {c : Ctx} {A : Annotations} {π π' : Place} {o : Outcome}
    (hl : c.Lower A π π') (h : RankV c A π o) : RankV c A π' o := by
  intro v hv
  obtain ⟨S, hS, hr⟩ := h v hv
  exact ⟨S, hS, hr.up fun x hx => c.lower_trans A hx hl⟩

/-- The preservation lemma of the forms that read: a member, a binder and a projection. -/
theorem rankFam_read : RankFam Fam.read := by
  intro c A L M Φ e rs o hS hfam hπ hM hlow hstep
  have hmemo : ∀ π o, M π = some o → FramedR c A π ∧ RankV c A π o :=
    fun π o h => ⟨(hM π o h).1, (hM π o h).2.2⟩
  cases e <;> try exact hfam.elim
  case name l =>
    cases hstep with
    | name hD hm h =>
      refine ⟨fun r hr => ?_, ?_⟩
      · simp only [List.mem_singleton] at hr
        subst hr
        exact (hmemo _ _ h).1
      · exact RankV.lower (hlow _ (by simp)) (hmemo _ _ h).2
  case binder k =>
    cases hstep with
    | binder ht hf =>
      cases hf with
      | ready =>
        refine ⟨fun r hr => by simp at hr, ?_⟩
        intro v hv
        simp only [Outcome.val.injEq] at hv
        subst hv
        obtain ⟨S, hSΦ, hcl⟩ := hπ.2.2.2
        have hne := hπ.2.1
        obtain ⟨r0, l0, d0, Γ0, ns0, ops0, a0, -, hocc, -⟩ := id hne
        obtain ⟨x, hx⟩ : ∃ x, Φ.bound[k]? = some x := by
          simp only [Frame.binders, List.getElem?_map, Option.map_eq_some_iff] at ht
          obtain ⟨x, hx, -⟩ := ht
          exact ⟨x, hx⟩
        have hop : Φ.operators[k]? = some x.2 := by
          simp [Frame.operators, hx]
        obtain ⟨Γ1, ns1, ops1, ao, al, ab, l, b, h1, h2, h3, h4⟩ := hocc.operatorAt k hop
        refine ⟨S, hcl, ?_⟩
        exact ValRk.up (fun y hy => Ctx.lower_binder hS.planned.haccepted.hranked hop h2
          (OccR.operand_not_sizeOf hS h1 h2).1 hne hy) ((hcl _ hSΦ).2.2.1 k _ ht _ l b hop h2)
      | pending h =>
        refine ⟨fun r hr => ?_, ?_⟩
        · simp only [List.mem_singleton] at hr
          subst hr
          exact (hmemo _ _ h).1
        · exact RankV.lower (hlow _ (by simp)) (hmemo _ _ h).2
  case project e1 l ds ty =>
    cases hstep with
    | project he hD hm h =>
      refine ⟨fun r hr => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact (hmemo _ _ he).1
        · exact (hmemo _ _ h).1
      · exact RankV.lower (hlow _ (by simp)) (hmemo _ _ h).2
    | projectNone he hn =>
      refine ⟨fun r hr => ?_, fun v hv => (hn v hv).elim⟩
      simp only [List.mem_singleton] at hr
      subst hr
      exact (hmemo _ _ he).1

end Lemma.Ir
