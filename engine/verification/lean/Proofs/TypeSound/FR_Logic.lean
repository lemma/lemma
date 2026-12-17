module
public import Proofs.OccurrenceShape
public import Proofs.TypeSound.Spec2
public import Proofs.TypeSound.Infra
public import Proofs.TypeSound.F_Logic

/-! The framing lemma of the logic forms: `and`, `or`, `choose` and `append`. -/

@[expose] public section

namespace Lemma.Ir

variable {mode : LengthMode}

open Classical

namespace FRLogic

theorem GetJunction.sub {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) : ∀ r ∈ rs, r ∈ ps := by
  induction h with
  | nil => simp
  | hit => intro r hr; exact List.mem_cons.mpr (Or.inl (by simpa using hr))
  | next _ _ _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih r hr)

theorem Chooses.sub {M : Memo} {Φ : Frame} {bs : List (Expr × Expr)} {dd : Expr}
    {rs : List Place} {o : Outcome} (h : Chooses M Φ bs dd rs o) :
    ∀ r ∈ rs, r.frame = Φ ∧ (r.expr = dd ∨ ∃ cond body, (cond, body) ∈ bs ∧
      (r.expr = cond ∨ r.expr = body)) := by
  induction h with
  | default => intro r hr; simp at hr; subst hr; simp
  | @isTrue cond body _ _ _ _ _ =>
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨rfl, Or.inr ⟨cond, body, List.mem_cons_self .., Or.inl rfl⟩⟩
    · exact ⟨rfl, Or.inr ⟨cond, body, List.mem_cons_self .., Or.inr rfl⟩⟩
  | @isFalse cond body _ _ _ _ _ _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨rfl, Or.inr ⟨cond, body, List.mem_cons_self .., Or.inl rfl⟩⟩
    · obtain ⟨hf, hx⟩ := ih r hr
      refine ⟨hf, ?_⟩
      rcases hx with hx | ⟨c', b', hm, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨c', b', List.mem_cons_of_mem _ hm, hx⟩
  | @other cond body _ _ _ _ _ =>
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨rfl, Or.inr ⟨cond, body, List.mem_cons_self .., Or.inl rfl⟩⟩

/-- A part of an expression, in the same frame, is a place of the program in a well-typed frame. -/
theorem framed_part {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame}
    {Γ : Scope} {ns : List Nat} {d : Nat} {e : Expr} {a : Ann}
    (H : LocalHypFor mode c A L Mi Φ Γ ns) (ho : Occ c.prog A d Γ ns e a)
    (hl : a.parts.length = e.parts.length) (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven)
    {x : Expr} (hx : x ∈ e.parts) {T : Ty} (hT : Typed c.prog Γ x T) :
    ∃ (d' : Nat) (Γ' : Scope) (a' : Ann) (ns' : List Nat),
      FrameTyFor mode c.prog A (Place.mk Φ x).frame Γ' ns' ∧ Occ c.prog A d' Γ' ns' (Place.mk Φ x).expr a' ∧
      ∃ T', Typed c.prog Γ' (Place.mk Φ x).expr T' := by
  obtain ⟨pa, hpa⟩ := FLogic.exists_mem_zip hl hx
  exact ⟨d, Γ, pa, ns, H.frame, Occ.part ho hpa hn hg, T, hT⟩

end FRLogic

theorem framedFam_logic : FramedFamFor mode Fam.logic := by
  intro c A L Mi Φ Γ ns d e a T rs o hfam hL hOcc hTP hStep r hr
  have hS := hL.setup
  have hl := hOcc.arity (LengthMode.structure_of_check hS).shaped
  cases e with
  | and es =>
    cases hTP with
    | and hT =>
    cases hStep with
    | and hG =>
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (FRLogic.GetJunction.sub hG r hr)
      exact FRLogic.framed_part hL hOcc hl (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
        (by simpa [Expr.parts] using hx) (hT x hx)
  | or es =>
    cases hTP with
    | or hT =>
    cases hStep with
    | or hG =>
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (FRLogic.GetJunction.sub hG r hr)
      exact FRLogic.framed_part hL hOcc hl (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
        (by simpa [Expr.parts] using hx) (hT x hx)
  | choose dd bs ty =>
    cases hTP with
    | choose hd hc hb hw =>
    cases hStep with
    | choose hC =>
      obtain ⟨hf, hx⟩ := FRLogic.Chooses.sub hC r hr
      obtain ⟨rf, rx⟩ := r
      simp only at hf hx
      subst hf
      have hn : (Expr.choose dd bs T).bodyOp? = none := by simp [Expr.bodyOp?]
      have hg : ¬ (Expr.choose dd bs T).IsGiven := by simp [Expr.IsGiven]
      rcases hx with rfl | ⟨cond, body, hm, hx⟩
      · exact FRLogic.framed_part hL hOcc hl hn hg (by simp [Expr.parts]) hd
      · have hm' : (cond, body) ∈ bs.reverse → (cond, body) ∈ bs := fun h => List.mem_reverse.mp h
        rcases hx with h | h
        · rw [h]
          exact FRLogic.framed_part hL hOcc hl hn hg
            (by simp only [Expr.parts, List.mem_cons, List.mem_flatMap]
                exact Or.inr ⟨(cond, body), hm' hm, by simp⟩) (hc _ (hm' hm))
        · rw [h]
          exact FRLogic.framed_part hL hOcc hl hn hg
            (by simp only [Expr.parts, List.mem_cons, List.mem_flatMap]
                exact Or.inr ⟨(cond, body), hm' hm, by simp⟩) (hb _ (hm' hm))
  | append x y =>
    cases hTP with
    | append hx hy hw =>
    cases hStep with
    | append hG ho =>
      have hn : (Expr.append x y).bodyOp? = none := by simp [Expr.bodyOp?]
      have hg : ¬ (Expr.append x y).IsGiven := by simp [Expr.IsGiven]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact FRLogic.framed_part hL hOcc hl hn hg (by simp [Expr.parts]) hx
      · exact FRLogic.framed_part hL hOcc hl hn hg (by simp [Expr.parts]) hy
  | _ => exact hfam.elim

end Lemma.Ir
