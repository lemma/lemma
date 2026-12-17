module
public import Proofs.RankFamA7

/-! `RankFam Fam.apply`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace RankA

theorem path_not_row {P : Key} {n : Nat} {ps : List Nat} {q : Key} {l0 k : Nat} :
    P ++ [Segment.application n] ++ ps.map Segment.position ≠ q ++ [.label l0, .position k] := by
  intro h
  have h' := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append] at h'
  rw [← List.map_reverse] at h'
  rcases hr : ps.reverse with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> rw [hr] at h' <;> simp at h'

/-- The instance that an application makes is as a request makes it. -/
theorem apply_instReq {c : Ctx} {A : Annotations} (hS : StructuralSetup c A) {Φ : Frame}
    {f n : Nat} {args : List (Nat × Expr)}
    (hFr : ∃ (d : Nat) (Γ : Scope) (a : Ann) (ns : List Nat), FrameTyFor .structural c.prog A Φ Γ ns ∧
      Occ c.prog A d Γ ns (.apply f n args) a ∧ ∃ T, Typed c.prog Γ (.apply f n args) T)
    (hsite : ∀ d, c.evidence.site Φ.instance.path = some d → d = Φ.instance.definition) :
    InstReq c (.mk f (Φ.instance.path ++ [.application n] ++ Φ.positions.map Segment.position)
      (args.map fun a => (a.1, Thunk.pending a.2 Φ))) := by
  refine ⟨fun q l0 k h => (path_not_row h).elim, ?_⟩
  intro l' hreq
  obtain ⟨p, l, d, D, m, hk, hs, hD, hm, hg, -, hseal⟩ := hS.intake.legal _ hreq
  obtain ⟨hp, hl⟩ := List.append_inj' hk (by simp)
  simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
  subst hl
  subst hp
  obtain ⟨hpos, hdf, hsealed⟩ := apply_site hS hFr hsite d hs
  subst hdf
  refine ⟨?_, ?_⟩
  · cases hA : (Instance.mk d (Φ.instance.path ++ [.application n] ++
        Φ.positions.map Segment.position) (args.map fun a => (a.1, Thunk.pending a.2 Φ))).argument
        l' with
    | none => rfl
    | some t =>
      obtain ⟨hmem, -⟩ := argument_mem hA
      exfalso
      apply hseal
      have := hsealed l' hmem
      show c.evidence.Sealed (Φ.instance.path ++ [.application n] ++
        Φ.positions.map Segment.position) l'
      rw [hpos]
      simpa using this
  · intro D' m' hD' hm'
    have hDD : D' = D := by
      have : c.prog.definitions[d]? = some D' := hD'
      rw [hD] at this
      exact (Option.some.inj this).symm
    subst hDD
    rw [hm] at hm'
    cases hm'
    have hmem := List.mem_of_find?_eq_some hm
    have hlab : m.label = l' := by simpa using List.find?_some hm
    have hmo := (hS.typed.2.2 _ _ hD).2.1 m hmem
    have h6 := hmo.2.2.2.2.2.1
    cases hx : m.expr with
    | given l'' fb =>
      have := h6 l'' fb hx
      exact ⟨fb, by rw [this, hlab]⟩
    | _ => rw [hx] at hg; exact hg.elim

/-- The instance that an application makes is well typed. -/
theorem apply_instTy {c : Ctx} {A : Annotations} {M : Memo} {Φ : Frame} {f n : Nat}
    {args : List (Nat × Expr)} (hS : StructuralSetup c A) (hM : MemoR c A M)
    (hG : FramedGFor .structural c A ⟨Φ, .apply f n args⟩) :
    InstTyFor .structural c.prog A (.mk f (Φ.instance.path ++ [.application n] ++ Φ.positions.map Segment.position)
      (args.map fun a => (a.1, Thunk.pending a.2 Φ))) := by
  rcases hG with ⟨d, Γ, a, ns, hFr, hocc, T, ht⟩ | ⟨m, u, j, hp, -⟩
  · have hmo : ∀ π o, M π = some o → OkO c A π o := fun π o h => (hM π o h).2.1
    obtain ⟨T', -, hP⟩ := Typed.principal ht
    have hout := (familiesFor .structural).apply c A ⟨0,0⟩ M Φ Γ ns d (.apply f n args) a T' []
      (.val (.inst (.mk f (Φ.instance.path ++ [.application n] ++
        Φ.positions.map Segment.position) (args.map fun a => (a.1, Thunk.pending a.2 Φ))))) trivial
      ⟨hS, hFr, OkO.sound hmo, OkO.lit hmo⟩ hocc hP Step.apply
    have hv' : ValTyFor .structural c.prog A Φ _ T' a.length := hout
    cases hP with
    | apply ha hb hw =>
      cases hv' with
      | scalar h => exact h.elim
      | inst hi hs => exact hi
  · simp only [Place.mk.injEq] at hp
    cases hp.2

end RankA

open RankA

theorem rankFam_apply : RankFam Fam.apply := by
  intro c A M Φ e rs o hS hF hπ hM hlow hstep
  cases hstep with
  | @apply Φ' f n args =>
    refine ⟨by simp, ?_⟩
    intro v hv
    cases hv
    obtain ⟨hG, hT, -, hFrk⟩ := hπ
    have hFr : ∃ (d : Nat) (Γ : Scope) (a : Ann) (ns : List Nat), FrameTyFor .structural c.prog A Φ Γ ns ∧
        Occ c.prog A d Γ ns (.apply f n args) a ∧ ∃ T, Typed c.prog Γ (.apply f n args) T := by
      rcases hG with h | ⟨m, u, j, hp, -⟩
      · exact h
      · simp only [Place.mk.injEq] at hp
        cases hp.2
    have hsite := frameRk_site hFrk
    have hI := apply_instReq hS hFr hsite
    have hTy := apply_instTy hS hM hG
    obtain ⟨S, hSΦ, hcl⟩ := hFrk
    let S' : Frame → Prop := fun Ψ => S Ψ ∨ Ψ = (Instance.mk f
      (Φ.instance.path ++ [.application n] ++ Φ.positions.map Segment.position)
      (args.map fun a => (a.1, Thunk.pending a.2 Φ))).sizeFrame
    have hsub : ∀ Ψ, S Ψ → S' Ψ := fun Ψ h => Or.inl h
    refine ⟨S', ?_, .inst (Or.inr rfl) hI⟩
    intro Ψ hΨ
    rcases hΨ with hΨ | rfl
    · exact frameClosed_mono hsub (hcl Ψ hΨ)
    · refine sizeFrame_closed ?_ ?_ hI hTy ?_
      · intro l e' Φ' hl
        obtain ⟨-, x, hx, ht⟩ := argument_mem hl
        cases ht
        obtain ⟨hTp, hr⟩ := apply_arg_tied hS hT hx
        exact ⟨⟨hTp, frameRk_tiedTy ⟨S, hSΦ, hcl⟩ _, Or.inl hSΦ⟩, hr⟩
      · intro l fb v hl
        obtain ⟨-, x, hx, ht⟩ := argument_mem hl
        cases ht
      · intro d hs
        exact (apply_site hS hFr hsite d hs).2.1
  | _ => exact hF.elim

end Lemma.Ir
