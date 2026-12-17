module
public import Proofs.RankFamC1

/-! The preservation lemma of `given` (`ReadsSup`, `Ranked`): the places that its rule reads are
framed and ranked, and its outcome is ranked. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace RankFamC

/-- A member with a `given` expression, in a definition of the program, is the `given` of its own
label. -/
theorem given_of_isGiven {c : Ctx} {A : Annotations} (hS : StructuralSetup c A) {d l : Nat}
    {D : Definition} {m : MemberDecl} (hD : c.prog.definitions[d]? = some D)
    (hm : D.member l = some m) (hg : m.expr.IsGiven) : ∃ fb, m.expr = .given l fb := by
  have hmem : m ∈ D.members := List.mem_of_find?_eq_some hm
  have hlab : m.label = l := by simpa using List.find?_some hm
  obtain ⟨l2, fb, hexp⟩ : ∃ l2 fb, m.expr = .given l2 fb := by
    revert hg
    cases hx : m.expr <;> simp [Expr.IsGiven]
  have hok := ((hS.typed.2.2 d D hD).2.1 m hmem)
  have hl2 : l2 = m.label := hok.2.2.2.2.2.1 l2 fb hexp
  exact ⟨fb, by rw [hexp, hl2, hlab]⟩

/-- The rows that a request makes of a list of the instance `d0` at the path `p`: the row paths are
at the site of the definition of their elements, and a request key below a row is of a `given`. -/
theorem rows_ok {c : Ctx} {A : Annotations} (hS : StructuralSetup c A) {p : Key}
    {d0 l dd : Nat} {D : Definition} {m : MemberDecl}
    (hsite : ∀ d, c.evidence.site p = some d → d = d0)
    (hD : c.prog.definitions[d0]? = some D) (hm : D.member l = some m)
    (hr : c.req (p ++ [.label l]) ≠ none)
    (hty : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) (j : Nat) :
    (∀ d, c.evidence.site (p ++ [.label l, .position j]) = some d → d = dd) ∧
      InstReq c (.mk dd (p ++ [.label l, .position j]) []) := by
  have hs : ∀ d, c.evidence.site (p ++ [.label l, .position j]) = some d → d = dd := by
    intro d hd
    obtain ⟨d0', D0, m0, hs0, hD0, hm0, hty0⟩ := FramesSitedProof.site_row_inv (Ctx.sitesRight c) hd
    have h0 := hsite d0' hs0
    subst h0
    have hDD : D0 = D := Option.some.inj (hD0.symm.trans hD)
    subst hDD
    have hmm : m0 = m := Option.some.inj (hm0.symm.trans hm)
    subst hmm
    rcases hty with h | h <;> rcases hty0 with h0 | h0 <;> rw [h] at h0 <;> simp at h0
    · exact h0.symm
    · exact h0.symm
  refine ⟨hs, fun q l₀ k hq => ?_, fun l' hk => ?_⟩
  · simp only [Instance.path] at hq
    have h1 := List.append_inj' hq (by simp)
    obtain ⟨rfl, hn⟩ := h1
    simp only [List.cons.injEq, Segment.label.injEq, Segment.position.injEq, and_true] at hn
    obtain ⟨rfl, -⟩ := hn
    exact hr
  · refine ⟨by simp [Instance.argument, Instance.arguments], ?_⟩
    intro D' m' hD' hm'
    obtain ⟨p', l2, d, D1, m1, hkey, hs1, hD1, hm1, hg, -⟩ := hS.intake.legal _ hk
    have h1 := List.append_inj' hkey (by simp)
    obtain ⟨rfl, hl2⟩ := h1
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl2
    subst hl2
    have hd := hs d hs1
    subst hd
    have hDD : D1 = D' := Option.some.inj (hD1.symm.trans hD')
    subst hDD
    have hmm : m1 = m' := Option.some.inj (hm1.symm.trans hm')
    subst hmm
    exact given_of_isGiven hS hD1 hm1 hg

/-- A frame of no binder, of an instance with no argument, as a request makes it, typed and sited,
is good. -/
theorem frameRk_noArgs {c : Ctx} {A : Annotations} {i : Instance} (harg : i.arguments = [])
    (hreq : InstReq c i) (hty : InstTyFor .structural c.prog A i)
    (hsite : ∀ d, c.evidence.site i.path = some d → d = i.definition) :
    FrameRk c A i.sizeFrame := by
  refine ⟨fun Ψ => Ψ = i.sizeFrame, rfl, ?_⟩
  intro Ψ hΨ
  subst hΨ
  have hbs : i.sizeFrame.binders = [] := by simp [Instance.sizeFrame, Frame.binders, Frame.bound]
  have harg' : ∀ l, i.argument l = none := by intro l; simp [Instance.argument, harg]
  refine ⟨?_, ?_, ?_, ?_, hreq, hty, hsite, ?_⟩
  · intro k e' Φ' hk; simp [hbs] at hk
  · intro l e' Φ' hl
    have : i.sizeFrame.instance.argument l = none := harg' l
    rw [this] at hl; simp at hl
  · intro k v hk; simp [hbs] at hk
  · intro l fb v hl
    have : i.sizeFrame.instance.argument l = none := harg' l
    rw [this] at hl; simp at hl
  · intro x d Γ ns ops a hd hocc
    obtain ⟨hΓ, hns⟩ := OccR.of_noBinders hocc rfl
    subst hΓ hns
    subst hd
    exact ((infraFor .structural).frameOfInstance c.prog A i hty).2

/-- The value that a supplied value is read to is ranked, when the rows that it makes are good. -/
theorem readsSup_rank {c : Ctx} {A : Annotations} {M : Memo} {Φ : Frame} {i : Instance}
    {l : Nat} {Tm T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome} {κ : Place}
    (hrow : ∀ dd j, (T = .list (.inst {dd}) ∨ T = .list (.row dd)) →
      FrameRk c A (Instance.mk dd (i.path ++ [.label l, .position (j + 1)]) []).sizeFrame ∧
        InstReq c (.mk dd (i.path ++ [.label l, .position (j + 1)]) []))
    (h : ReadsSup c M Φ i l Tm T rv rs o) : ∀ v, o = .val v → ValRk c A (FrameRk c A) κ v := by
  intro v hv
  by_cases hT : ∀ e, T ≠ .list e
  · exact valRk_flat (readsSup_flat hT h v hv)
  · push Not at hT
    obtain ⟨e, rfl⟩ := hT
    cases h with
    | wrong _ => simp [Ctx.raise] at hv
    | list hs hr ho =>
      subst hv
      obtain ⟨vs, hos, hf⟩ := BoundProof.strict_val ho
      simp only [Option.some.injEq, Outcome.val.injEq] at hf
      subst hf
      refine ValRk.list ?_
      intro t ht
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
      refine ThunkRk.ready (valRk_flat ?_)
      exact readsItems_flat hr (.val w) (by rw [hos]; exact List.mem_map.mpr ⟨w, hw, rfl⟩) w rfl
    | rowsInst hS =>
      cases hv
      refine ValRk.list ?_
      intro t ht
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
      obtain ⟨h1, h2⟩ := hrow _ j (Or.inl (by rw [hS]))
      exact ThunkRk.ready (ValRk.inst h1 h2)
    | rowsRow =>
      cases hv
      refine ValRk.list ?_
      intro t ht
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
      obtain ⟨h1, h2⟩ := hrow _ j (Or.inr rfl)
      exact ThunkRk.ready (ValRk.inst h1 h2)

end RankFamC

theorem rankFam_given : RankFam Fam.given := by
  intro c A M Φ e rs o hS hF hFr hM hlow hstep
  refine ⟨step_reads_framedR hM hstep, ?_⟩
  obtain ⟨l, fb, rfl⟩ : ∃ l fb, e = .given l fb := by
    cases e <;> first | exact ⟨_, _, rfl⟩ | exact hF.elim
  rw [RankFamE.rankV_iff]
  intro v hv
  have hcl := RankFamE.frameRk_closed hFr.2.2.2
  have hΦ := RankFamC.given_frame hS hFr.2.1
  have hpl : (⟨Φ, .given l fb⟩ : Place) = ⟨Φ.instance.frame l, .given l fb⟩ :=
    congrArg (fun F => (⟨F, .given l fb⟩ : Place)) hΦ
  cases hstep with
  | givenPresent hb hr => simp [Ctx.raise] at hv
  | givenBound hb hf =>
    cases hf with
    | ready =>
      cases hv
      rw [hpl]
      exact hcl.2.2.2.1 l fb _ hb
    | pending h =>
      obtain ⟨-, hR⟩ := hM _ _ h
      exact RankFamE.valRk_lower (hlow _ (List.mem_singleton_self _))
        ((RankFamE.rankV_iff.mp hR.2) v hv)
  | @givenSupplied Φ' l' fb' D m rv rr o' hb hD hm hr hs =>
    refine RankFamC.readsSup_rank ?_ hs v hv
    intro dd j hty
    obtain ⟨hs', hq⟩ := RankFamC.rows_ok hS hcl.2.2.2.2.2.2.1 hD hm (by rw [hr]; simp) hty (j + 1)
    exact ⟨RankFamC.frameRk_noArgs rfl hq (InstTy.mk (by simp) (by simp)) hs', hq⟩
  | givenFallback hb hr h =>
    obtain ⟨-, hR⟩ := hM _ _ h
    exact RankFamE.valRk_lower (hlow _ (List.mem_singleton_self _))
      ((RankFamE.rankV_iff.mp hR.2) v hv)

end Lemma.Ir
