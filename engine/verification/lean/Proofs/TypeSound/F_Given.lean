module
public import Proofs.OccurrenceShape
public import Proofs.TypeSound.P_Forces
public import Proofs.TypeSound.Infra

/-! Local soundness of `given`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace FGiven

theorem member_eq {D : Definition} {l : Nat} {m : MemberDecl}
    (hnd : (D.members.map (·.label)).Nodup) (hm : m ∈ D.members) (hl : m.label = l) :
    D.member l = some m := by
  unfold Definition.member
  cases hf : D.members.find? (·.label = l) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf m hm
    simp [hl] at this
  | some m1 =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp at h2
    have := List.inj_on_of_nodup_map hnd h1 hm (h2.trans hl.symm)
    rw [this]

theorem outcomeTy_frame (I : Infra) {P : Program} {A : Annotations} {Φ Φ' : Frame} {T : Ty}
    {o : Outcome} (h : OutcomeTy P A Φ T o) (hi : Φ.instance = Φ'.instance) :
    OutcomeTy P A Φ' T o := by
  cases o with
  | val v => exact I.valTyFrame.1 P A Φ Φ' v T (Or.inl hi) h
  | violation S hS => trivial

end FGiven

theorem soundFam_given (I : Infra) : SoundFam Fam.given := by
  intro c A Mi Φ Γ d e a T rs o hF hl hocc hP hstep
  obtain ⟨l, fb, rfl⟩ : ∃ l fb, e = .given l fb := by
    cases e <;> first | exact ⟨_, _, rfl⟩ | exact hF.elim
  have setup := hl.setup
  obtain ⟨hΓ, ha, D, m, hD, hm, hmexpr, hml⟩ := setup.typed.given_root hocc
  subst hΓ
  have hnd := (setup.typed.2.2 d D hD).1.1
  have hmem : D.member l = some m := FGiven.member_eq hnd hm hml
  cases hP with
  | given hT hf =>
    have hmT : m.ty = T := by
      simp only [Program.memberTy, hD] at hT
      obtain ⟨a', ha', hty⟩ := by simpa using hT
      rw [hmem] at ha'
      cases ha'
      exact hty
    have hlenfb : fb.toList.length = a.parts.length := by
      simpa [Expr.parts] using (hocc.arity setup.shaped).symm
    obtain ⟨hw, hi, hdef, hlen0, hb0⟩ := hl.frame
    cases hstep with
    | givenPresent hb hr => trivial
    | givenBound hb hf' =>
      obtain ⟨d', p, args, hΦ⟩ : ∃ d' p args, Φ.instance = .mk d' p args := by
        cases h : Φ.instance with
        | mk d' p args => exact ⟨_, _, _, rfl⟩
      rw [hΦ] at hb hi hdef
      have hd' : d' = d := hdef
      subst hd'
      unfold Instance.argument at hb
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hb
      have hxm := List.mem_of_find?_eq_some hx
      have hxl : x.1 = l := by simpa using List.find?_some hx
      cases hi with
      | mk hb'' hs' =>
        have hth := hs' x hxm D m hD (by rw [hxl]; exact hmem)
        rw [hxl, hmT] at hth
        have hf2 := I.forcesTyped c A Mi _ _ T rs o hl.sound hf' hth
        exact FGiven.outcomeTy_frame I hf2 (by rw [hΦ]; rfl)
    | @givenSupplied Φ' l' fb' D' m' rv rr o' hb hD' hm' hr hs =>
      have hDe : D' = D := by
        rw [hdef, hD] at hD'
        exact (Option.some.inj hD').symm
      rw [hDe, hmem] at hm'
      cases hm'
      rw [hmT] at hs
      exact I.readsSupTyped c A Mi Φ l T _ rs o hl.setup hl.sound hi hs
        ⟨D, m, by rw [hdef]; exact hD, hmem, hmT, by rw [hmexpr]; trivial⟩ hr
    | @givenFallback Φ' l' e' o' hb hr hh =>
      obtain ⟨pa, hpa⟩ : ∃ pa, a.parts = [pa] := by
        match hpl : a.parts, hlenfb with
        | [pa], _ => exact ⟨pa, rfl⟩
      exact hl.sound ⟨Φ, e'⟩ o hh d ⟨d, []⟩ pa T hl.frame
        (Occ.fallback hocc (by simp [hpa])) (hf e' rfl)

end Lemma.Ir
