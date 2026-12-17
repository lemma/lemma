module
public import Proofs.OccurrenceShape
public import Proofs.TypeSound.P_Forces
public import Proofs.TypeSound.Infra

/-! Local soundness of `given`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

variable {mode : LengthMode}

namespace FGiven

/-- The length of an outcome may be changed to one that is larger when the type is a sequence, and
to any when it is not. -/
theorem outcomeTy_length (I : InfraFor mode) {P : Program} {A : Annotations} {Φ : Frame} {T : Ty}
    {n n' : Nat} {o : Outcome} (h : OutcomeTyFor mode P A Φ T n o) (hl : T.IsSeq → mode.fits n n') :
    OutcomeTyFor mode P A Φ T n' o := by
  cases o with
  | val v =>
    by_cases hq : T.IsSeq
    · exact I.valTyMono.1 P A Φ v T n n' h (hl hq)
    · exact h.anyLength hq
  | violation S hS => trivial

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

theorem outcomeTy_frame (I : InfraFor mode) {P : Program} {A : Annotations} {Φ Φ' : Frame} {T : Ty}
    {n : Nat} {o : Outcome} (h : OutcomeTyFor mode P A Φ T n o) (hi : Φ.instance = Φ'.instance) :
    OutcomeTyFor mode P A Φ' T n o := by
  cases o with
  | val v => exact I.valTyFrame.1 P A Φ Φ' v T n (Or.inl hi) h
  | violation S hS => trivial

end FGiven

theorem soundFam_given (I : InfraFor mode) : SoundFamFor mode Fam.given := by
  intro c A L Mi Φ Γ ns d e a T rs o hF hl hocc hP hstep
  obtain ⟨l, fb, rfl⟩ : ∃ l fb, e = .given l fb := by
    cases e <;> first | exact ⟨_, _, rfl⟩ | exact hF.elim
  have setup := LengthMode.structure_of_check hl.setup
  obtain ⟨hΓ, hns, ha, D, m, hD, hm, hmexpr, hml⟩ := setup.typed.given_root hocc
  subst hΓ hns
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
    have hself (bounded : Setup c A L) : Expr.LongSelf c.prog A L.rows d [] a (.given l fb) :=
      I.self_bound bounded hocc
    obtain ⟨hw, hi, hdef, hlen0, hn0, hb0⟩ := hl.frame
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
        rw [hxl, ← ha, hmT] at hth
        have hf2 := I.forcesTyped c A Mi _ _ T _ rs o hl.sound hf' hth
        exact FGiven.outcomeTy_frame I hf2 (by rw [hΦ]; rfl)
    | @givenSupplied Φ' l' fb' D' m' rv rr o' hb hD' hm' hr hs =>
      have hDe : D' = D := by
        rw [hdef, hD] at hD'
        exact (Option.some.inj hD').symm
      rw [hDe, hmem] at hm'
      cases hm'
      rw [hmT] at hs
      exact I.readsSupTyped c A L Mi Φ l T _ rs o a.length hl.setup hl.sound hs
        ⟨D, m, by rw [hdef]; exact hD, hmem, hmT, by rw [hmexpr]; trivial⟩ hr
        (fun hseq hsup => LengthMode.of_bound hl.setup fun bounded =>
          (hself bounded T (by simp [Program.memberTy, hD, hmem, hmT]) hseq).2 hsup)
    | @givenFallback Φ' l' e' o' hb hr hh =>
      obtain ⟨pa, hpa⟩ : ∃ pa, a.parts = [pa] := by
        match hpl : a.parts, hlenfb with
        | [pa], _ => exact ⟨pa, rfl⟩
      have hout := hl.sound ⟨Φ, e'⟩ o hh d ⟨d, []⟩ pa [] T hl.frame
        (Occ.fallback hocc (by simp [hpa])) (hf e' rfl)
      exact FGiven.outcomeTy_length I hout fun hseq => by
        apply LengthMode.of_bound hl.setup
        intro bounded
        exact (hself bounded T (by simp [Program.memberTy, hD, hmem, hmT]) hseq).1
          (e', pa) (by simp [hpa])

end Lemma.Ir
