module
public import Proofs.TypeSound.Infra

/-! Local soundness of `given` (`CORE.md` 7.8, 7.13). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace FGiven

theorem valTy_anyLength {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {T : Ty}
    {m n : Nat} (h : ValTy P A Φ v T m) (hq : ¬ T.IsSeq) : ValTy P A Φ v T n := by
  cases h with
  | scalar ho => exact ValTy.scalar ho
  | list _ _ => exact absurd trivial hq
  | keyed _ _ _ _ _ _ => exact absurd trivial hq
  | keyedList _ _ _ => exact absurd trivial hq
  | inst hi hs => exact ValTy.inst hi hs
  | row hi hd hr => exact ValTy.row hi hd hr

/-- The length of an outcome may be changed to one that is larger when the type is a sequence, and
to any when it is not. -/
theorem outcomeTy_length (I : Infra) {P : Program} {A : Annotations} {Φ : Frame} {T : Ty}
    {n n' : Nat} {o : Outcome} (h : OutcomeTy P A Φ T n o) (hl : T.IsSeq → n ≤ n') :
    OutcomeTy P A Φ T n' o := by
  cases o with
  | val v =>
    by_cases hq : T.IsSeq
    · exact I.valTyMono.1 P A Φ v T n n' h (hl hq)
    · exact valTy_anyLength h hq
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

theorem outcomeTy_frame (I : Infra) {P : Program} {A : Annotations} {Φ Φ' : Frame} {T : Ty}
    {n : Nat} {o : Outcome} (h : OutcomeTy P A Φ T n o) (hi : Φ.instance = Φ'.instance) :
    OutcomeTy P A Φ' T n o := by
  cases o with
  | val v => exact I.valTyFrame.1 P A Φ Φ' v T n (Or.inl hi) h
  | violation S hS => trivial

end FGiven

theorem soundFam_given (I : Infra) : SoundFam Fam.given := by
  intro c A L Mi Φ Γ ns d e a T rs o hF hl hocc hP hstep
  obtain ⟨l, fb, rfl⟩ : ∃ l fb, e = .given l fb := by
    cases e <;> first | exact ⟨_, _, rfl⟩ | exact hF.elim
  obtain ⟨hΓ, hns, ha, D, m, hD, hm, hmexpr, hml⟩ := I.occGivenRoot c A L d Γ ns l fb a hl.setup hocc
  subst hΓ hns
  have hnd := (hl.setup.planned.haccepted.htyped.2.2 d D hD).1.1
  have hmem : D.member l = some m := FGiven.member_eq hnd hm hml
  cases hP with
  | given hT hf =>
    have hmT : m.ty = T := by
      simp only [Program.memberTy, hD] at hT
      obtain ⟨a', ha', hty⟩ := by simpa using hT
      rw [hmem] at ha'
      cases ha'
      exact hty
    obtain ⟨F, bb, hLong⟩ := I.occLong c A L d ⟨d, []⟩ [] (.given l fb) a hl.setup hocc
    have hself : Expr.LongSelf c.prog A L.rows d [] a (.given l fb) := by
      cases hLong with
      | node hlen hloc h => exact hloc.2
    have hself' := hself T (by simp [Program.memberTy, hD, hmem, hmT])
    have hlenfb : fb.toList.length = a.parts.length := by
      cases hLong with
      | node hlen hloc h => simpa [Expr.parts] using hlen.symm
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
        (fun hseq hsup => (hself' hseq).2 hsup)
    | @givenFallback Φ' l' e' o' hb hr hh =>
      obtain ⟨pa, hpa⟩ : ∃ pa, a.parts = [pa] := by
        match hpl : a.parts, hlenfb with
        | [pa], _ => exact ⟨pa, rfl⟩
      have hout := hl.sound ⟨Φ, e'⟩ o hh d ⟨d, []⟩ pa [] T hl.frame
        (Occ.fallback hocc (by simp [hpa])) (hf e' rfl)
      exact FGiven.outcomeTy_length I hout fun hseq => by
        have := (hself' hseq).1 (e', pa) (by simp [hpa])
        exact this

end Lemma.Ir
