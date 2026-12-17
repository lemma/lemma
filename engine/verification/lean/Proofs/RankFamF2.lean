module
public import Proofs.StructuralSetup
public import Proofs.RankFamF1

/-! The places of the root instance are framed and ranked (`Ranked`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The site of the empty path is the root. -/
theorem Site.root_eq {P : Program} {ev : Evidence} {k : Key} {d : Nat} (h : Site P ev k d)
    (hk : k = []) : d = P.root := by
  cases h with
  | root => rfl
  | app _ _ => simp at hk
  | row _ _ _ _ _ _ => simp at hk

/-- The root instance is as a request makes it. -/
theorem root_instReq {c : Ctx} {A : Annotations} (hS : StructuralSetup c A) :
    InstReq c c.rootInstance := by
  refine ⟨fun q l₀ k h => ?_, fun l' hk => ?_⟩
  · simp [Ctx.rootInstance, Instance.path] at h
  · refine ⟨by simp [Instance.argument, Ctx.rootInstance, Instance.arguments], ?_⟩
    intro D m hD hm
    have hpath : c.rootInstance.path = [] := rfl
    rw [hpath] at hk
    obtain ⟨p, l, d, D0, m0, hkey, hsite, hD0, hm0, hg, -⟩ := hS.intake.legal _ hk
    have hp : p = [] ∧ l = l' := by
      have hlen := congrArg List.length hkey
      simp only [List.nil_append, List.length_append, List.length_singleton] at hlen
      have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
      subst hp
      simpa using hkey.symm
    obtain ⟨rfl, rfl⟩ := hp
    have hd : d = c.prog.root := (((Ctx.sitesRight c) _ _).mp hsite).root_eq rfl
    subst hd
    have hDD : D0 = D := by
      have := hD0.symm.trans hD
      exact Option.some.inj this
    subst hDD
    have hmm : m0 = m := by
      have := hm0.symm.trans hm
      exact Option.some.inj this
    subst hmm
    have hmem : m0 ∈ D0.members := List.mem_of_find?_eq_some hm0
    have hlab : m0.label = l := by simpa using List.find?_some hm0
    obtain ⟨l2, fb, hexp⟩ : ∃ l2 fb, m0.expr = .given l2 fb := by
      revert hg
      cases hx : m0.expr <;> simp [Expr.IsGiven]
    have hok := ((hS.typed.2.2 c.prog.root D0 hD).2.1 m0 hmem)
    have hl2 : l2 = m0.label := hok.2.2.2.2.2.1 l2 fb hexp
    exact ⟨fb, by rw [hexp, hl2, hlab]⟩

/-- The places of the root instance are framed and ranked. -/
theorem StructuralSetup.root_rank {c : Ctx} {A : Annotations} (hS : StructuralSetup c A)
    {π : Place} (hπ : c.RootPlace π) : FramedR c A π := by
  obtain ⟨D, m, hD, hm, rfl⟩ := hπ
  have hi : InstTyFor .structural c.prog A c.rootInstance := InstTy.mk (by simp) (by simp)
  have hD' : c.prog.definitions[c.rootInstance.definition]? = some D := hD
  obtain ⟨ht1, ht2⟩ := memberPlace_tied hi hD' hm
  have hF : FramedGFor .structural c A ⟨c.rootInstance.frame m.label, m.expr⟩ :=
    FramedG.of_typed (framed_root (infraFor .structural) hS.typed ⟨D, m, hD, hm, rfl⟩)
  refine ⟨hF, ht1, ht2, ?_⟩
  have hcl : ∀ Ψ, (fun Ψ : Frame => Ψ = c.rootInstance.sizeFrame) Ψ → FrameClosed c A
      (fun Ψ : Frame => Ψ = c.rootInstance.sizeFrame) Ψ := by
    intro Ψ hΨ
    subst hΨ
    refine ⟨?_, ?_, ?_, ?_, root_instReq hS, hi, ?_, ?_⟩
    · intro k e' Φ' hk
      simp [Instance.sizeFrame, Frame.binders, Frame.bound] at hk
    · intro l e' Φ' hl
      simp [Instance.sizeFrame, Frame.instance, Ctx.rootInstance, Instance.argument,
        Instance.arguments] at hl
    · intro k v hk
      simp [Instance.sizeFrame, Frame.binders, Frame.bound] at hk
    · intro l fb v hl
      simp [Instance.sizeFrame, Frame.instance, Ctx.rootInstance, Instance.argument,
        Instance.arguments] at hl
    · intro d hd
      exact (((Ctx.sitesRight c) _ _).mp hd).root_eq rfl
    · intro x d Γ ns ops a hd hocc
      obtain ⟨hΓ, hns⟩ := OccR.of_noBinders hocc rfl
      subst hΓ hns
      subst hd
      exact ((infraFor .structural).frameOfInstance c.prog A _ hi).2
  exact frameRk_of_sizeFrame hcl rfl _

theorem rootsRank : RootsRank :=
  fun _ _ _ _ hS hr => hS.structural.root_rank hr

end Lemma.Ir
