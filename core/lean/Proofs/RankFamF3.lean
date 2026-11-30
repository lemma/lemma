module
public import Proofs.RankFamF2

/-! The places swept in a memo of framed and ranked places are framed and ranked (`CORE.md` 6.2). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The values inside the swept places are ranked: their thunks are below the place that holds them,
and their instances are good, in some set of good frames. -/
theorem sweptValue_rk {c : Ctx} {A : Annotations} {M : Memo} (hM : MemoR c A M) {v : Value}
    (h : SweptValue c M v) :
    ∃ (S : Frame → Prop) (κ : Place), (∀ Ψ, S Ψ → FrameClosed c A S Ψ) ∧ ValRk c A S κ v :=
  SweptValue.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun v _ => ∃ (S : Frame → Prop) (κ : Place),
      (∀ Ψ, S Ψ → FrameClosed c A S Ψ) ∧ ValRk c A S κ v)
    (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun {π v} _ hv _ => by
      obtain ⟨S, hcl, hV⟩ := (hM π _ hv).2.2 v rfl
      exact ⟨S, π, hcl, hV⟩)
    (fun {ts t v} _ ht hr ih => by
      obtain ⟨S, κ, hcl, hV⟩ := ih
      cases hV with
      | list hts =>
        have := hts t ht
        rw [hr] at this
        cases this with
        | ready hv => exact ⟨S, κ, hcl, hv⟩)
    (fun {rows j ks} _ hr ih => by
      obtain ⟨S, κ, hcl, hV⟩ := ih
      cases hV with
      | keyed h1 h2 h3 => exact ⟨S, κ, hcl, ValRk.inst (h1 _ hr) (h2 _ hr)⟩)
    h

/-- The instance of a value that is swept is well typed. -/
theorem sweptInst_typed {c : Ctx} {A : Annotations} {L : Limits} {M : Memo} (hS : Setup c A L)
    (hM : MemoR c A M) {j : Instance} (h : SweptValue c M (.inst j)) : InstTy c.prog A j := by
  obtain ⟨Φ, T, n, hV⟩ := sweptValue_typed infra hS (OkO.sound fun π o ho => (hM π o ho).2.1) h
  cases hV with
  | scalar h' => exact absurd h' (by simp [Value.OfElem])
  | inst hi _ => exact hi
  | row hi _ _ => exact hi

/-- The places swept in a memo of framed and ranked places with ranked outcomes are framed and
ranked. -/
theorem sweptRank : SweptRank := by
  intro c A L M hS hM π hsw
  have hsnd : SoundIn c A M := OkO.sound fun π o ho => (hM π o ho).2.1
  have hF : FramedG c A π := FramedG.of_typed (swept_framed infra hS hsnd hsw)
  cases hsw with
  | root hr => exact rootsRank c A L π hS hr
  | list hπ hv ht he =>
    obtain ⟨S, hcl, hV⟩ := (hM _ _ hv).2.2 (.list _) rfl
    cases hV with
    | list hts =>
      have := hts _ ht
      rw [he] at this
      cases this with
      | pending hp _ => exact ⟨hF, hp.1, hp.2.1, S, hp.2.2, hcl⟩
  | inst hπ hv hj hD hm =>
    rename_i v j D m
    subst hj
    have hi : InstTy c.prog A j := sweptInst_typed hS hM hv
    obtain ⟨S, κ, hcl, hV⟩ := sweptValue_rk hM hv
    obtain ⟨hs, hreq⟩ : S j.sizeFrame ∧ InstReq c j := by
      cases hV with
      | inst h hr => exact ⟨h, hr⟩
    obtain ⟨ht1, ht2⟩ := memberPlace_tied hi hD hm
    exact ⟨hF, ht1, ht2, frameRk_of_sizeFrame hcl hs _⟩

end Lemma.Ir
