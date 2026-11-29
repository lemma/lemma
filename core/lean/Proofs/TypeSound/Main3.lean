module
public import Proofs.TypeSound.Main2

/-! Type soundness, the global part, third half: every place of an answer is in a well-typed
frame (`CORE.md` 12, theorem 1). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- A place is a place of the program in a frame well typed for a scope in which its expression is
typed. -/
def Framed (c : Ctx) (A : Annotations) (π : Place) : Prop :=
  ∃ (d : Nat) (Γ : Scope) (a : Ann) (ns : List Nat),
    FrameTy c.prog A π.frame Γ ns ∧ Occ c.prog A d Γ ns π.expr a ∧ ∃ T, Typed c.prog Γ π.expr T

/-- The places that the rule of a framed entry reads are framed. -/
theorem framed_reads (I : Infra) (F : Families) (R : FramedFamilies) {c : Ctx} {A : Annotations}
    {L : Limits} (hS : Setup c A L) {es : List Entry} (hA : IsAnswer c es) {i : Nat} {e : Entry}
    (he : es[i]? = some e) (hfr : Framed c A e.place) : ∀ r ∈ e.reads, Framed c A r := by
  obtain ⟨d, Γ, a, ns, hF, hocc, T, ht⟩ := hfr
  have hstep := hA.2 i e he
  have hl : LocalHyp c A L (Memo.ofEntries (es.take i)) e.place.frame Γ ns :=
    ⟨hS, hF, soundIn_take I F hS hA i, lit_take hA i⟩
  intro r hr
  rcases hp : e.place with ⟨Φ, ex⟩
  rw [hp] at hstep hl hocc ht
  exact stepFramed R hl hocc ht hstep r hr

/-- The root places are framed. -/
theorem framed_root (I : Infra) {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    {π : Place} (h : c.RootPlace π) : Framed c A π := by
  obtain ⟨D, m, hD, hm, rfl⟩ := h
  have hi : InstTy c.prog A c.rootInstance :=
    InstTy.mk (by simp) (by simp)
  refine ⟨c.prog.root, ⟨c.prog.root, []⟩, A.member c.prog.root m.label, [],
    (I.frameOfInstance c.prog A _ hi).1 m.label, Occ.member hD hm, m.ty, ?_⟩
  exact ((hS.planned.haccepted.htyped.2.2 c.prog.root D hD).2.1 m hm).2.2.2.1

end Lemma.Ir
