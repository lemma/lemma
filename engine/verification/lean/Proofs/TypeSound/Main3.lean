module
public import Proofs.TypeSound.Main2

/-! Type soundness, the global part, third half: every place of an answer is in a well-typed
frame (theorem 1). -/

@[expose] public section

namespace Lemma.Ir

variable {mode : LengthMode}

open Classical

/-- A size in a table of a definition: the table and the row. -/
theorem Definition.size_spec {D : Definition} {m u : Nat} {e : Expr} (h : D.size m u = some e) :
    ∃ (t : Table) (r : UnitRow), t ∈ D.tables ∧ r ∈ t.rows ∧ t.measure = m ∧ r.name = u ∧
      r.size = e := by
  unfold Definition.size at h
  obtain ⟨t, ht, hs⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, hre⟩ := Option.map_eq_some_iff.mp hs
  exact ⟨t, r, List.mem_of_find?_eq_some ht, List.mem_of_find?_eq_some hr,
    by simpa using List.find?_some ht, by simpa using List.find?_some hr, hre⟩

/-- The expression of the size of a unit, in the size frame of a well-typed instance, is framed. -/
theorem sizeRow_framed (I : InfraFor mode) {c : Ctx} {A : Annotations} {L : Limits} (hS : mode.check c A L)
    {j : Instance} (hj : InstTyFor mode c.prog A j) {D : Definition} {m u : Nat} {e : Expr}
    (hD : c.prog.definitions[j.definition]? = some D) (he : D.size m u = some e) :
    FramedFor mode c A ⟨j.sizeFrame, e⟩ := by
  obtain ⟨t, r, ht, hr, -, -, rfl⟩ := Definition.size_spec he
  have hocc : Occ c.prog A j.definition ⟨j.definition, []⟩ [] r.size
      (A.size j.definition t.measure r.name) := Occ.size hD ht hr
  exact ⟨_, _, _, _, (I.frameOfInstance c.prog A j hj).2, hocc, _,
    (((LengthMode.structure_of_check hS).typed.2.2 _ D hD).2.2 t ht r hr).1⟩

/-- The places that the rule of a framed entry reads are framed. -/
theorem framed_reads (I : InfraFor mode) (F : FamiliesFor mode) (R : FramedFamiliesFor mode) {c : Ctx} {A : Annotations}
    {L : Limits} (hS : mode.check c A L) {es : List Entry} (hA : IsAnswer c es) {i : Nat} {e : Entry}
    (he : es[i]? = some e) (hfr : FramedGFor mode c A e.place) : ∀ r ∈ e.reads, FramedGFor mode c A r := by
  have hstep := hA.2 i e he
  rcases hfr with ⟨d, Γ, a, ns, hF, hocc, T, ht⟩ | ⟨m, u, j, hp, hj⟩
  · have hl : LocalHypFor mode c A L (Memo.ofEntries (es.take i)) e.place.frame Γ ns :=
      ⟨hS, hF, soundIn_take I F hS hA i, lit_take hA i⟩
    intro r hr
    rcases hp : e.place with ⟨Φ, ex⟩
    rw [hp] at hstep hl hocc ht
    exact stepFramed R hl hocc ht hstep r hr
  · obtain ⟨hj, -⟩ := hj
    intro r hr
    rw [hp] at hstep
    generalize e.reads = rs at hstep hr
    generalize e.outcome = o at hstep
    cases hstep with
    | sizeOf hΦ hD he h ho =>
      simp only [List.mem_singleton] at hr
      subst hr
      exact Or.inl (sizeRow_framed I hS hj hD he)

/-- The root places are framed. -/
theorem framed_root (I : InfraFor mode) {c : Ctx} {A : Annotations} (hS : WellTyped c.prog A)
    {π : Place} (h : c.RootPlace π) : FramedFor mode c A π := by
  obtain ⟨D, m, hD, hm, rfl⟩ := h
  have hi : InstTyFor mode c.prog A c.rootInstance :=
    InstTy.mk (by simp) (by simp)
  refine ⟨c.prog.root, ⟨c.prog.root, []⟩, A.member c.prog.root m.label, [],
    (I.frameOfInstance c.prog A _ hi).1 m.label, Occ.member hD hm, m.ty, ?_⟩
  exact ((hS.2.2 c.prog.root D hD).2.1 m hm).2.2.2.1

end Lemma.Ir
