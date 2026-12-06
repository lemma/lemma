module
public import Specification.Ir.Hnf
public import Proofs.EvidenceOfPlan

/-! The definitions that are the site of some key (`Hnf.SiteDef`) are those that the root reaches
along the site edges (`Hnf.SiteEdge`): an application of a definition, to the definition it
applies, and a member that is a `given` list of rows, to the definition of its rows. This is what
`site_edges` and `site_definitions` of the Rust compute (`graph.rs`). -/

@[expose] public section

namespace Lemma.Ir.Hnf

/-- A site of `d` has a site of `f` one part below it (two for a row). -/
def SiteEdge (P : Program) (A : Annotations) (d f : Nat) : Prop :=
  (∃ n l args, (Evidence.ofPlan P A).application d n = some (l, .apply f n args)) ∨
    ∃ D l m, P.definitions[d]? = some D ∧ D.member l = some m ∧ m.expr.IsGiven ∧
      (m.ty = .list (.inst {f}) ∨ m.ty = .list (.row f))

/-- The site definitions are the definitions that the root reaches along the site edges. -/
theorem siteDef_iff_reach (P : Program) (A : Annotations) (dd : Nat) :
    SiteDef P A dd ↔ Relation.ReflTransGen (SiteEdge P A) P.root dd := by
  have hsr := Evidence.ofPlan_sitesRight P A
  constructor
  · rintro ⟨p, hp⟩
    have hs : Site P (Evidence.ofPlan P A) p dd := (hsr p dd).mp hp
    clear hp
    induction hs with
    | root => exact .refl
    | @app p d n f args _ ha ih =>
      obtain ⟨l, hl⟩ := ha
      exact .tail ih (Or.inl ⟨n, l, args, hl⟩)
    | @row p d l f j D m _ hD hm hg ht _ ih =>
      exact .tail ih (Or.inr ⟨D, l, m, hD, hm, hg, ht⟩)
  · intro h
    suffices hs : ∃ p, Site P (Evidence.ofPlan P A) p dd by
      obtain ⟨p, hp⟩ := hs
      exact ⟨p, (hsr p dd).mpr hp⟩
    induction h with
    | refl => exact ⟨[], .root⟩
    | tail _ he ih =>
      obtain ⟨p, hp⟩ := ih
      rcases he with ⟨n, l, args, hl⟩ | ⟨D, l, m, hD, hm, hg, ht⟩
      · exact ⟨_, .app hp ⟨l, hl⟩⟩
      · exact ⟨_, .row (j := 1) hp hD hm hg ht (Nat.le_refl 1)⟩

end Lemma.Ir.Hnf
