module
public import Proofs.Query.RustMustGet

/-! Part C10b of goal 5, run 1: **the Lean facts of the run of `must`** that the machine uses. A
place asked for in the run (`AskedM`) and the canonical place that `canonicalize` ends at (`Done`)
have the same set of `must` (`mustSet_canon`), the same rank `μ`, and both are good
(`mustM_done`); a place that the rules of the canonical place of a place on the stack need is asked
for (`mustM_need`). -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.QueryWorld Lemma.Ir.Demand Lemma.Ir.QueryDepthW
  Lemma.Ir.QueryDepthW.Rank

variable {c : Lemma.Ir.Ctx} {A : Annotations} {L : Limits} {es : List Lemma.Ir.Entry}
  {e : Lemma.Ir.Entry}

/-- **A place asked for in the run of `must` and its canonical place** have the same set and rank,
and are good. -/
theorem mustM_done (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {T : List Key} (hR : MRun c A L e T) {π π' : Place}
    (hA : AskedM (c.accepting A L) T e.place π) (hd : Done (c.accepting A L) T π π') :
    mustSet (c.accepting A L) A π = mustSet (c.accepting A L) A π' ∧
      GoodP (c.accepting A L) A π' ∧ μ (c.accepting A L) A π' = μ (c.accepting A L) A π ∧
      GoodP (c.accepting A L) A π := by
  have E := env_accepting hS
  obtain ⟨hGM, hch, -⟩ := run_must hS hT he hR
  obtain ⟨hg, hF⟩ := (asked_must hS hT he).1 T hGM π hA
  have hc := done_canon E hGM hch hF hd
  have hp := canon_props E hch hc
  exact ⟨mustSet_canon hS hch hc hg, hp.1.mpr hg, hp.2.1, hg⟩

/-- **What the rules of the canonical place of a place on the stack need is asked for.** -/
theorem mustM_need {T : List Key} {ρ c' σ : Place}
    (h : AskedMust (c.accepting A L) T e.place ρ) (hd : Done (c.accepting A L) T ρ c')
    (hn : MustNeeds (c.accepting A L) c' σ) : AskedM (c.accepting A L) T e.place σ :=
  ⟨σ, .need h hd hn, .entry⟩

/-- A place on the stack is asked for. -/
theorem mustM_stack {T : List Key} {ρ : Place} (h : AskedMust (c.accepting A L) T e.place ρ) :
    AskedM (c.accepting A L) T e.place ρ :=
  ⟨ρ, h, .entry⟩

end Lemma.Link.QueryMust
