module
public import Proofs.Query.RustWorldElemProv

/-! **The eight theorems of RustWorldEnsure8 without the premise
`ElemProv`**, discharged by part EV (`elemProv_query`, `elemProv_must`, RustWorldElemProv.lean).
Downstream uses these. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

variable {A : Annotations} {c : Lemma.Ir.Ctx} {es : List Lemma.Ir.Entry}
  {e : Lemma.Ir.Entry}

/-- **The steps of `advance` in the run of `query`** (`askSteps_query` without `ElemProv`). -/
theorem askSteps_query' (hS : Setup c A) (hT : TotalLaw c es)
    (he : e ∈ es) :
    AskSteps (c.widening A) A (QRun c A e) (QAsk c A e) :=
  askSteps_query hS hT he (elemProv_query hS hT he)

/-- **The places asked for in the run of `query` are as `ensure_spec` needs them.** -/
theorem askOk_query' (hS : Setup c A) (hT : TotalLaw c es)
    (he : e ∈ es) :
    AskOk (c.widening A) A true (QRun c A e) (QAsk c A e) (QD hS hT he) :=
  askOk_query hS hT he (elemProv_query hS hT he)

/-- **The steps of `advance` in the run of `must`.** -/
theorem askSteps_must' (hS : Setup c A) (hT : TotalLaw c es)
    (he : e ∈ es) :
    AskSteps (c.accepting A) A (MRun c A e) (MAsk c A e) :=
  askSteps_must hS hT he (elemProv_must hS hT he)

/-- **The places asked for in the run of `must` are as `ensure_spec` needs them.** -/
theorem askOk_must' (hS : Setup c A) (hT : TotalLaw c es)
    (he : e ∈ es) :
    AskOk (c.accepting A) A false (MRun c A e) (MAsk c A e) (MD hS hT he) :=
  askOk_must hS hT he (elemProv_must hS hT he)

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {gc : Nat → Nat}
  {gcs : Nat → Nat → Nat}

/-- **`World::ensure` finishes a place that the run of `query` asks for**, when `compute` is
right. -/
theorem ensure_asked_spec' (hS : Setup c A) (hT : TotalLaw c es)
    (he : e ∈ es) (hn : WfExprs nodes) (hgc : Monotone gc)
    {π : Place}
    (hC : ComputeSpec nodes ctx (c.widening A) A true gc (QRun c A e)
      (CompP (c.widening A) A (QAsk c A e) π))
    (hc : WCtx nodes ctx (c.widening A))
    (hsite : SiteSpec nodes ctx (c.widening A)) :
    EnsureAt nodes ctx (c.widening A) A true gc (QRun c A e) (QAsk c A e) (QD hS hT he) π :=
  ensure_asked_spec hS hT he hn hgc hC hc hsite (elemProv_query hS hT he)

/-- **`World::ensure` finishes a place that the run of `must` asks for**, when `compute` is
right. -/
theorem ensure_askedM_spec' (hS : Setup c A) (hT : TotalLaw c es)
    (he : e ∈ es) (hn : WfExprs nodes) (hgc : Monotone gc)
    {π : Place}
    (hC : ComputeSpec nodes ctx (c.accepting A) A false gc (MRun c A e)
      (CompP (c.accepting A) A (MAsk c A e) π))
    (hc : WCtx nodes ctx (c.accepting A))
    (hsite : SiteSpec nodes ctx (c.accepting A)) :
    EnsureAt nodes ctx (c.accepting A) A false gc (MRun c A e) (MAsk c A e) (MD hS hT he) π :=
  ensure_askedM_spec hS hT he hn hgc hC hc hsite (elemProv_must hS hT he)

/-- **`World::ensure` finishes a place that the run of `query` asks for, from the step of
`compute`**, with the bound of the rank of the place. -/
theorem ensure_asked_step' (hS : Setup c A) (hT : TotalLaw c es)
    (he : e ∈ es) (hn : WfExprs nodes) (hmono : ∀ n, Monotone (gcs n))
    (hlev : ∀ m n, m ≤ n → ∀ x, gcs m x ≤ gcs n x)
    (hc : WCtx nodes ctx (c.widening A))
    (hsite : SiteSpec nodes ctx (c.widening A))
    (hstep : ComputeStep nodes ctx (c.widening A) A true (QRun c A e) (QAsk c A e)
      (QD hS hT he) gcs) (π : Place) :
    EnsureAt nodes ctx (c.widening A) A true (gcs (rk (c.widening A) A (QD hS hT he) π))
      (QRun c A e) (QAsk c A e) (QD hS hT he) π :=
  ensure_asked_step hS hT he hn hmono hlev hc hsite hstep (elemProv_query hS hT he) π

/-- **`World::ensure` finishes a place that the run of `must` asks for, from the step of
`compute`**, with the bound of the rank of the place. -/
theorem ensure_askedM_step' (hS : Setup c A) (hT : TotalLaw c es)
    (he : e ∈ es) (hn : WfExprs nodes) (hmono : ∀ n, Monotone (gcs n))
    (hlev : ∀ m n, m ≤ n → ∀ x, gcs m x ≤ gcs n x)
    (hc : WCtx nodes ctx (c.accepting A))
    (hsite : SiteSpec nodes ctx (c.accepting A))
    (hstep : ComputeStep nodes ctx (c.accepting A) A false (MRun c A e) (MAsk c A e)
      (MD hS hT he) gcs) (π : Place) :
    EnsureAt nodes ctx (c.accepting A) A false (gcs (rk (c.accepting A) A (MD hS hT he) π))
      (MRun c A e) (MAsk c A e) (MD hS hT he) π :=
  ensure_askedM_step hS hT he hn hmono hlev hc hsite hstep (elemProv_must hS hT he) π

end Lemma.Link.QueryWorld
