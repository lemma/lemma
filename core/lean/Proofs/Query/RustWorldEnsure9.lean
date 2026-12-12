module
public import Proofs.Query.RustWorldElemProv

/-! Part C9b of goal 5, run 15: **the eight theorems of RustWorldEnsure8 without the premise
`ElemProv`**, discharged by part EV (`elemProv_query`, `elemProv_must`, RustWorldElemProv.lean).
Downstream uses these. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

variable {A : Annotations} {L : Limits} {c : Lemma.Ir.Ctx} {es : List Lemma.Ir.Entry}
  {e : Lemma.Ir.Entry}

/-- **The steps of `advance` in the run of `query`** (`askSteps_query` without `ElemProv`). -/
theorem askSteps_query' (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) :
    AskSteps (c.widening A L) A (QRun c A L e) (QAsk c A L e) :=
  askSteps_query hS hT he (elemProv_query hS hT he)

/-- **The places asked for in the run of `query` are as `ensure_spec` needs them.** -/
theorem askOk_query' (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) :
    AskOk (c.widening A L) A true (QRun c A L e) (QAsk c A L e) (QD hS hT he) :=
  askOk_query hS hT he (elemProv_query hS hT he)

/-- **The steps of `advance` in the run of `must`.** -/
theorem askSteps_must' (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) :
    AskSteps (c.accepting A L) A (MRun c A L e) (MAsk c A L e) :=
  askSteps_must hS hT he (elemProv_must hS hT he)

/-- **The places asked for in the run of `must` are as `ensure_spec` needs them.** -/
theorem askOk_must' (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) :
    AskOk (c.accepting A L) A false (MRun c A L e) (MAsk c A L e) (MD hS hT he) :=
  askOk_must hS hT he (elemProv_must hS hT he)

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {gc : Nat → Nat}
  {gcs : Nat → Nat → Nat}

/-- **`World::ensure` finishes a place that the run of `query` asks for**, when `compute` is
right. -/
theorem ensure_asked_spec' (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hn : WfExprs nodes) (hgc : Monotone gc) (h64 : Usize.max = 2 ^ 64 - 1)
    {π : Place}
    (hC : ComputeSpec nodes ctx (c.widening A L) A true gc (QRun c A L e)
      (CompP (c.widening A L) A (QAsk c A L e) π))
    (hc : WCtx nodes ctx (c.widening A L))
    (hsite : SiteSpec nodes ctx (c.widening A L)) :
    EnsureAt nodes ctx (c.widening A L) A true gc (QRun c A L e) (QAsk c A L e) (QD hS hT he) π :=
  ensure_asked_spec hS hT he hn hgc h64 hC hc hsite (elemProv_query hS hT he)

/-- **`World::ensure` finishes a place that the run of `must` asks for**, when `compute` is
right. -/
theorem ensure_askedM_spec' (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hn : WfExprs nodes) (hgc : Monotone gc) (h64 : Usize.max = 2 ^ 64 - 1)
    {π : Place}
    (hC : ComputeSpec nodes ctx (c.accepting A L) A false gc (MRun c A L e)
      (CompP (c.accepting A L) A (MAsk c A L e) π))
    (hc : WCtx nodes ctx (c.accepting A L))
    (hsite : SiteSpec nodes ctx (c.accepting A L)) :
    EnsureAt nodes ctx (c.accepting A L) A false gc (MRun c A L e) (MAsk c A L e) (MD hS hT he) π :=
  ensure_askedM_spec hS hT he hn hgc h64 hC hc hsite (elemProv_must hS hT he)

/-- **`World::ensure` finishes a place that the run of `query` asks for, from the step of
`compute`**, with the bound of the rank of the place. -/
theorem ensure_asked_step' (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hn : WfExprs nodes) (hmono : ∀ n, Monotone (gcs n))
    (h64 : Usize.max = 2 ^ 64 - 1)
    (hlev : ∀ m n, m ≤ n → ∀ x, gcs m x ≤ gcs n x)
    (hc : WCtx nodes ctx (c.widening A L))
    (hsite : SiteSpec nodes ctx (c.widening A L))
    (hstep : ComputeStep nodes ctx (c.widening A L) A true (QRun c A L e) (QAsk c A L e)
      (QD hS hT he) gcs) (π : Place) :
    EnsureAt nodes ctx (c.widening A L) A true (gcs (rk (c.widening A L) A (QD hS hT he) π))
      (QRun c A L e) (QAsk c A L e) (QD hS hT he) π :=
  ensure_asked_step hS hT he hn hmono h64 hlev hc hsite hstep (elemProv_query hS hT he) π

/-- **`World::ensure` finishes a place that the run of `must` asks for, from the step of
`compute`**, with the bound of the rank of the place. -/
theorem ensure_askedM_step' (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hn : WfExprs nodes) (hmono : ∀ n, Monotone (gcs n))
    (h64 : Usize.max = 2 ^ 64 - 1)
    (hlev : ∀ m n, m ≤ n → ∀ x, gcs m x ≤ gcs n x)
    (hc : WCtx nodes ctx (c.accepting A L))
    (hsite : SiteSpec nodes ctx (c.accepting A L))
    (hstep : ComputeStep nodes ctx (c.accepting A L) A false (MRun c A L e) (MAsk c A L e)
      (MD hS hT he) gcs) (π : Place) :
    EnsureAt nodes ctx (c.accepting A L) A false (gcs (rk (c.accepting A L) A (MD hS hT he) π))
      (MRun c A L e) (MAsk c A L e) (MD hS hT he) π :=
  ensure_askedM_step hS hT he hn hmono h64 hlev hc hsite hstep (elemProv_must hS hT he) π

end Lemma.Link.QueryWorld
