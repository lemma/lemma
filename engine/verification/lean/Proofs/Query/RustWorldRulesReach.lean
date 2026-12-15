module
public import Proofs.Query.RustWorldEnsure8
public import Proofs.QueryOutcomeReach

/-! Part C9b of goal 5, run 7: **the place that `compute` runs is reached and good** (coordinator
decision 3, items (ii) and (iii)).

`compute` runs at a place `π` that is the canonical place (`Done`) of a place asked for (`Ask`)
under a table of the run (`G`). `World::astep` hands `π` to `abstract_step`, whose premise
(`AbstractStepSpec`) asks `OutcomeReach.Reached w A π`, and its loop ends because `π` demands
finitely many places (`demands_finite`, from `GoodP w A π`).

- `reached_qAsk`, `reached_mAsk`: for the runs of `query` (`QAsk`, the widening world) and `must`
  (`MAsk`, the accepting world), from OE's `reaching_demCanon` and `reaching_mustDem` with the
  canonical place (`run_query`, `run_must`).
- `good_qAsk`, `good_mAsk`: the same place is good (`same_canon`), so it demands finitely many
  places (`demands_finite`).
- `ReachGood`: both, for every place `compute` may run under the tables of `G`; proven for both
  runs (`reachGood_query`, `reachGood_must`). -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.OutcomeReach

variable {c : Lemma.Ir.Ctx} {A : Annotations} {L : Limits} {es : List Lemma.Ir.Entry}
  {e : Lemma.Ir.Entry}

/-- **The places `compute` may run are reached and good**: the canonical place of a place asked for
under a table of `G`. -/
def ReachGood (w : World) (A : Annotations) (G : List Key → Prop)
    (Ask : List Key → Place → Prop) : Prop :=
  ∀ T ρ π, G T → Ask T ρ → Done w T ρ π → OutcomeReach.Reached w A π ∧ GoodP w A π

/-- The canonical place of a place that the run of `query` asks for is reached. -/
theorem reached_qAsk (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {T : List Key} (hR : QRun c A L e T) {ρ π : Place}
    (hρ : QAsk c A L e T ρ) (hd : Done (c.widening A L) T ρ π) :
    OutcomeReach.Reached (c.widening A L) A π := by
  obtain ⟨-, hch, -, -, -, hcan, -⟩ := run_query hS hT he hR
  exact ⟨c, L, es, e, hS, Or.inl rfl, hT, he, reaching_demCanon hch (hcan ρ π hρ hd).1⟩

/-- The canonical place of a place that the run of `must` asks for is reached. -/
theorem reached_mAsk (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {T : List Key} (hR : MRun c A L e T) {ρ π : Place}
    (hρ : MAsk c A L e T ρ) (hd : Done (c.accepting A L) T ρ π) :
    OutcomeReach.Reached (c.accepting A L) A π := by
  obtain ⟨-, hch, -, -, -, hcan, -⟩ := run_must hS hT he hR
  obtain ⟨σ, hσ, hc⟩ := (hcan ρ π hρ hd).1
  exact ⟨c, L, es, e, hS, Or.inr rfl, hT, he, .canon hch (reaching_mustDem hch hσ) hc⟩

/-- The canonical place of a place that the run of `query` asks for is good. -/
theorem good_qAsk (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {T : List Key} (hR : QRun c A L e T) {ρ π : Place}
    (hρ : QAsk c A L e T ρ) (hd : Done (c.widening A L) T ρ π) :
    GoodP (c.widening A L) A π := by
  have E := env_widening hS
  have hg : GoodP (c.widening A L) A e.place :=
    Lemma.Ir.QueryDepthW.Rank.answer_good_widening hS _ hT e he
  have hF := entry_region_widening hS hT he
  exact (same_canon E (run_query hS hT he hR).1 hg hF hρ hd).1

/-- The canonical place of a place that the run of `must` asks for is good. -/
theorem good_mAsk (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {T : List Key} (hR : MRun c A L e T) {ρ π : Place}
    (hρ : MAsk c A L e T ρ) (hd : Done (c.accepting A L) T ρ π) :
    GoodP (c.accepting A L) A π := by
  have E := env_accepting hS
  have hg : GoodP (c.accepting A L) A e.place :=
    Lemma.Ir.QueryDepthW.Rank.answer_good_accepting hS _ hT e he
  have hF := entry_region_accepting hS hT he
  have hG := (run_must hS hT he hR).1
  have hch := firstMet_choice E (goodMet_roots hG)
  obtain ⟨ρ0, h1, h2⟩ := hρ
  obtain ⟨hg0, hF0⟩ := mustChain_region E hG hch hg hF (askedMust_chain E hG hg hF h1)
  exact (same_canon E hG hg0 hF0 h2 hd).1

theorem reachGood_query (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : ReachGood (c.widening A L) A (QRun c A L e) (QAsk c A L e) :=
  fun _ _ _ hR hρ hd => ⟨reached_qAsk hS hT he hR hρ hd, good_qAsk hS hT he hR hρ hd⟩

theorem reachGood_must (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : ReachGood (c.accepting A L) A (MRun c A L e) (MAsk c A L e) :=
  fun _ _ _ hR hρ hd => ⟨reached_mAsk hS hT he hR hρ hd, good_mAsk hS hT he hR hρ hd⟩

/-- What a place that `compute` may run demands is finitely many places. -/
theorem demands_finite_of {w : World} {G : List Key → Prop} {Ask : List Key → Place → Prop}
    (E : Demand.Env w A L) (h : ReachGood w A G Ask) {T : List Key} {ρ π : Place} (hG : G T)
    (hρ : Ask T ρ) (hd : Done w T ρ π) : {σ | Demands w π σ}.Finite :=
  demands_finite E (h T ρ π hG hρ hd).2

end Lemma.Link.QueryWorld
