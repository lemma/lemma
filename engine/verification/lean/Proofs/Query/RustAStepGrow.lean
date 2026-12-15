module

public import Proofs.Steps.GrowS1
public import Proofs.Query.RustAStepPlanned
public import Proofs.Query.RustAStepDoneFam
public import Proofs.Query.RustLists2KeyedPost

/-! sl-run-3: **`abstract_step` with its growth** (the additive room, decision A of sl-run-2). The
rule of every place gives `AStepFull` and `AStepGrow` by its own bound; `RulePremG` asks the premise
of the rule (`RulePrem`) and that bound within `D`, and `abstract_step_grow_spec` gives
`AStepFull ∧ AStepGrow heap more D`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.RecordJoin
open Lemma.Link.QuerySearch Lemma.Link.QueryLists
open Classical

/-! ## The error model of every rule (sl-run-9) -/

/-- The error of a fold: an operand it reads in order (`readPrefix`) has no set given. -/
def FoldErr (w : World) (ps : List Place) (R : Place → ARec) (π : Place) : Prop :=
  ∃ πs, foldOperands w.ctx π = some πs ∧ ∃ ρ ∈ readPrefix ps R πs, ρ ∉ ps

/-- **The error model of the rule at `⟨Φ, x⟩`**, a place that is not an element, with the places
`ps` given and the records `R`: the search misses a place (`SearchErr`), a fold reads an operand not
given (`FoldErr`), the scan of `and`/`or` reaches a place not given; at `project`, the body
operators, `first`/`last`, `unique`/`index` and `lookup` the rule is not done (`ProjectDone`,
`BodyDone`, `EndDone`, `KeyedDone`, `LookupDone`). -/
def AErrRule (w : World) (ps : List Place) (R : Place → ARec) (Φ : Ir.Frame) : Expr → Prop
  | .project e lab ds ty => ¬ ProjectDone w ps R Φ e lab ⟨Φ, .project e lab ds ty⟩
  | .prim f es => FoldErr w ps R ⟨Φ, .prim f es⟩
  | .violate a es b => FoldErr w ps R ⟨Φ, .violate a es b⟩
  | .range a b => FoldErr w ps R ⟨Φ, .range a b⟩
  | .member a b => FoldErr w ps R ⟨Φ, .member a b⟩
  | .lower a => FoldErr w ps R ⟨Φ, .lower a⟩
  | .upper a => FoldErr w ps R ⟨Φ, .upper a⟩
  | .sizeOf m u => FoldErr w ps R ⟨Φ, .sizeOf m u⟩
  | .and es => ∃ σ ∈ jScan false R (andOrPlaces Φ es), σ ∉ ps
  | .or es => ∃ σ ∈ jScan true R (andOrPlaces Φ es), σ ∉ ps
  | .map l e => ¬ BodyDone w ps R Φ (.map l e) l e
  | .filter l e => ¬ BodyDone w ps R Φ (.filter l e) l e
  | .sort l e d => ¬ BodyDone w ps R Φ (.sort l e d) l e
  | .find l e => ¬ BodyDone w ps R Φ (.find l e) l e
  | .any l e => ¬ BodyDone w ps R Φ (.any l e) l e
  | .all l e => ¬ BodyDone w ps R Φ (.all l e) l e
  | .sum l e ty => ¬ BodyDone w ps R Φ (.sum l e ty) l e
  | .product l e => ¬ BodyDone w ps R Φ (.product l e) l e
  | .first l => ¬ EndDone w ps R Φ l true
  | .last l => ¬ EndDone w ps R Φ l false
  | .unique l => ¬ KeyedDone w ps R Φ l
  | .index l => ¬ KeyedDone w ps R Φ l
  | .lookup t ks => ¬ LookupDone ps R Φ t ks
  | x => SearchErr w.ctx R ps ⟨Φ, x⟩

/-- **The error model of `abstract_step` at `π`**: none at an element, else `AErrRule`. -/
def AErr (w : World) (ps : List Place) (R : Place → ARec) (π : Place) : Prop :=
  ¬ π.IsElement ∧ AErrRule w ps R π.frame π.expr

theorem astepDet_of_done {D : Prop}
    {r : (core.result.Result eval.query.astep.AResult eval.outcome.Place) × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place}
    (h : (∀ q, r.1 = .Err q → ¬ D) ∧ (∀ res, r.1 = .Ok res → D)) : AStepDet (¬ D) r :=
  ⟨h.1, fun res hr hn => hn (h.2 res hr)⟩

theorem astepDet_rule {w : World} {ps : List Place} {R : Place → ARec} {Φ : Ir.Frame} {x : Expr}
    (hel : ¬ Place.IsElement ⟨Φ, x⟩)
    {r : (core.result.Result eval.query.astep.AResult eval.outcome.Place) × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place}
    (h : AStepDet (AErrRule w ps R Φ x) r) : AStepDet (AErr w ps R ⟨Φ, x⟩) r :=
  ⟨fun q hq => ⟨hel, h.1 q hq⟩, fun res hr he => h.2 res hr he.2⟩

/-- **`abstract_step` at `unique`/`index`, its determinism** from `KeyedDet`. -/
theorem astep_keyed_det {w : World} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} {place : eval.outcome.Place} {Φ : Ir.Frame} {l : Expr}
    {more : alloc.vec.Vec eval.outcome.Place} {n : ir.program.Node} {lI : Usize}
    (hie : eval.query.astep.is_element ctx heap place = ok false)
    (hnode : ctx.program.exprs.nodes.val[place.expr.val]? = some n)
    (hs : keyedNode n = some lI) (hK : KeyedDet ctx heap limit rr place lI w ps R Φ l) :
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepDet (¬ KeyedDone w ps R Φ l) r ⦄ := by
  rw [abstract_step_keyed hie hnode hs]
  refine spec_bind hK ?_
  rintro ⟨a, b⟩ h
  simp only [Std.uncurry_apply_pair]
  rw [spec_ok]
  exact astepDet_of_done h

/-- **`abstract_step` at `lookup`, its determinism** from `LookupDet`. -/
theorem astep_lookup_det {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} {place : eval.outcome.Place} {Φ : Ir.Frame} {t : Expr}
    {ks : List Expr} {more : alloc.vec.Vec eval.outcome.Place} {tI : Usize} {v : alloc.vec.Vec Usize}
    (hie : eval.query.astep.is_element ctx heap place = ok false)
    (hnode : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Lookup tI v))
    (hL : LookupDet ctx heap depths limit rr place more ps R Φ t ks) :
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepDet (¬ LookupDone ps R Φ t ks) r ⦄ := by
  rw [abstract_step_lookup hie hnode]
  exact spec_mono hL fun _ h => astepDet_of_done h

/-- **The premise of the rule of `abstract_step` at `⟨Φ, x⟩` with its growth within `D`**: the
premise of `RulePrem` and the bound of the growth of the rule (`AStepGrow`) at most `D`. At
`unique`/`index` and `lookup` the growth is `KeyedGrow`/`LookupGrow` at `D`. At a searched rule
the loop holds the objects `S` (sl-run-18): its growth is against `S` (`AStepGrowS`). -/
def RulePremG (w : World) (A : Annotations) (LL : Limits) (ctx : eval.context.Ctx)
    (heap : eval.heap.Heap) (depths : eval.query.table.DepthTable) (limit : Usize)
    (rr : eval.query.astep.ReadReps) (ps : List Place) (R : Place → ARec)
    (place : eval.outcome.Place) (Φ : Ir.Frame) (x : Expr)
    (more : alloc.vec.Vec eval.outcome.Place) (D : Nat) (S : List RoomLedger.SObj) : Prop :=
  match x with
  | .project e lab ds ty => ∃ Cr Cost Lim,
    ProjectRest w ctx heap rr ps R Φ e lab ds ty more Cr Cost Lim ∧
      (searchEnv ctx heap w R ps ⟨Φ, .project e lab ds ty⟩ Cr Cost).T * (Cost + 5) +
        opInsts ps R ⟨Φ, e⟩ ≤ D
  | .prim .. | .violate .. | .range .. | .member .. | .lower .. | .upper .. | .sizeOf .. =>
    ∃ πs Cost Lim, FoldRest w ctx heap rr ps R ⟨Φ, x⟩ πs Cost Lim ∧
      foldGrowth R ⟨Φ, x⟩ πs (foldEnv ctx heap w R ps ⟨Φ, x⟩ πs Cost) ≤ D
  | .and es | .or es => JunctionRest heap Φ es ∧ (andOrPlaces Φ es).length + 1 ≤ D
  | .map l e | .filter l e | .sort l e _ | .find l e | .any l e | .all l e | .sum l e _
  | .product l e => ∀ lI : Usize, ExprRep ctx.program.exprs.nodes.val lI.val l →
    ∃ Lm Lim Hb Sz, BodyRest w A LL ctx heap limit rr ps R place lI Φ x l e more Lm Lim Hb Sz ∧
      Hb ≤ D
  | .first l => ∃ L Lim, EndRest w ctx heap limit rr ps R place Φ true l more L Lim ∧
    L.T * (L.Cost + 5) + 2 * opLists ps R ⟨Φ, l⟩ ≤ D
  | .last l => ∃ L Lim, EndRest w ctx heap limit rr ps R place Φ false l more L Lim ∧
    L.T * (L.Cost + 5) + 2 * opLists ps R ⟨Φ, l⟩ ≤ D
  | .unique l | .index l => ∀ lI : Usize, ExprRep ctx.program.exprs.nodes.val lI.val l →
    KeyedPost ctx heap depths limit rr place lI more w ps ⟨Φ, x⟩ ∧
      KeyedErrPost ctx heap limit rr place lI more w ⟨Φ, x⟩ ∧ KeyedGrow ctx heap limit rr place lI D ∧
        KeyedDet ctx heap limit rr place lI w ps R Φ l
  | .lookup t ks => LookupPost ctx heap depths limit rr place more w ps ⟨Φ, x⟩ ∧
    LookupErrPost ctx heap depths limit rr place more w ⟨Φ, x⟩ ∧
      LookupGrow ctx heap depths limit rr place more D ∧
        LookupDet ctx heap depths limit rr place more ps R Φ t ks
  | _ => ∃ Cr Cost Lim, SearchRest w ctx heap rr ps R ⟨Φ, x⟩ more Cr Cost Lim S ∧
    (searchEnv ctx heap w R ps ⟨Φ, x⟩ Cr Cost S).T * (Cost + 5) ≤ D

/-- **`abstract_step` with its growth** at the place `⟨Φ, x⟩`: `AStepFull` and at most `D` new
cells besides the objects of `S` and places of `more` (`AStepGrowS`), from the facts of the world
(`AStepEnv`), the place good and, at a place that is not an element, `RulePremG` at `D` and
`S`. -/
theorem abstract_step_grow_spec {w : World} {A : Annotations} {LL : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {Φ : Ir.Frame} {x : Expr}
    {more : alloc.vec.Vec eval.outcome.Place} {D : Nat} {S : List RoomLedger.SObj}
    (E : AStepEnv w A LL ctx heap depths limit rr ps R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩) (hgπ : GoodP w A ⟨Φ, x⟩)
    (hP : ¬ Place.IsElement ⟨Φ, x⟩ →
      RulePremG w A LL ctx heap depths limit rr ps R place Φ x more D S) :
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepFull ctx.program.exprs.nodes.val w ps ⟨Φ, x⟩ heap more r ∧
        AStepGrowS ctx.program.exprs.nodes.val S heap more D r ∧
        AStepDet (AErr w ps R ⟨Φ, x⟩) r ⦄ := by
  obtain ⟨b, hb, hbe⟩ := s1_spec_exists (QueryWorld.is_element_spec rfl E.hw E.hroomC hp)
  by_cases hel : Place.IsElement ⟨Φ, x⟩
  · obtain rfl : b = true := hbe.2 hel
    exact spec_mono (spec_and (astep_element_spec E.hw E.hcs E.hD hb hel) (astep_element_det hb))
      fun _ h => ⟨h.1.1, (AStepGrow.toS h.1.1.1.1 h.1.2).mono (Nat.zero_le _),
        fun q hq => (h.2.1 q hq).elim,
        fun _ _ he => he.1 hel⟩
  · obtain rfl : b = false := by
      cases b
      · rfl
      · exact absurd (hbe.1 rfl) hel
    have P := hP hel
    have hx := hp.2
    generalize hi : place.expr.val = i at hx
    have nd : ∀ {n}, ctx.program.exprs.nodes.val[i]? = some n →
        ctx.program.exprs.nodes.val[place.expr.val]? = some n := fun h => by rw [hi]; exact h
    have search : ∀ (hk : Searched x) (hnp : ∀ e l ds ty, x ≠ .project e l ds ty)
        (hao : ∀ es, x ≠ .and es ∧ x ≠ .or es)
        (B : ∃ Cr Cost Lim, SearchRest w ctx heap rr ps R ⟨Φ, x⟩ more Cr Cost Lim S ∧
          (searchEnv ctx heap w R ps ⟨Φ, x⟩ Cr Cost S).T * (Cost + 5) ≤ D),
        eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
          AStepFull ctx.program.exprs.nodes.val w ps ⟨Φ, x⟩ heap more r ∧
            AStepGrowS ctx.program.exprs.nodes.val S heap more D r ∧
            AStepDet (SearchErr w.ctx R ps ⟨Φ, x⟩) r ⦄ := by
      intro hk hnp hao B
      obtain ⟨Cr, Cost, Lim, B, hG⟩ := B
      exact spec_mono (spec_and (astep_search_spec stepAtAll StepRefinesGrow.given_proof stepGrow_project stepGrow_nameBinder E.H E.hann
        E.hC E.hWf E.hR E.hδ E.hn
        E.hcs E.hD E.hrr E.hlimit hp trivial B.hfits B.hx hk hnp hao hb hel E.hA E.hg hgπ
        (qWorld_sufficient E.hW R hk) (qWorld_partSufficient E.hW R ps hk) (qWorld_rowsFixed E.hW)
        B.hcost (.inl ⟨B.hCost,B.hCostN,B.hOb⟩) B.hCr B.hroom B.hLim B.hmore)
        (astep_search_det stepAtAll StepRefinesGrow.given_proof stepGrow_project stepGrow_nameBinder E.H E.hann E.hC E.hWf E.hR E.hδ E.hn
        E.hcs E.hD
        E.hrr E.hlimit hp trivial B.hfits B.hx hk hnp hao hb hel E.hA E.hg hgπ
        (qWorld_sufficient E.hW R hk) (qWorld_partSufficient E.hW R ps hk) (qWorld_rowsFixed E.hW)
        B.hcost (.inl ⟨B.hCost,B.hCostN,B.hOb⟩) B.hCr B.hroom B.hLim B.hmore))
        fun _ h => ⟨h.1.1, h.1.2.mono hG, h.2⟩
    have fold : (B : ∃ πs Cost Lim, FoldRest w ctx heap rr ps R ⟨Φ, x⟩ πs Cost Lim ∧
          foldGrowth R ⟨Φ, x⟩ πs (foldEnv ctx heap w R ps ⟨Φ, x⟩ πs Cost) ≤ D) →
        eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
          AStepFull ctx.program.exprs.nodes.val w ps ⟨Φ, x⟩ heap more r ∧
            AStepGrowS ctx.program.exprs.nodes.val S heap more D r ∧
            AStepDet (FoldErr w ps R ⟨Φ, x⟩) r ⦄ := by
      intro B
      obtain ⟨πs, Cost, Lim, B, hG⟩ := B
      have FP : FoldPrem stepAtAll A LL w ctx heap depths limit rr ps R place ⟨Φ, x⟩ πs Cost Lim :=
        { hH := E.H, hann := E.hann, hC := E.hC, hWf := E.hWf, hR := E.hR, hδ := E.hδ,
          hn := E.hn, hcs := E.hcs, hD := E.hD, hreps := E.hrr, hlimit := E.hlimit,
          hfo := B.hfo, hsz := B.hsz, hp := hp, hfam := trivial, hfits := B.hfits, hx := B.hx,
          hA := E.hA, hg := E.hg, hgπ := hgπ, hRF := qWorld_rowsFixed E.hW, hcost := B.hcost,
          hCost := B.hCost, hCostN := B.hCostN, hroomL := B.hroomL, hLim := B.hLim,
          hroom := B.hroom }
      have hfe : FoldErr w ps R ⟨Φ, x⟩ ↔ ∃ ρ ∈ readPrefix ps R πs, ρ ∉ ps :=
        ⟨fun ⟨πs', h1, h2⟩ => by rw [B.hfo] at h1; cases h1; exact h2,
          fun h => ⟨πs, B.hfo, h⟩⟩
      exact spec_mono (spec_and (astep_fold_spec FP hb more) (astep_fold_det FP hb more))
        fun _ h => ⟨h.1.1, (AStepGrow.toS h.1.1.1.1 h.1.2).mono hG, fun q hq => hfe.mpr (h.2.1 q hq),
          fun res hr he => h.2.2 res hr (hfe.mp he)⟩
    have body : ∀ {l e : Expr} {n : ir.program.Node} {lI : Usize}, x.bodyOp? = some (l, e) →
        ctx.program.exprs.nodes.val[place.expr.val]? = some n → bodyNode n = some lI →
        ExprRep ctx.program.exprs.nodes.val lI.val l →
        (∃ Lm Lim Hb Sz, BodyRest w A LL ctx heap limit rr ps R place lI Φ x l e more Lm Lim Hb Sz ∧
          Hb ≤ D) →
        eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
          AStepFull ctx.program.exprs.nodes.val w ps ⟨Φ, x⟩ heap more r ∧
            AStepGrowS ctx.program.exprs.nodes.val S heap more D r ∧
            AStepDet (¬ BodyDone w ps R Φ x l e) r ⦄ := by
      intro l e n lI hbo hnode hs hl B
      obtain ⟨Lm, Lim, Hb, Sz, B, hG⟩ := B
      exact spec_mono (astep_body_spec Lm Lim E.hW E.hg hb E.hn E.hw E.hcs B.hroom E.hD B.hE E.hrr
        E.hA E.hsz hp.1 hp.2 hl hbo ⟨n, hnode, hs⟩ B.hMap B.hEw B.hFz B.hHb B.hSz) fun _ h =>
        ⟨h.1, (AStepGrow.toS h.1.1.1 h.2.1).mono hG, astepDet_of_done h.2.2⟩
    have fin : ∀ {first : Bool} {l : Expr}, x = endX first l →
        (∃ L Lim, EndRest w ctx heap limit rr ps R place Φ first l more L Lim ∧
          L.T * (L.Cost + 5) + 2 * opLists ps R ⟨Φ, l⟩ ≤ D) →
        eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
          AStepFull ctx.program.exprs.nodes.val w ps ⟨Φ, x⟩ heap more r ∧
            AStepGrowS ctx.program.exprs.nodes.val S heap more D r ∧
            AStepDet (¬ EndDone w ps R Φ l first) r ⦄ := by
      intro first l hxe B
      subst hxe
      obtain ⟨L, Lim, B, hG⟩ := B
      have hN : ctx.program.exprs.nodes.val = L.nodes := B.H.nodes
      obtain ⟨hL0, hLp, hLR⟩ := And.intro B.hL0 (And.intro B.hLp B.hLR)
      subst hL0 hLp hLR
      have hw := E.hw
      have hD := E.hD
      have hp' := hp
      rw [hN] at hp' hw hD ⊢
      exact spec_mono (astep_end_spec B.H E.hW hb depths more B.hfR0 B.hfx B.hOb hw E.hcs hD B.hmore
        B.hc B.hS B.hlim E.hA E.H E.hg hgπ hp'.1 hp'.2 E.hsz B.hroom) fun _ h =>
        ⟨h.1, (AStepGrow.toS h.1.1.1 h.2.1).mono hG, astepDet_of_done h.2.2⟩
    cases hx with
    | boolean | number | text | givenNone | givenSome | «self» | «name» | binder | apply | unit
    | choose | list | append | top =>
      exact spec_mono (search trivial (fun _ _ _ _ h => by cases h)
        (fun _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩) P)
        fun _ h => ⟨h.1, h.2.1, astepDet_rule hel h.2.2⟩
    | project h =>
      obtain ⟨Cr, Cost, Lim, B, hG⟩ := P
      exact spec_mono (astep_project_spec stepAtAll StepRefinesGrow.given_proof stepGrow_project stepGrow_nameBinder E.H E.hann E.hC E.hWf E.hR E.hδ E.hn E.hcs E.hD
        E.hrr E.hlimit hp trivial B.hx hb hel E.hA E.hg hgπ
        (qWorld_sufficient E.hW R (π := ⟨Φ, .project _ _ _ _⟩) trivial)
        (qWorld_partSufficient E.hW R ps (π := ⟨Φ, .project _ _ _ _⟩) trivial)
        (qWorld_rowsFixed E.hW) B.hcost B.hCost B.hCostN B.hCr B.hroom B.hLim B.hmore B.hpg B.hT
        B.hI B.hmem B.hroomH B.hroomm) fun _ h =>
        ⟨h.1, (AStepGrow.toS h.1.1.1 h.2.1).mono hG, astepDet_rule hel (astepDet_of_done h.2.2)⟩
    | prim | range | lower | upper | member | violate | sizeOf =>
      exact spec_mono (fold P) fun _ h => ⟨h.1, h.2.1, astepDet_rule hel h.2.2⟩
    | and h =>
      exact spec_mono (spec_and (astep_andOr_spec E.hn E.hw E.hcs E.hD E.hrr E.hA E.hsz
        (Or.inl ⟨rfl, rfl⟩) hp hb P.1.hroomE P.1.hroomH P.1.hroomR more)
        (astep_andOr_det E.hn E.hw E.hrr E.hA E.hsz
        (Or.inl ⟨rfl, rfl⟩) hp hb P.1.hroomE P.1.hroomH P.1.hroomR more)) fun _ h =>
        ⟨h.1.1, (AStepGrow.toS h.1.1.1.1 h.1.2).mono P.2, astepDet_rule hel h.2⟩
    | or h =>
      exact spec_mono (spec_and (astep_andOr_spec E.hn E.hw E.hcs E.hD E.hrr E.hA E.hsz
        (Or.inr ⟨rfl, rfl⟩) hp hb P.1.hroomE P.1.hroomH P.1.hroomR more)
        (astep_andOr_det E.hn E.hw E.hrr E.hA E.hsz
        (Or.inr ⟨rfl, rfl⟩) hp hb P.1.hroomE P.1.hroomH P.1.hroomR more)) fun _ h =>
        ⟨h.1.1, (AStepGrow.toS h.1.1.1.1 h.1.2).mono P.2, astepDet_rule hel h.2⟩
    | map h hl =>
      exact spec_mono (body rfl (nd h) rfl hl (P _ hl)) fun _ h => ⟨h.1, h.2.1, astepDet_rule hel h.2.2⟩
    | filter h hl =>
      exact spec_mono (body rfl (nd h) rfl hl (P _ hl)) fun _ h => ⟨h.1, h.2.1, astepDet_rule hel h.2.2⟩
    | sort h hl =>
      exact spec_mono (body rfl (nd h) rfl hl (P _ hl)) fun _ h => ⟨h.1, h.2.1, astepDet_rule hel h.2.2⟩
    | find h hl =>
      exact spec_mono (body rfl (nd h) rfl hl (P _ hl)) fun _ h => ⟨h.1, h.2.1, astepDet_rule hel h.2.2⟩
    | any h hl =>
      exact spec_mono (body rfl (nd h) rfl hl (P _ hl)) fun _ h => ⟨h.1, h.2.1, astepDet_rule hel h.2.2⟩
    | all h hl =>
      exact spec_mono (body rfl (nd h) rfl hl (P _ hl)) fun _ h => ⟨h.1, h.2.1, astepDet_rule hel h.2.2⟩
    | sum h hl =>
      exact spec_mono (body rfl (nd h) rfl hl (P _ hl)) fun _ h => ⟨h.1, h.2.1, astepDet_rule hel h.2.2⟩
    | product h hl =>
      exact spec_mono (body rfl (nd h) rfl hl (P _ hl)) fun _ h => ⟨h.1, h.2.1, astepDet_rule hel h.2.2⟩
    | first h =>
      exact spec_mono (fin (first := true) rfl P) fun _ h => ⟨h.1, h.2.1, astepDet_rule hel h.2.2⟩
    | last h =>
      exact spec_mono (fin (first := false) rfl P) fun _ h => ⟨h.1, h.2.1, astepDet_rule hel h.2.2⟩
    | unique h hl =>
      exact spec_mono (spec_and (astep_keyed_grow_spec hb (nd h) rfl (P _ hl).1 (P _ hl).2.1
        (P _ hl).2.2.1) (astep_keyed_det hb (nd h) rfl (P _ hl).2.2.2)) fun _ h =>
        ⟨h.1.1, AStepGrow.toS h.1.1.1.1 h.1.2, astepDet_rule hel h.2⟩
    | index h hl =>
      exact spec_mono (spec_and (astep_keyed_grow_spec hb (nd h) rfl (P _ hl).1 (P _ hl).2.1
        (P _ hl).2.2.1) (astep_keyed_det hb (nd h) rfl (P _ hl).2.2.2)) fun _ h =>
        ⟨h.1.1, AStepGrow.toS h.1.1.1.1 h.1.2, astepDet_rule hel h.2⟩
    | lookup h =>
      exact spec_mono (spec_and (astep_lookup_grow_spec hb (nd h) P.1 P.2.1 P.2.2.1)
        (astep_lookup_det hb (nd h) P.2.2.2)) fun _ h =>
        ⟨h.1.1, AStepGrow.toS h.1.1.1.1 h.1.2, astepDet_rule hel h.2⟩

end Lemma.Link.QueryAStep
