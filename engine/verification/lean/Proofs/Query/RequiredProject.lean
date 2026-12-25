module

public import Proofs.Query.RequiredSets
public import Proofs.Query.ClosureDirect
public import Proofs.QueryRequiredRounds
public import Proofs.Apply.Cells
public import Proofs.Query.RequiredParts

/-! **The rule of a place in `required`** (`machine.rs`): `Requireds::form_set`, `project_set` and `compute`. From
a state in which the places under way that the place may need are below a row that a request may yet
give, `compute` gives the set of the rule of the place (`RequiredRule.rule`), with every place needed having a
set that may be read, or places needed that have none yet (`compute_spec`). Every place needed is good,
and below the place or such a row (`NG`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.RequiredLoop

open plan.occurrences.Direct.Insts
open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family Lemma.Link.Lists
open Lemma.Ir.RequiredRule Lemma.Ir.Possible
open Lemma.Link.QueryRequired (KSet kSet_mono ks_copy_spec ks_union_spec ks_inter_spec ks_none_spec
  strict_parts_spec strictIds strictIds_rep)

variable {Z : Option Sizes} {nodes : List ir.program.Node} {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
  {ms : eval.query.machine.Requireds} {W : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place}

/-- The receivers are drawn from the request used by this solve. -/
noncomputable abbrev receiverWorld (c : Ctx) (dp : Option Nat) : World :=
  match dp with
  | none => c.widening c.ann
  | some _ => c.accepting c.ann

abbrev Rc (c : Ctx) (dp : Option Nat) (π : Place) (j : Instance) : Prop :=
  MayOut (receiverWorld c dp) π (.val (.inst j))

/-! ## The places needed -/

/-- A place `σ` that the rule of `π` needs: it is good, in a sorted frame, and below `π` or a row that a
request may yet give. -/
structure NG (c : Ctx) (dp : Option Nat) (π σ : Place) : Prop where
  good : Gd c dp σ
  sorted : Sorted σ.frame
  under : Under (μ (base c dp) c.ann) π σ

/-- New late reads leave the rank unchanged. Widening has no late reads. -/
theorem needs_ng {w : Late.World} (stage : Stage (requestContext c dp) w)
    (mode : w.cut ↔ dp.isSome = true) {C : Place → Prop}
    (calm : Calm (requestContext c dp) (dp.getD 0) w C)
    {π σ : Place} (hg : Gd c dp π) (hs : Sorted π.frame)
    (needed : Needs c (Insts w) π σ)
    (hn : Needs c (Rc c dp) π σ) : NG c dp π σ := by
  obtain ⟨h1,h2⟩ := needs_good (c := c) stage.fam (by rw [stage.ctx])
    ((WState.good stage calm mode _).mpr hg) needed
  obtain ⟨h3,h4⟩ := hn.sorted (w := receiverWorld c dp) (fun _ _ h => h) hs
  refine ⟨(WState.good stage calm mode _).mp h1,h3,?_,h4⟩
  cases dp with
  | none =>
    rw [stage.wide (fun cut => by cases mode.mp cut)] at h2
    exact h2
  | some n =>
    obtain ⟨O,E,rfl,-⟩ := calm (mode.mpr rfl)
    exact h2

theorem done_insts {w : Late.World} (hS : Stage (requestContext c dp) w)
    (hc : w.cut ↔ dp.isSome = true) {C : Place → Prop}
    (hC : Calm (requestContext c dp) (dp.getD 0) w C) {ρ : Place}
    (hd : C ρ) (j : Instance) : Insts w ρ j ↔ Rc c dp ρ j := by
  cases dp with
  | none =>
    rw [hS.wide (fun cut => by cases hc.mp cut)]
    exact Late.mayOut_whole _
  | some n =>
    obtain ⟨O,E,rfl,T⟩ := hC (hc.mpr rfl)
    exact (T.last hS.setup).insts T.into hd

theorem ng_of (hW : WState Z nodes c dp W heap ps) {π σ : Place} (hg : Gd c dp π) (hs : Sorted π.frame)
    (hn : Needs c (Rc c dp) π σ) (hp : ∀ Φ e l ds ty, π = ⟨Φ, .project e l ds ty⟩ → σ = ⟨Φ, e⟩) :
    NG c dp π σ := by
  obtain ⟨⟨w,stage,mode,-,calm,-⟩,-⟩ := hW
  refine needs_ng stage mode calm hg hs ?_ hn
  by_cases proj : ∃ Φ e l ds ty, π = ⟨Φ, .project e l ds ty⟩
  · obtain ⟨Φ,e,l,ds,ty,rfl⟩ := proj
    rw [hp Φ e l ds ty rfl]
    exact .operand
  exact needs_map (fun Φ e l ds ty j he => absurd ⟨Φ,e,l,ds,ty,he⟩ proj) hn

/-- **A place `σ` that the rule of `π` asks for**, in the world `W`: it needs it, and when it is the member
of an instance of an operand, the operand is finished. -/
structure Nd (c : Ctx) (dp : Option Nat) (W : eval.query.world.World) (ps : List Place) (π σ : Place) : Prop where
  ng : NG c dp π σ
  need : Needs c (fun ρ j => Rc c dp ρ j ∧ WorldEnsure.Done W ps ρ) π σ

/-- A place that a rule needs, and that is no member of an instance of an operand. -/
theorem nd_of {ps : List Place} {π σ : Place} (h : NG c dp π σ) (hn : Needs c (Rc c dp) π σ)
    (hp : ∀ Φ e l ds ty, π = ⟨Φ, .project e l ds ty⟩ → σ = ⟨Φ, e⟩) : Nd c dp W ps π σ := by
  refine ⟨h, ?_⟩
  by_cases h : ∃ Φ e l ds ty, π = ⟨Φ, .project e l ds ty⟩
  · obtain ⟨Φ, e, l, ds, ty, rfl⟩ := h
    obtain rfl := hp _ _ _ _ _ rfl
    exact .operand
  · exact needs_map (fun Φ e l ds ty j he => absurd ⟨Φ, e, l, ds, ty, he⟩ h) hn

theorem _root_.Lemma.Link.WorldEnsure.HStep.done {W' : eval.query.world.World} {heap' : eval.heap.Heap}
    {ps' : List Place} (h : HStep nodes W heap ps W' heap' ps') {ρ : Place} (hd : WorldEnsure.Done W ps ρ) :
    WorldEnsure.Done W' ps' ρ :=
  hd.imp fun i ⟨h1, h2⟩ => ⟨QueryWays.pre_get h.places h1, h.finished i h2⟩

theorem Nd.step {W' : eval.query.world.World} {heap' : eval.heap.Heap} {ps' : List Place} {π σ : Place}
    (h : Nd c dp W ps π σ) (hs : HStep nodes W heap ps W' heap' ps') : Nd c dp W' ps' π σ :=
  ⟨h.ng, needs_map (fun _ _ _ _ _ _ _ ⟨h1, h2⟩ => ⟨h1, hs.done h2⟩) h.need⟩

/-- **What a made place needs is made.** -/
theorem WState.more (hW : WState Z nodes c dp W heap ps) {N : Place → Prop}
    (h : ∀ σ, N σ → ∃ π, InG Z π ∧ Nd c dp W ps π σ) : WState (more Z N) nodes c dp W heap ps := by
  obtain ⟨⟨w, hS, hc, hR, hC, hz⟩, hwf⟩ := hW
  refine ⟨⟨w, hS, hc, hR, hC, fun z hz' => ?_⟩, hwf⟩
  obtain ⟨z, rfl, rfl⟩ := Option.map_eq_some_iff.mp hz'
  obtain ⟨R, hG⟩ := hz z rfl
  refine ⟨R, fun σ hσ => ?_⟩
  rcases hσ with hσ | hσ
  · exact hG σ hσ
  · obtain ⟨π, h1, h2⟩ := h σ hσ
    exact needs_made (c := c) hS.fam R.table (by rw [hS.ctx]) (hG π (h1 z rfl))
      (needs_map (fun _ _ _ _ _ j _ ⟨h3, h4⟩ => (done_insts hS hc hC h4 j).mpr h3) h2.need)

/-! ## The state in a larger heap -/

theorem St.grow (T : St Z nodes c dp S ms W heap ps) {heap' : eval.heap.Heap}
    (hext : HeapExtends heap heap') (hwf : WfHeap nodes heap') (hsm : CellsSmall heap') :
    St Z nodes c dp S ms W heap' ps ∧ Stp nodes ms W heap ps ms W heap' ps := by
  obtain ⟨h1, h2⟩ := T.world.grow hext hwf hsm
  exact ⟨⟨h1, T.requireds.world hext (List.prefix_refl _) h1.table.2.1⟩, h2, .refl ms⟩

/-! ## The rule of a form -/

/-- **What the rule of the form of a place gives** (`form_set`): the set `formSet`, every place needed
having a set that may be read but for the strict parts; or a place needed with no set yet, and in `wanted`
only such places. -/
def FPost (Z : Option Sizes) (nodes : List ir.program.Node) (c : Ctx) (dp : Option Nat) (S : Place → Set Key)
    (ms : eval.query.machine.Requireds) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (π : Place)
    (r : core.result.Result eval.query.machine.KeySet eval.query.table.Halt ×
      eval.query.machine.Requireds × eval.query.world.World × eval.heap.Heap ×
      alloc.vec.Vec eval.outcome.Place) : Prop :=
  match r.1 with
  | .Ok ks => ∃ ps', St Z nodes c dp S r.2.1 r.2.2.1 r.2.2.2.1 ps' ∧
      Stp nodes ms W heap ps r.2.1 r.2.2.1 r.2.2.2.1 ps' ∧
      Tracks ms.collect_keys r.2.2.2.1 ks (formSet c (Rc c dp) S π.frame π.expr) ∧
      (∀ σ, Needs c (Rc c dp) π σ → NG c dp π σ ∧
        (Avail r.2.1 ps' σ ∨ ∃ p ∈ π.expr.strictParts, σ = ⟨π.frame, p⟩)) ∧
      2 * r.2.2.2.1.cells.val.length + 2 ≤ Usize.max ∧ r.2.2.2.2.val = []
  | .Err (.Need q) => ∃ ps', St Z nodes c dp S r.2.1 r.2.2.1 r.2.2.2.1 ps' ∧
      Stp nodes ms W heap ps r.2.1 r.2.2.1 r.2.2.2.1 ps' ∧
      Lacks nodes ms ps (Nd c dp r.2.2.1 ps' π) r.2.2.2.1 q ∧
      ∀ q' ∈ r.2.2.2.2.val, Lacks nodes ms ps (Nd c dp r.2.2.1 ps' π) r.2.2.2.1 q'
  | .Err (.Stop s) => s = .Index

abbrev RawRule (M : Type) := core.result.Result eval.query.machine.KeySet eval.query.table.Halt ×
  eval.query.machine.Requireds × eval.query.world.World × eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × M

abbrev ruleResult {M : Type} (r : RawRule M) :=
  (r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1)

def emptyRule {M : Type} (buf : eval.table.IndexBuffer M)
    (ms : eval.query.machine.Requireds) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (wanted : alloc.vec.Vec eval.outcome.Place) (s : M) : Result (RawRule M) := do
  let (r,t) ← eval.query.machine.KeySet.try_none buf s
  let r1 ← eval.query.astep.lists.allocated r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | .Continue ks => ok (.Ok ks,ms,W,heap,wanted,t)
  | .Break residual =>
    let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      eval.query.machine.KeySet (core.convert.FromSame eval.query.table.Halt) residual
    ok (r2,ms,W,heap,wanted,t)

theorem empty_rule_spec (ms : eval.query.machine.Requireds) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (wanted : alloc.vec.Vec eval.outcome.Place) :
    emptyRule QueryTable.directIds ms W heap wanted () ⦃ r =>
      ∃ ks, r = (.Ok ks,ms,W,heap,wanted,()) ∧ Tracks ms.collect_keys heap ks ∅ ⦄ := by
  unfold emptyRule
  refine spec_bind (try_none_spec ms.collect_keys heap) ?_
  rintro ⟨r,⟨⟩⟩ ⟨ks,eq,hk⟩
  dsimp only at eq
  subst r
  simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
  exact ⟨ks,rfl,hk⟩

/-- A rule that needs nothing but the strict parts and gives no key. -/
theorem fpost_none (T : St Z nodes c dp S ms W heap ps) (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max)
    {wanted : alloc.vec.Vec eval.outcome.Place} (hwanted : wanted.val = []) {π : Place}
    (hX : formSet c (Rc c dp) S π.frame π.expr = ∅)
    (hN : ∀ σ, Needs c (Rc c dp) π σ → NG c dp π σ)
    (hs : ∀ σ, Needs c (Rc c dp) π σ → ∃ p ∈ π.expr.strictParts, σ = ⟨π.frame, p⟩) :
    emptyRule QueryTable.directIds ms W heap wanted () ⦃ r =>
      FPost Z nodes c dp S ms W heap ps π (ruleResult r) ⦄ := by
  refine spec_mono (empty_rule_spec ms W heap wanted) ?_
  rintro _ ⟨ks,rfl,hk⟩
  exact ⟨ps, T, T.refl, by rw [hX]; exact hk, fun σ h => ⟨hN σ h, Or.inr (hs σ h)⟩, hroom, hwanted⟩

/-- A rule that reads the sets of the places `N`. -/
theorem fpost_got {N : Place → Prop} {X : Set Key}
    {r : core.result.Result eval.query.machine.KeySet eval.query.table.Halt}
    {ms' : eval.query.machine.Requireds} {W' : eval.query.world.World} {heap' : eval.heap.Heap}
    {wanted : alloc.vec.Vec eval.outcome.Place} {π : Place}
    (hpj : ∀ e l ds ty, π.expr ≠ .project e l ds ty)
    (hg : Got Z nodes c dp S ms W heap ps N X r ms' W' heap') (hwanted : wanted.val = [])
    (hroom : 2 * heap'.cells.val.length + 2 ≤ Usize.max)
    (hX : formSet c (Rc c dp) S π.frame π.expr = X)
    (hN : ∀ σ, Needs c (Rc c dp) π σ → NG c dp π σ) (hN' : ∀ σ, N σ → Needs c (Rc c dp) π σ)
    (hs : ∀ σ, Needs c (Rc c dp) π σ → N σ ∨ ∃ p ∈ π.expr.strictParts, σ = ⟨π.frame, p⟩) :
    FPost Z nodes c dp S ms W heap ps π (r, ms', W', heap', wanted) := by
  cases r with
  | Ok ks =>
    obtain ⟨ps', T', h1, h2, h3⟩ := hg
    exact ⟨ps', T', h1, by rw [hX]; exact h2, fun σ h => ⟨hN σ h, (hs σ h).imp_left (h3 σ)⟩, hroom, hwanted⟩
  | Err x =>
    cases x with
    | Need q =>
      obtain ⟨ps', T', h1, σ, h2, h3⟩ := hg
      exact ⟨ps', T', h1, ⟨σ, nd_of (hN σ (hN' σ h2)) (hN' σ h2)
        fun _ _ _ _ _ he => absurd (congrArg Place.expr he) (hpj _ _ _ _), h3⟩, fun q' hq => by
        dsimp only at hq
        rw [hwanted] at hq
        simp at hq⟩
    | Stop s => exact hg

/-- The place of a pending thunk, none for a ready one. -/
theorem pending_place_spec {t : Usize} {τ : Thunk} (h : ThunkRep nodes heap t.val τ) :
    eval.query.machine.pending_place heap t ⦃ r => match τ with
      | .pending x Φ => ∃ q, r = some q ∧ PlaceRep nodes heap q ⟨Φ, x⟩
      | .ready _ => r = none ⦄ := by
  unfold eval.query.machine.pending_place
  cases h with
  | ready hc _ => rw [vec_index_ok hc, bind_ok, spec_ok]
  | pending hc he hf =>
    rw [vec_index_ok hc, bind_ok, spec_ok]
    exact ⟨_, rfl, hf, he⟩

/-- A rule that reads the set of the place of a pending thunk, and gives no key for a ready one. -/
theorem fpost_pending (T : St Z nodes c dp S ms W heap ps) (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max)
    {wanted : alloc.vec.Vec eval.outcome.Place} (hwanted : wanted.val = []) {π : Place}
    (hpj : ∀ e l ds ty, π.expr ≠ .project e l ds ty) (hw : ∀ σ, NG c dp π σ → Wait ms ps σ → AtRow σ)
    (hN : ∀ σ, Needs c (Rc c dp) π σ → NG c dp π σ) {t : Usize} {τ : Thunk} (ht : ThunkRep nodes heap t.val τ)
    (hp : ∀ e Φ, τ = .pending e Φ → formSet c (Rc c dp) S π.frame π.expr = S ⟨Φ, e⟩ ∧
      ∀ σ, Needs c (Rc c dp) π σ ↔ σ = ⟨Φ, e⟩)
    (hr : ∀ v, τ = .ready v → formSet c (Rc c dp) S π.frame π.expr = ∅ ∧ ∀ σ, ¬ Needs c (Rc c dp) π σ) :
    (do
      let o1 ← eval.query.machine.pending_place heap t
      match o1 with
      | none => emptyRule QueryTable.directIds ms W heap wanted ()
      | some q =>
        let (r,t,s) ← ms.try_get QueryTable.directIds (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) W q ()
        ok (r,t,W,heap,wanted,s)) ⦃ r => FPost Z nodes c dp S ms W heap ps π (ruleResult r) ⦄ := by
  refine spec_bind (pending_place_spec ht) ?_
  intro o ho
  cases τ with
  | ready v =>
    obtain ⟨h1, h2⟩ := hr v rfl
    dsimp only at ho
    subst ho
    exact fpost_none T hroom hwanted h1 (fun σ h => absurd h (h2 σ)) fun σ h => absurd h (h2 σ)
  | pending e Φ =>
    obtain ⟨h1, h2⟩ := hp e Φ rfl
    obtain ⟨q, rfl, hq⟩ := ho
    simp only []
    refine spec_bind (get_got T hroom hq (hw _ (hN _ ((h2 _).mpr rfl)))) ?_
    rintro ⟨r, ms1, ⟨⟩⟩ hg
    simp only [uncurry, spec_ok]
    exact fpost_got hpj hg hwanted hroom h1 hN (fun σ h => (h2 σ).mpr h) fun σ h => Or.inl ((h2 σ).mp h)

/-- The places of some expressions in a frame. -/
def Parts (Φ : Frame) (es : List Expr) : List Place := es.map fun e => ⟨Φ, e⟩

theorem mem_parts {Φ : Frame} {es : List Expr} {σ : Place} :
    σ ∈ Parts Φ es ↔ ∃ p ∈ es, σ = ⟨Φ, p⟩ := by
  simp [Parts, eq_comm]

/-- **`Requireds::project_set`**: `operand` and `member`. -/
theorem project_set_spec (hrep : (requestContext c dp).Fits) (hδ : (requestContext c dp).δ = δRust)
    (hZ : SzEnv Z nodes c dp)
    (T : St Z nodes c dp S ms W heap ps) (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max)
    {frame e l : Usize} {Φ : Frame} {x : Expr} {ln : Nat} {ds : Finset Nat} {ty : Ty}
    (hΦ : FrameRep nodes heap frame.val Φ) (hx : ExprRep nodes e.val x) (hl : NatRep l ln)
    (hg : Gd c dp ⟨Φ, .project x ln ds ty⟩) (hm : InG Z ⟨Φ, .project x ln ds ty⟩) (hs : Sorted Φ)
    (hw : ∀ σ, NG c dp ⟨Φ, .project x ln ds ty⟩ σ → Wait ms ps σ → AtRow σ)
    {wanted : alloc.vec.Vec eval.outcome.Place} (hwanted : wanted.val = []) :
    ms.try_project_set Lemma_irEvalQueryMachineRequiredBuffer W heap ⟨frame,e⟩ l wanted () ⦃ r =>
      FPost Z nodes c dp S ms W heap ps ⟨Φ, .project x ln ds ty⟩
        (r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1) ⦄ := by
  have hop0 : ∀ W ps, Nd c dp W ps ⟨Φ, .project x ln ds ty⟩ ⟨Φ, x⟩ := fun _ _ =>
    nd_of (ng_of T.world hg hs .operand fun _ _ _ _ _ h => by cases h; rfl) .operand
      fun _ _ _ _ _ h => by cases h; rfl
  have hop : NG c dp ⟨Φ, .project x ln ds ty⟩ ⟨Φ, x⟩ :=
    ng_of T.world hg hs .operand fun _ _ _ _ _ h => by cases h; rfl
  have hq : PlaceRep nodes heap { frame, expr := e } ⟨Φ, x⟩ := ⟨hΦ, hx⟩
  unfold eval.query.machine.Requireds.try_project_set
  refine spec_bind (get_got T hroom hq (hw _ hop)) ?_
  rintro ⟨r, ms1, ⟨⟩⟩ hg1
  dsimp only at hg1
  simp only [uncurry]
  -- an error of a step
  have fail : ∀ {h : eval.query.table.Halt} {N : Place → Prop} {X : Set Key}
      {ms' : eval.query.machine.Requireds} {W' : eval.query.world.World} {heap' : eval.heap.Heap},
      Got Z nodes c dp S ms W heap ps N X (.Err h) ms' W' heap' →
      (∀ W ps, ∀ σ, N σ → Nd c dp W ps ⟨Φ, .project x ln ds ty⟩ σ) →
      FPost Z nodes c dp S ms W heap ps ⟨Φ, .project x ln ds ty⟩ (.Err h, ms', W', heap', wanted) := by
    intro h N X ms' W' heap' hg hN
    cases h with
    | Need q =>
      obtain ⟨ps', T', h1, σ, h2, h3⟩ := hg
      exact ⟨ps', T', h1, ⟨σ, hN _ _ σ h2, h3⟩, fun q' hq => by
        dsimp only at hq
        rw [hwanted] at hq
        simp at hq⟩
    | Stop s => exact hg
  cases r with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact fail hg1 fun W ps σ h => h ▸ hop0 W ps
  | Ok k1 =>
  obtain ⟨ps1, T1, hs1, hk1, hav1⟩ := hg1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨⟨⟨w, hSt, hc, hW, hC, hsz⟩, hwf⟩, hM⟩ := T1
  have T1 : St Z nodes c dp S ms1 W heap ps1 := ⟨⟨⟨w, hSt, hc, hW, hC, hsz⟩, hwf⟩, hM⟩
  erw [WorldStorage.direct_record]
  simp only [Std.bind_assoc]
  refine spec_bind (record_sz hSt hc hrep hδ hZ hW hC hwf hsz hq ((WState.good hSt hC hc _).mpr hop.good)
    fun z h => ?_) ?_
  · obtain ⟨R, hG⟩ := hsz z h
    exact needs_made hSt.fam R.table (by rw [hSt.ctx]) (hG _ (hm z h)) .operand
  rintro ⟨r, W2, heap2⟩ hr
  dsimp only at hr
  simp only [uncurry,bind_ok]
  cases r with
  | Err s =>
    simp only [spec_ok]
    exact hr
  | Ok rc =>
  obtain ⟨w2, ps2, a, hSt2, hN2, hW2, hC2, hst2, hd, hrc, hex, -, hsz2⟩ := hr
  have hc2 : w2.cut ↔ dp.isSome = true := by
    refine ⟨fun h => hc.mp ?_,fun h => hN2.2.1 (hc.mpr h)⟩
    by_contra no
    rw [hN2.1 no] at h
    exact no h
  have T2 : St Z nodes c dp S ms1 W2 heap2 ps2 :=
    ⟨⟨⟨w2, hSt2, hc2, hW2, hC2, hsz2⟩, hst2.wf⟩, hM.world hst2.heap hst2.places hW2.table.2.1⟩
  have hs2 : Stp nodes ms W heap ps ms1 W2 heap2 ps2 := hs1.trans ⟨hst2, .refl _⟩
  simp only []
  obtain ⟨js,run,hjs⟩ := spec_imp_exists (insts_of_spec hrc.1)
  have read := direct_copy_result (call := eval.query.world.try_insts_of
    (Lemma_irPlanTypingSlot _) heap2 rc.rep ()) run
  erw [read,bind_ok]
  simp only [uncurry,eval.query.astep.lists.allocated,bind_ok]
  have hR : ∀ J, J ∈ a.rep.parts.insts ↔ Rc c dp ⟨Φ, x⟩ J := fun J =>
    (hex.insts J).symm.trans (done_insts hSt2 hc2 hC2 hd J)
  have hneeds : ∀ σ, Needs c (Rc c dp) ⟨Φ, .project x ln ds ty⟩ σ → NG c dp ⟨Φ, .project x ln ds ty⟩ σ := by
    intro σ hn
    refine needs_ng hSt2 hc2 hC2 hg hs (needs_map (fun Φ' e' l' ds' ty' j h hj => ?_) hn) hn
    cases h
    exact (done_insts hSt2 hc2 hC2 hd j).mpr hj
  refine spec_bind (member_places_spec T2.world (js := alloc.vec.Vec.deref js)
    (by simpa [alloc.vec.Vec.deref] using hjs) hl) ?_
  rintro ⟨r, heap3, ⟨⟩⟩ hr
  dsimp only at hr
  simp only [uncurry]
  cases r with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    dsimp only at hr
    subst hr
    rfl
  | Ok qs =>
  obtain ⟨hext3, hwf3, hsm3, ρs, hρ, hmem⟩ := hr
  obtain ⟨T3, hs3⟩ := T2.grow hext3 hwf3 hsm3
  have hs3 := hs2.trans hs3
  simp only [bind_ok]
  have hmem' : ∀ σ, σ ∈ ρs ↔ ∃ J, Rc c dp ⟨Φ, x⟩ J ∧ MemberAt c.prog ln J σ := fun σ => by
    rw [hmem σ]
    exact exists_congr fun J => and_congr_left fun _ => hR J
  have hmn : ∀ σ ∈ ρs, Needs c (Rc c dp) ⟨Φ, .project x ln ds ty⟩ σ := fun σ h => by
    obtain ⟨J, hJ, D, m, hD, hm, rfl⟩ := (hmem' σ).mp h
    exact .member hJ hD hm
  refine spec_bind (table_room_spec _) ?_
  intro r0 hr0
  cases r0 with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    dsimp only at hr0
    subst hr0
    rfl
  | Ok _ =>
  simp only [bind_ok]
  have hbig := usize_big
  have hroom3 : 2 * heap3.cells.val.length + 2 ≤ Usize.max := by
    have : heap3.cells.val.length ≤ heapRoom := by simpa using hr0
    omega
  have hw3 : ∀ σ ∈ ρs, Wait ms1 ps2 σ → AtRow σ := fun σ h h' =>
    hw σ (hneeds σ (hmn σ h)) ((hs3.wait T σ).mp h')
  refine spec_bind (lacking_spec T3 hroom3 (qs := alloc.vec.Vec.deref qs) (σs := ρs)
    (by simpa [alloc.vec.Vec.deref] using hρ) hw3) ?_
  rintro ⟨r, ms4, W4, ⟨⟩⟩ hr
  dsimp only at hr
  simp only [uncurry]
  cases r with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    dsimp only at hr
    subst hr
    rfl
  | Ok out =>
  obtain ⟨ps4, T4, hs4, hout⟩ := hr
  simp only [bind_ok]
  have hs4' := hs3.trans hs4
  have hs24 : HStep nodes W2 heap2 ps2 W4 heap3 ps4 := ((T2.grow hext3 hwf3 hsm3).2.trans hs4).world
  have nds : ∀ σ ∈ ρs, Nd c dp W2 ps2 ⟨Φ, .project x ln ds ty⟩ σ := fun σ h => by
    refine ⟨hneeds σ (hmn σ h), ?_⟩
    obtain ⟨J, hJ, D, m, hD, hm, rfl⟩ := (hmem' σ).mp h
    exact .member ⟨hJ, hd⟩ hD hm
  have lack : ∀ q ∈ out.val, Lacks nodes ms ps (Nd c dp W4 ps4 ⟨Φ, .project x ln ds ty⟩) heap3 q := fun q h => by
    obtain ⟨σ, h1, h2, h3⟩ := hout q h
    exact ⟨σ, (nds σ h1).step hs24, h2, h3.back T hs3⟩
  rw [show alloc.vec.Vec.is_empty out = ok (decide (out.length = 0)) from rfl, bind_ok]
  by_cases ho : out.val = []
  · have hb : decide (out.length = 0) = true := by simp [alloc.vec.Vec.length, ho]
    rw [hb]
    simp only [↓reduceIte]
    refine spec_bind (inter_of_spec T4 hroom3 (qs := alloc.vec.Vec.deref qs) (σs := ρs)
      (by simpa [alloc.vec.Vec.deref] using hρ) fun σ h h' => hw3 σ h ((hs4.wait T3 σ).mp h')) ?_
    rintro ⟨r, ms5, W5, ⟨⟩⟩ hg5
    dsimp only at hg5
    simp only [uncurry]
    cases r with
    | Err h =>
      simp only [bind_ok, from_halt, spec_ok]
      cases h with
      | Stop s => exact hg5
      | Need q =>
        obtain ⟨ps5, T5, hs5, σ, h1, h2, h3⟩ := hg5
        exact ⟨ps5, T5, hs4'.trans hs5, ⟨σ, (nds σ h1).step (hs24.trans hs5.world), h2, h3.back T hs4'⟩,
          fun q' hq => by
            dsimp only at hq
            rw [hwanted] at hq
            simp at hq⟩
    | Ok k2 =>
    obtain ⟨ps5, T5, hs5, hk2, hav2⟩ := hg5
    simp only [bind_ok]
    rw [hs4'.requireds.mode] at hk2
    refine spec_bind (try_union_spec (Tracks.mono (heapExtends_trans hst2.heap hext3) hk1) hk2 hroom3) ?_
    rintro ⟨status,⟨⟩⟩ ⟨k3,eq,hk3⟩
    dsimp only at eq
    subst status
    simp only [uncurry,bind_ok,spec_ok]
    have hs14 : Stp nodes ms1 W heap ps1 ms4 W4 heap3 ps4 :=
      (Stp.trans ⟨hst2, .refl _⟩ (T2.grow hext3 hwf3 hsm3).2).trans hs4
    refine ⟨ps5, T5, hs4'.trans hs5, ?_, fun σ hn => ⟨hneeds σ hn, Or.inl ?_⟩, hroom3, hwanted⟩
    · have : formSet c (Rc c dp) S Φ (.project x ln ds ty) = S ⟨Φ, x⟩ ∪ Meet S ρs := by
        simp only [formSet]
        congr 1
        ext k
        simp only [Set.mem_ofPred_eq, Meet]
        constructor
        · intro h σ hσ
          obtain ⟨J, hJ, D, m, hD, hm, rfl⟩ := (hmem' σ).mp hσ
          exact h J hJ D m hD hm
        · intro h J hJ D m hD hm
          exact h _ ((hmem' _).mpr ⟨J, hJ, D, m, hD, hm, rfl⟩)
      show Tracks ms.collect_keys heap3 k3 (formSet c (Rc c dp) S Φ (.project x ln ds ty))
      rw [this]
      exact hk3
    · cases hn with
      | operand => exact ((hav1 _ rfl).step T1 hs14).step T4 hs5
      | member hj hD hm => exact hav2 _ ((hmem' _).mpr ⟨_, hj, _, _, hD, hm, rfl⟩)
      | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
  · have hb : decide (out.length = 0) = false := by simp [alloc.vec.Vec.length, ho]
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨q, l', ho'⟩ := List.exists_cons_of_ne_nil ho
    have hq0 : out.val[(0#usize : Usize).val]? = some q := by simp [ho']
    rw [vec_index_ok hq0, bind_ok, spec_ok]
    exact ⟨ps4, T4, hs4', lack q (by rw [ho']; simp), lack⟩

end Lemma.Link.RequiredLoop
