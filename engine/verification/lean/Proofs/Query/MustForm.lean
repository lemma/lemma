module

public import Proofs.Query.MustSets
public import Proofs.QueryMustRounds
public import Proofs.Apply.Cells
public import Proofs.Query.MustParts

/-! **The rule of a place in `must`** (`machine.rs`): `Musts::form_set`, `project_set` and `compute`. From
a state in which the places under way that the place may need are below a row that a request may yet
give, `compute` gives the set of the rule of the place (`MustRule.rule`), with every place needed having a
set that may be read, or places needed that have none yet (`compute_spec`). Every place needed is good,
and below the place or such a row (`NG`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.MustLoop

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family Lemma.Link.Lists
open Lemma.Ir.MustRule Lemma.Ir.Possible
open Lemma.Link.QueryMust (KSet kSet_mono ks_copy_spec ks_union_spec ks_inter_spec ks_none_spec
  strict_parts_spec strictIds strictIds_rep)

variable {Z : Option Sizes} {nodes : List ir.program.Node} {c : Ctx} {dp : Nat} {S : Place → Set Key}
  {ms : eval.query.machine.Musts} {W : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place}

/-- The instances that a place may be, over the requests that a plan may accept. -/
abbrev Rc (c : Ctx) : Place → Instance → Prop := c.MayInst c.ann

/-! ## The places needed -/

/-- A place `σ` that the rule of `π` needs: it is good, in a sorted frame, and below `π` or a row that a
request may yet give. -/
structure NG (c : Ctx) (dp : Nat) (π σ : Place) : Prop where
  good : Gd c dp σ
  sorted : Sorted σ.frame
  under : Under (μ (base c dp) c.ann) π σ

/-- **The places that the rule of a good place needs** (`needs_good`), in the world `w` of a round that
finds the instances of the operand of a projection. -/
theorem needs_ng {O : Place → Outcome → Prop} {E : Place → Thunk → Prop}
    (F : FamWorld (Late.round (bare c) dp O E) c.ann) {π σ : Place} (hg : Gd c dp π) (hs : Sorted π.frame)
    (hi : ∀ Φ e l ds ty j, π = ⟨Φ, .project e l ds ty⟩ → Rc c ⟨Φ, e⟩ j →
      Insts (Late.round (bare c) dp O E) ⟨Φ, e⟩ j)
    (hn : Needs c (Rc c) π σ) : NG c dp π σ := by
  obtain ⟨h1, h2⟩ := needs_good (c := c) F rfl hg (needs_map hi hn)
  obtain ⟨h3, h4⟩ := hn.sorted (w := c.accepting c.ann) (fun _ _ h => h) hs
  exact ⟨h1, h3, h2, h4⟩

/-- A place whose record a world holds, at the end of the rounds: the round finds the instances that it
may be. -/
theorem done_insts {w : Late.World} (hS : Stage (bare c) w) (hc : w.cut) {C : Place → Prop}
    (hC : Calm (bare c) dp w C) {ρ : Place} (hd : C ρ) (j : Instance) : Insts w ρ j ↔ Rc c ρ j := by
  obtain ⟨O, E, rfl, T⟩ := hC hc
  exact (T.last hS.setup).insts T.into hd

theorem WState.fam (hW : WState Z nodes c dp W heap ps) : ∃ O E, FamWorld (Late.round (bare c) dp O E) c.ann := by
  obtain ⟨⟨w, hS, hc, -, hC, -⟩, -⟩ := hW
  obtain ⟨O, E, rfl, -⟩ := hC hc
  exact ⟨O, E, hS.fam⟩

theorem ng_of (hW : WState Z nodes c dp W heap ps) {π σ : Place} (hg : Gd c dp π) (hs : Sorted π.frame)
    (hn : Needs c (Rc c) π σ) (hp : ∀ Φ e l ds ty, π = ⟨Φ, .project e l ds ty⟩ → σ = ⟨Φ, e⟩) :
    NG c dp π σ := by
  obtain ⟨O, E, F⟩ := hW.fam
  by_cases h : ∃ Φ e l ds ty, π = ⟨Φ, .project e l ds ty⟩
  · obtain ⟨Φ, e, l, ds, ty, rfl⟩ := h
    obtain rfl := hp _ _ _ _ _ rfl
    obtain ⟨h1, h2⟩ := needs_good (c := c) F rfl hg (.operand (R := Insts (Late.round (bare c) dp O E)))
    obtain ⟨h3, h4⟩ := hn.sorted (w := c.accepting c.ann) (fun _ _ h => h) hs
    exact ⟨h1, h3, h2, h4⟩
  · exact needs_ng F hg hs (fun Φ e l ds ty j he => absurd ⟨Φ, e, l, ds, ty, he⟩ h) hn

/-- **A place `σ` that the rule of `π` asks for**, in the world `W`: it needs it, and when it is the member
of an instance of an operand, the operand is finished. -/
structure Nd (c : Ctx) (dp : Nat) (W : eval.query.world.World) (ps : List Place) (π σ : Place) : Prop where
  ng : NG c dp π σ
  need : Needs c (fun ρ j => Rc c ρ j ∧ WorldEnsure.Done W ps ρ) π σ

/-- A place that a rule needs, and that is no member of an instance of an operand. -/
theorem nd_of {ps : List Place} {π σ : Place} (h : NG c dp π σ) (hn : Needs c (Rc c) π σ)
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
  exact ⟨⟨h1, T.musts.world hext (List.prefix_refl _) h1.table.2.1⟩, h2, .refl ms⟩

/-! ## The rule of a form -/

/-- **What the rule of the form of a place gives** (`form_set`): the set `formSet`, every place needed
having a set that may be read but for the strict parts; or a place needed with no set yet, and in `wanted`
only such places. -/
def FPost (Z : Option Sizes) (nodes : List ir.program.Node) (c : Ctx) (dp : Nat) (S : Place → Set Key)
    (ms : eval.query.machine.Musts) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (π : Place)
    (r : core.result.Result eval.query.machine.KeySet eval.query.table.Halt ×
      eval.query.machine.Musts × eval.query.world.World × eval.heap.Heap ×
      alloc.vec.Vec eval.outcome.Place) : Prop :=
  match r.1 with
  | .Ok ks => ∃ ps', St Z nodes c dp S r.2.1 r.2.2.1 r.2.2.2.1 ps' ∧
      Stp nodes ms W heap ps r.2.1 r.2.2.1 r.2.2.2.1 ps' ∧
      Tracks ms.collect_keys r.2.2.2.1 ks (formSet c (Rc c) S π.frame π.expr) ∧
      (∀ σ, Needs c (Rc c) π σ → NG c dp π σ ∧
        (Avail r.2.1 ps' σ ∨ ∃ p ∈ π.expr.strictParts, σ = ⟨π.frame, p⟩)) ∧
      2 * r.2.2.2.1.cells.val.length + 2 ≤ Usize.max ∧ r.2.2.2.2.val = []
  | .Err (.Need q) => ∃ ps', St Z nodes c dp S r.2.1 r.2.2.1 r.2.2.2.1 ps' ∧
      Stp nodes ms W heap ps r.2.1 r.2.2.1 r.2.2.2.1 ps' ∧
      Lacks nodes ms ps (Nd c dp r.2.2.1 ps' π) r.2.2.2.1 q ∧
      ∀ q' ∈ r.2.2.2.2.val, Lacks nodes ms ps (Nd c dp r.2.2.1 ps' π) r.2.2.2.1 q'
  | .Err (.Stop s) => s = .Index

/-- A rule that needs nothing but the strict parts and gives no key. -/
theorem fpost_none (T : St Z nodes c dp S ms W heap ps) (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max)
    {wanted : alloc.vec.Vec eval.outcome.Place} (hwanted : wanted.val = []) {π : Place}
    (hX : formSet c (Rc c) S π.frame π.expr = ∅)
    (hN : ∀ σ, Needs c (Rc c) π σ → NG c dp π σ)
    (hs : ∀ σ, Needs c (Rc c) π σ → ∃ p ∈ π.expr.strictParts, σ = ⟨π.frame, p⟩) :
    (do
      let ks ← eval.query.machine.KeySet.none
      ok (core.result.Result.Ok ks, ms, W, heap, wanted)) ⦃ FPost Z nodes c dp S ms W heap ps π ⦄ := by
  refine spec_bind (tracked_none ms.collect_keys heap) ?_
  intro ks hk
  rw [spec_ok]
  exact ⟨ps, T, T.refl, by rw [hX]; exact hk, fun σ h => ⟨hN σ h, Or.inr (hs σ h)⟩, hroom, hwanted⟩

/-- A rule that reads the sets of the places `N`. -/
theorem fpost_got {N : Place → Prop} {X : Set Key}
    {r : core.result.Result eval.query.machine.KeySet eval.query.table.Halt}
    {ms' : eval.query.machine.Musts} {W' : eval.query.world.World} {heap' : eval.heap.Heap}
    {wanted : alloc.vec.Vec eval.outcome.Place} {π : Place}
    (hpj : ∀ e l ds ty, π.expr ≠ .project e l ds ty)
    (hg : Got Z nodes c dp S ms W heap ps N X r ms' W' heap') (hwanted : wanted.val = [])
    (hroom : 2 * heap'.cells.val.length + 2 ≤ Usize.max)
    (hX : formSet c (Rc c) S π.frame π.expr = X)
    (hN : ∀ σ, Needs c (Rc c) π σ → NG c dp π σ) (hN' : ∀ σ, N σ → Needs c (Rc c) π σ)
    (hs : ∀ σ, Needs c (Rc c) π σ → N σ ∨ ∃ p ∈ π.expr.strictParts, σ = ⟨π.frame, p⟩) :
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
    (hN : ∀ σ, Needs c (Rc c) π σ → NG c dp π σ) {t : Usize} {τ : Thunk} (ht : ThunkRep nodes heap t.val τ)
    (hp : ∀ e Φ, τ = .pending e Φ → formSet c (Rc c) S π.frame π.expr = S ⟨Φ, e⟩ ∧
      ∀ σ, Needs c (Rc c) π σ ↔ σ = ⟨Φ, e⟩)
    (hr : ∀ v, τ = .ready v → formSet c (Rc c) S π.frame π.expr = ∅ ∧ ∀ σ, ¬ Needs c (Rc c) π σ) :
    (do
      let o1 ← eval.query.machine.pending_place heap t
      match o1 with
      | none =>
        let ks ← eval.query.machine.KeySet.none
        ok (core.result.Result.Ok ks, ms, W, heap, wanted)
      | some q =>
        let (r, self1, world1) ← eval.query.machine.Musts.get ms W q
        ok (r, self1, world1, heap, wanted)) ⦃ FPost Z nodes c dp S ms W heap ps π ⦄ := by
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
    rintro ⟨r, ms1, W1⟩ hg
    simp only [uncurry, spec_ok]
    exact fpost_got hpj hg hwanted hroom h1 hN (fun σ h => (h2 σ).mpr h) fun σ h => Or.inl ((h2 σ).mp h)

/-- The places of some expressions in a frame. -/
def Parts (Φ : Frame) (es : List Expr) : List Place := es.map fun e => ⟨Φ, e⟩

theorem mem_parts {Φ : Frame} {es : List Expr} {σ : Place} :
    σ ∈ Parts Φ es ↔ ∃ p ∈ es, σ = ⟨Φ, p⟩ := by
  simp [Parts, eq_comm]

/-- **`Musts::project_set`**: `operand` and `member`. -/
theorem project_set_spec (hrep : (bare c).Fits) (hδ : (bare c).δ = δRust)
    (hZ : SzEnv Z nodes c dp)
    (T : St Z nodes c dp S ms W heap ps) (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max)
    {frame e l : Usize} {Φ : Frame} {x : Expr} {ln : Nat} {ds : Finset Nat} {ty : Ty}
    (hΦ : FrameRep nodes heap frame.val Φ) (hx : ExprRep nodes e.val x) (hl : NatRep l ln)
    (hg : Gd c dp ⟨Φ, .project x ln ds ty⟩) (hm : InG Z ⟨Φ, .project x ln ds ty⟩) (hs : Sorted Φ)
    (hw : ∀ σ, NG c dp ⟨Φ, .project x ln ds ty⟩ σ → Wait ms ps σ → AtRow σ)
    {wanted : alloc.vec.Vec eval.outcome.Place} (hwanted : wanted.val = []) :
    eval.query.machine.Musts.project_set ms W heap frame e l wanted ⦃
      FPost Z nodes c dp S ms W heap ps ⟨Φ, .project x ln ds ty⟩ ⦄ := by
  have hop0 : ∀ W ps, Nd c dp W ps ⟨Φ, .project x ln ds ty⟩ ⟨Φ, x⟩ := fun _ _ =>
    nd_of (ng_of T.world hg hs .operand fun _ _ _ _ _ h => by cases h; rfl) .operand
      fun _ _ _ _ _ h => by cases h; rfl
  have hop : NG c dp ⟨Φ, .project x ln ds ty⟩ ⟨Φ, x⟩ :=
    ng_of T.world hg hs .operand fun _ _ _ _ _ h => by cases h; rfl
  have hq : PlaceRep nodes heap { frame, expr := e } ⟨Φ, x⟩ := ⟨hΦ, hx⟩
  unfold eval.query.machine.Musts.project_set
  refine spec_bind (get_got T hroom hq (hw _ hop)) ?_
  rintro ⟨r, ms1, W1⟩ hg1
  dsimp only at hg1
  simp only [uncurry]
  -- an error of a step
  have fail : ∀ {h : eval.query.table.Halt} {N : Place → Prop} {X : Set Key}
      {ms' : eval.query.machine.Musts} {W' : eval.query.world.World} {heap' : eval.heap.Heap},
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
  have T1 : St Z nodes c dp S ms1 W1 heap ps1 := ⟨⟨⟨w, hSt, hc, hW, hC, hsz⟩, hwf⟩, hM⟩
  refine spec_bind (record_sz hSt hc hrep hδ hZ hW hC hwf hsz hq ((WState.good hC hc _).mpr hop.good)
    fun z h => ?_) ?_
  · obtain ⟨R, hG⟩ := hsz z h
    exact needs_made hSt.fam R.table (by rw [hSt.ctx]) (hG _ (hm z h)) .operand
  rintro ⟨r, W2, heap2⟩ hr
  dsimp only at hr
  simp only [uncurry]
  cases r with
  | Err s =>
    simp only [spec_ok]
    exact hr
  | Ok rc =>
  obtain ⟨w2, ps2, a, hSt2, hN2, hW2, hC2, hst2, hd, hrc, hex, -, hsz2⟩ := hr
  have hc2 := hN2.2.1 hc
  have T2 : St Z nodes c dp S ms1 W2 heap2 ps2 :=
    ⟨⟨⟨w2, hSt2, hc2, hW2, hC2, hsz2⟩, hst2.wf⟩, hM.world hst2.heap hst2.places hW2.table.2.1⟩
  have hs2 : Stp nodes ms W heap ps ms1 W2 heap2 ps2 := hs1.trans ⟨hst2, .refl _⟩
  simp only []
  refine spec_bind (insts_of_spec hrc.1) ?_
  intro js hjs
  have hR : ∀ J, J ∈ a.rep.parts.insts ↔ Rc c ⟨Φ, x⟩ J := fun J =>
    (hex.insts J).symm.trans (done_insts hSt2 hc2 hC2 hd J)
  have hneeds : ∀ σ, Needs c (Rc c) ⟨Φ, .project x ln ds ty⟩ σ → NG c dp ⟨Φ, .project x ln ds ty⟩ σ := by
    intro σ hn
    obtain ⟨O, E, rfl, -⟩ := id hC2 hc2
    refine needs_ng hSt2.fam hg hs (fun Φ' e' l' ds' ty' j h hj => ?_) hn
    cases h
    exact (done_insts hSt2 hc2 hC2 hd j).mpr hj
  refine spec_bind (member_places_spec T2.world (js := alloc.vec.Vec.deref js)
    (by simpa [alloc.vec.Vec.deref] using hjs) hl) ?_
  rintro ⟨r, heap3⟩ hr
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
  have hmem' : ∀ σ, σ ∈ ρs ↔ ∃ J, Rc c ⟨Φ, x⟩ J ∧ MemberAt c.prog ln J σ := fun σ => by
    rw [hmem σ]
    exact exists_congr fun J => and_congr_left fun _ => hR J
  have hmn : ∀ σ ∈ ρs, Needs c (Rc c) ⟨Φ, .project x ln ds ty⟩ σ := fun σ h => by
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
  rintro ⟨r, ms4, W4⟩ hr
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
    rintro ⟨r, ms5, W5⟩ hg5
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
    rw [hs4'.musts.mode] at hk2
    refine spec_bind (tracked_union (Tracks.mono (heapExtends_trans hst2.heap hext3) hk1) hk2 hroom3) ?_
    intro k3 hk3
    rw [spec_ok]
    have hs14 : Stp nodes ms1 W1 heap ps1 ms4 W4 heap3 ps4 :=
      (Stp.trans ⟨hst2, .refl _⟩ (T2.grow hext3 hwf3 hsm3).2).trans hs4
    refine ⟨ps5, T5, hs4'.trans hs5, ?_, fun σ hn => ⟨hneeds σ hn, Or.inl ?_⟩, hroom3, hwanted⟩
    · have : formSet c (Rc c) S Φ (.project x ln ds ty) = S ⟨Φ, x⟩ ∪ Meet S ρs := by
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
      show Tracks ms.collect_keys heap3 k3 (formSet c (Rc c) S Φ (.project x ln ds ty))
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

/-- **`Musts::form_set`**: the rule of the form of a place. -/
theorem form_set_spec (hrep : (bare c).Fits) (hδ : (bare c).δ = δRust)
    (hZ : SzEnv Z nodes c dp)
    (T : St Z nodes c dp S ms W heap ps) (hroom : heap.cells.val.length ≤ heapRoom)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hg : Gd c dp π) (hm : InG Z π)
    (hs : Sorted π.frame) (hw : ∀ σ, NG c dp π σ → Wait ms ps σ → AtRow σ)
    {wanted : alloc.vec.Vec eval.outcome.Place} (hwanted : wanted.val = []) :
    eval.query.machine.Musts.form_set ms W heap p wanted ⦃ FPost Z nodes c dp S ms W heap ps π ⦄ := by
  have hbig := usize_big
  have hroom2 : 2 * heap.cells.val.length + 2 ≤ Usize.max := by omega
  have hwe := T.world.exprs
  have hwfh := T.world.wf
  have hca := T.world.env.agree
  obtain ⟨Φ, x⟩ := π
  obtain ⟨hΦ, hx⟩ := hp
  dsimp only at hΦ hx hs
  unfold eval.query.machine.Musts.form_set
  refine spec_bind (gv_frame_instance hΦ) ?_
  intro inst hinst
  obtain ⟨n, hn⟩ : ∃ n, nodes[p.expr.val]? = some n := by
    cases hx <;> exact ⟨_, by assumption⟩
  rw [vec_index_ok (by rw [T.world.nodesEq]; exact hn), bind_ok]
  have hNG : (∀ e l ds ty, x ≠ .project e l ds ty) → ∀ σ, Needs c (Rc c) ⟨Φ, x⟩ σ → NG c dp ⟨Φ, x⟩ σ :=
    fun h σ hn => ng_of T.world hg hs hn fun _ _ _ _ _ he => by cases he; exact absurd rfl (h _ _ _ _)
  cases hx with
  | boolean h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | number h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | text h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | self h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | apply h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | unit h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | prim h | isVeto h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | range h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | lower h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | upper h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | member h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | list h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | append h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | map h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | filter h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | sort h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | find h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | any h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | all h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | sum h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | product h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | top h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | first h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | last h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | unique h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | index h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | lookup h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | sizeOf h =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact fpost_none T hroom2 hwanted rfl (hNG (by simp)) fun σ h => by
      cases h with | strict hp => exact ⟨_, hp, rfl⟩
  | @givenNone _ u l h hl =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    refine spec_bind (gv_instance_argument hinst u) ?_
    intro o ho
    cases o with
    | some t =>
      obtain ⟨τ, hτ, ht⟩ := ho
      rw [hl.1] at hτ
      refine fpost_pending T hroom2 hwanted (by simp) hw (hNG (by simp)) ht (fun e' Φ' h => ?_) fun v h => ?_
      · subst h
        refine ⟨by simp [formSet, hτ], fun σ => ⟨fun h => ?_, fun h => h ▸ .bound hτ⟩⟩
        cases h with
        | bound hb => rw [hτ] at hb; cases hb; rfl
        | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
      · subst h
        refine ⟨by simp [formSet, hτ], fun σ h => ?_⟩
        cases h with
        | bound hb => rw [hτ] at hb; cases hb
        | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
    | none =>
      rw [hl.1] at ho
      have hno : ∀ σ, ¬ Needs c (Rc c) ⟨Φ, .given l none⟩ σ := fun σ h => by
        cases h with
        | bound hb => rw [ho] at hb; cases hb
        | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
      refine spec_bind (gv_instance_path hinst) ?_
      intro path hpath
      by_cases hc : ms.collect_keys = true
      case neg =>
        simp only [hc]
        refine spec_bind (ks_none_spec heap) ?_
        intro ks hk
        rw [spec_ok]
        refine ⟨ps, T, T.refl, ?_, fun σ h => absurd h (hno σ), hroom2, hwanted⟩
        have hf : (formSet c (Rc c) S Φ (.given l none)).Finite := by
          by_cases hz : Segment.position 0 ∈ Φ.instance.path <;> simp [formSet, ho, hz]
        exact ⟨.inr hf, by simpa [storedKeys, hc, finite_ne hf] using hk⟩
      rw [ite_eq_left hc]
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      refine spec_bind (facts_spec T.world path hpath) ?_
      rintro ⟨pf, W1⟩ ⟨hf, hW1, hst1⟩
      dsimp only at hf hW1 hst1
      simp only [uncurry]
      have T1 : St Z nodes c dp S ms W1 heap ps := ⟨hW1, T.musts⟩
      have hs1 : Stp nodes ms W heap ps ms W1 heap ps := ⟨hst1, .refl _⟩
      by_cases hz : Segment.position 0 ∈ Φ.instance.path
      · rw [hf.zero.mpr hz]
        simp only [↓reduceIte]
        refine spec_bind (tracked_none ms.collect_keys heap) ?_
        intro ks hk
        rw [spec_ok]
        exact ⟨ps, T1, hs1, by simpa [formSet, ho, hz] using hk, fun σ h => absurd h (hno σ), hroom2, hwanted⟩
      · have hz' : pf.zero = false := by
          cases h : pf.zero with
          | false => rfl
          | true => exact absurd (hf.zero.mp h) hz
        rw [hz']
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine spec_bind idSet_new_spec ?_
        intro s hsr
        refine spec_bind (Apply.path_push_grew (Machine.gvInternAt_of hwe) (s := .Label u)
          (g := .label l) hwfh (by omega) hpath hl) ?_
        rintro ⟨i, heap1⟩ ⟨⟨hext, hwf1, hlen1, hsm1⟩, hi⟩
        dsimp only at hext hwf1 hlen1 hsm1 hi
        simp only [uncurry]
        refine spec_bind (idSet_insert_spec hsr i (by simp; omega)) ?_
        rintro ⟨bb, s1⟩ ⟨-, hsr1⟩
        simp only [List.not_mem_nil, ↓reduceIte, List.nil_append] at hsr1
        simp only [uncurry, spec_ok]
        obtain ⟨T2, hs2⟩ := T1.grow hext hwf1 (hsm1 T.world.small)
        refine ⟨ps, T2, hs1.trans hs2, ?_, fun σ h => absurd h (hno σ), by dsimp only; omega, hwanted⟩
        have hS : formSet c (Rc c) S Φ (.given l none) = {Φ.keyOf l} := by simp [formSet, ho, hz]
        show Tracks ms.collect_keys heap1 _ (formSet c (Rc c) S Φ (.given l none))
        rw [hS]
        refine ⟨.inr (Set.finite_singleton _), ?_⟩
        simp only [storedKeys, hc, ↓reduceIte]
        refine ⟨[i.val], hsr1, fun j hj => ⟨_, (List.mem_singleton.mp hj).symm ▸ hi⟩, fun k => ?_⟩
        simp only [Set.mem_singleton_iff, List.mem_singleton, exists_eq_left]
        exact ⟨fun h => h ▸ hi, fun h => given_pathRep_functional h hi⟩
  | @givenSome _ u j l e h hl he =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    refine spec_bind (gv_instance_argument hinst u) ?_
    intro o ho
    cases o with
    | some t =>
      obtain ⟨τ, hτ, ht⟩ := ho
      rw [hl.1] at hτ
      refine fpost_pending T hroom2 hwanted (by simp) hw (hNG (by simp)) ht (fun e' Φ' h => ?_) fun v h => ?_
      · subst h
        refine ⟨by simp [formSet, hτ], fun σ => ⟨fun h => ?_, fun h => h ▸ .bound hτ⟩⟩
        cases h with
        | bound hb => rw [hτ] at hb; cases hb; rfl
        | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
      · subst h
        refine ⟨by simp [formSet, hτ], fun σ h => ?_⟩
        cases h with
        | bound hb => rw [hτ] at hb; cases hb
        | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
    | none =>
      rw [hl.1] at ho
      have hno : ∀ σ, ¬ Needs c (Rc c) ⟨Φ, .given l (some e)⟩ σ := fun σ h => by
        cases h with
        | bound hb => rw [ho] at hb; cases hb
        | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
      refine spec_bind (gv_instance_path hinst) ?_
      intro path hpath
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, ite_self]
      exact fpost_none T hroom2 hwanted (by simp [formSet, ho]) (hNG (by simp)) fun σ h => absurd h (hno σ)
  | @«name» _ u l h hl =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    refine spec_bind (gv_instance_definition hinst) ?_
    intro d hd
    refine spec_bind (given_member hca.prog hca.tables d u) ?_
    intro o ho
    rw [hd.1, hl.1] at ho
    have hno : (∀ D m, c.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m → False) →
        ∀ σ, ¬ Needs c (Rc c) ⟨Φ, .name l⟩ σ := fun hc σ h => by
      cases h with
      | «name» hD hm => exact hc _ _ hD hm
      | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
    cases hD : c.prog.definitions[Φ.instance.definition]? with
    | none =>
      rw [show (bare c).prog.definitions[Φ.instance.definition]? = _ from hD] at ho
      dsimp only at ho
      subst ho
      exact fpost_none T hroom2 hwanted (by simp [formSet, hD]) (hNG (by simp)) fun σ h =>
        absurd h (hno (fun D m h _ => by rw [hD] at h; cases h) σ)
    | some D =>
    rw [show (bare c).prog.definitions[Φ.instance.definition]? = _ from hD] at ho
    dsimp only at ho
    cases hm : D.member l with
    | none =>
      rw [hm] at ho
      dsimp only at ho
      subst ho
      exact fpost_none T hroom2 hwanted (by simp [formSet, hD, hm]) (hNG (by simp)) fun σ h =>
        absurd h (hno (fun D' m h h' => by rw [hD] at h; cases h; rw [hm] at h'; cases h') σ)
    | some m =>
    rw [hm] at ho
    obtain ⟨mr, rfl, hmr⟩ := ho
    simp only []
    refine spec_bind (Machine.member_place_spec (Machine.gvInternAt_of hwe) hwfh (by omega)
      T.world.small hinst hl (by rw [← T.world.nodesEq]; exact hmr.2.2.2.1)) ?_
    rintro ⟨q, heap1⟩ ⟨hext, hlen1, hwf1, hsm1, hq⟩
    dsimp only at hext hlen1 hwf1 hsm1 hq
    simp only [uncurry]
    obtain ⟨T1, hs1⟩ := T.grow hext hwf1 hsm1
    have hneed : Needs c (Rc c) ⟨Φ, .name l⟩ ⟨Φ.instance.frame l, m.expr⟩ := .name hD hm
    refine spec_bind (get_got T1 (by omega) hq fun h => hw _ (hNG (by simp) _ hneed)
      ((hs1.wait T _).mp h)) ?_
    rintro ⟨r, ms1, W1⟩ hg1
    simp only [uncurry, spec_ok]
    refine fpost_got (by simp) (hg1.after T hs1) hwanted (by omega) (by simp [formSet, hD, hm]) (hNG (by simp))
      (fun σ h => h ▸ hneed) fun σ h => Or.inl ?_
    cases h with
    | «name» hD' hm' =>
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      rfl
    | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
  | @binder _ u k h hk =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    have hpl : Φ.positions.length = Φ.binders.length := by
      simp [Frame.positions, Frame.binders]
    refine spec_bind (Apply.frame_positions_spec hwfh (by omega) hΦ) ?_
    intro positions hpos
    have hpl' : positions.val.length = Φ.positions.length := hpos.length_eq
    by_cases hbk : k < Φ.binders.length
    · obtain ⟨t, ht, τ, hτ, htr⟩ := s1_frame_binder_some heap hwfh hΦ u (by rw [hk.1]; exact hbk)
      rw [ht, bind_ok]
      rw [hk.1] at hτ
      have hlt : u < alloc.vec.Vec.len positions := by
        have : u.val < positions.val.length := by rw [hk.1]; omega
        scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨i2, pk, hi2, hpk, hi2r⟩ := Lemma.Link.ga_f2_get hpos (i := u.val) (by rw [hk.1]; omega)
      rw [hk.1] at hi2 hpk
      rw [show (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) positions u) =
        ok i2 from vec_index_ok (by rw [hk.1]; exact hi2), bind_ok]
      by_cases hz : pk = 0
      · have hi2z : (i2 != 0#usize) = false := by
          have : i2.val = 0 := by rw [hi2r.1, hz]
          simp
          scalar_tac
        rw [hi2z]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine fpost_none T hroom2 hwanted ?_ (hNG (by simp)) fun σ h => ?_
        · cases τ with
          | ready v' => simp [formSet, hτ]
          | pending y Φ' => simp [formSet, hτ, hpk, hz]
        · cases h with
          | binder _ hj => exact absurd (by rw [hpk, hz]) hj
          | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
      · have hi2z : (i2 != 0#usize) = true := by
          have : i2.val ≠ 0 := by rw [hi2r.1]; exact hz
          simp [bne_iff_ne, ne_eq]
          intro h0
          apply this
          rw [h0]
        rw [hi2z]
        simp only [↓reduceIte]
        have hp0 : Φ.positions[k]? ≠ some 0 := by rw [hpk]; simpa using hz
        refine fpost_pending T hroom2 hwanted (by simp) hw (hNG (by simp)) htr (fun e' Φ' h => ?_) fun v h => ?_
        · subst h
          refine ⟨by simp [formSet, hτ, hp0], fun σ => ⟨fun h => ?_, fun h => h ▸ .binder hτ hp0⟩⟩
          cases h with
          | binder hb _ => rw [hτ] at hb; cases hb; rfl
          | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
        · subst h
          refine ⟨by simp [formSet, hτ], fun σ h => ?_⟩
          cases h with
          | binder hb _ => rw [hτ] at hb; cases hb
          | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
    · have hnone : Φ.binders[k]? = none := List.getElem?_eq_none (by omega)
      rw [s1_frame_binder_none heap hwfh hΦ u (by rw [hk.1]; exact hnone), bind_ok]
      refine fpost_none T hroom2 hwanted (by simp [formSet, hnone]) (hNG (by simp)) fun σ h => ?_
      cases h with
      | binder hb _ => rw [hnone] at hb; cases hb
      | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
  | project h he hl hds hty =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    exact project_set_spec hrep hδ hZ T hroom2 hΦ he hl hg hm hs hw hwanted
  | @and _ v es h he =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    have hlen : v.val.length = es.length := by
      have := he.length_eq
      simpa [ids] using this
    dsimp only
    rw [show alloc.vec.Vec.is_empty v = ok (decide (v.length = 0)) from rfl, bind_ok]
    by_cases hv : v.val = []
    · have hes : es = [] := by
        rw [hv] at hlen
        exact List.eq_nil_of_length_eq_zero hlen.symm
      have hb : decide (v.length = 0) = true := by simp [alloc.vec.Vec.length, hv]
      rw [hb]
      simp only [↓reduceIte]
      refine fpost_none T hroom2 hwanted (by simp [formSet, hes]) (hNG (by simp)) fun σ h => ?_
      cases h with
      | and hp => rw [hes] at hp; simp at hp
      | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
    · have hes : es ≠ [] := by
        intro h0
        rw [h0, List.length_nil] at hlen
        exact hv (List.eq_nil_of_length_eq_zero hlen)
      have hb : decide (v.length = 0) = false := by simp [alloc.vec.Vec.length, hv]
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine spec_bind (places_of_rep p.frame Φ (alloc.vec.Vec.deref v) es hΦ
        (by simpa [ids, alloc.vec.Vec.deref] using he)) ?_
      intro qs hqs
      have hneed : ∀ σ ∈ Parts Φ es, Needs c (Rc c) ⟨Φ, .and es⟩ σ := fun σ h => by
        obtain ⟨q, hq, rfl⟩ := mem_parts.mp h
        exact .and hq
      refine spec_bind (inter_of_spec T hroom2 (qs := alloc.vec.Vec.deref qs) (σs := Parts Φ es)
        (by rw [show (alloc.vec.Vec.deref qs).val = qs.val by simp [alloc.vec.Vec.deref]]; exact hqs)
        fun σ h => hw σ (hNG (by simp) σ (hneed σ h))) ?_
      rintro ⟨r, ms1, W1⟩ hg1
      simp only [uncurry, spec_ok]
      refine fpost_got (by simp) hg1 hwanted hroom2 ?_ (hNG (by simp)) hneed fun σ h => Or.inl ?_
      · ext k
        simp only [formSet, hes, Meet, mem_parts, Set.mem_ofPred_eq]
        exact ⟨fun h σ ⟨x, hx, e⟩ => e ▸ h x hx, fun h x hx => h _ ⟨x, hx, rfl⟩⟩
      · cases h with
        | and hp => exact mem_parts.mpr ⟨_, hp, rfl⟩
        | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
  | @or _ v es h he =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    have hlen : v.val.length = es.length := by
      have := he.length_eq
      simpa [ids] using this
    dsimp only
    rw [show alloc.vec.Vec.is_empty v = ok (decide (v.length = 0)) from rfl, bind_ok]
    by_cases hv : v.val = []
    · have hes : es = [] := by
        rw [hv] at hlen
        exact List.eq_nil_of_length_eq_zero hlen.symm
      have hb : decide (v.length = 0) = true := by simp [alloc.vec.Vec.length, hv]
      rw [hb]
      simp only [↓reduceIte]
      refine fpost_none T hroom2 hwanted (by simp [formSet, hes]) (hNG (by simp)) fun σ h => ?_
      cases h with
      | or hp => rw [hes] at hp; simp at hp
      | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
    · have hes : es ≠ [] := by
        intro h0
        rw [h0, List.length_nil] at hlen
        exact hv (List.eq_nil_of_length_eq_zero hlen)
      have hb : decide (v.length = 0) = false := by simp [alloc.vec.Vec.length, hv]
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine spec_bind (places_of_rep p.frame Φ (alloc.vec.Vec.deref v) es hΦ
        (by simpa [ids, alloc.vec.Vec.deref] using he)) ?_
      intro qs hqs
      have hneed : ∀ σ ∈ Parts Φ es, Needs c (Rc c) ⟨Φ, .or es⟩ σ := fun σ h => by
        obtain ⟨q, hq, rfl⟩ := mem_parts.mp h
        exact .or hq
      refine spec_bind (inter_of_spec T hroom2 (qs := alloc.vec.Vec.deref qs) (σs := Parts Φ es)
        (by rw [show (alloc.vec.Vec.deref qs).val = qs.val by simp [alloc.vec.Vec.deref]]; exact hqs)
        fun σ h => hw σ (hNG (by simp) σ (hneed σ h))) ?_
      rintro ⟨r, ms1, W1⟩ hg1
      simp only [uncurry, spec_ok]
      refine fpost_got (by simp) hg1 hwanted hroom2 ?_ (hNG (by simp)) hneed fun σ h => Or.inl ?_
      · ext k
        simp only [formSet, hes, Meet, mem_parts, Set.mem_ofPred_eq]
        exact ⟨fun h σ ⟨x, hx, e⟩ => e ▸ h x hx, fun h x hx => h _ ⟨x, hx, rfl⟩⟩
      · cases h with
        | or hp => exact mem_parts.mpr ⟨_, hp, rfl⟩
        | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
  | @choose _ d bs t x bl ty h hd hb ht =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    have hneed : ∀ σ, σ = ⟨Φ, x⟩ ∨ InBranch Φ bl σ → Needs c (Rc c) ⟨Φ, .choose x bl ty⟩ σ := fun σ h => by
      rcases h with rfl | ⟨b, hb, rfl | rfl⟩
      · exact .choose (Or.inl rfl)
      · exact .choose (Or.inr ⟨b, hb, Or.inl rfl⟩)
      · exact .choose (Or.inr ⟨b, hb, Or.inr rfl⟩)
    refine spec_bind (choose_set_spec T hroom2 (bs := alloc.vec.Vec.deref bs) hΦ hd
      (by simpa [alloc.vec.Vec.deref] using hb) fun σ h => hw σ (hNG (by simp) σ (hneed σ h))) ?_
    rintro ⟨r, ms1, W1⟩ hg1
    simp only [uncurry, spec_ok]
    refine fpost_got (by simp) hg1 hwanted hroom2 rfl (hNG (by simp)) hneed fun σ h => Or.inl ?_
    cases h with
    | choose hp =>
      rcases hp with rfl | ⟨b, hb, rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨b, hb, Or.inl rfl⟩
      · exact Or.inr ⟨b, hb, Or.inr rfl⟩
    | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp
  | violate h hg' he ht =>
    obtain rfl := Option.some.inj (hn.symm.trans h)
    simp only [spec_ok]
    refine ⟨ps, T, T.refl, Tracks.all, fun σ h => ?_, hroom2, hwanted⟩
    cases h with
    | strict hp => simp [Expr.strictParts, Expr.bodyOp?] at hp

/-- **What `Musts::compute` gives**: the set of the rule of the place, every place needed having a set
that may be read; or a place needed with no set yet, and in `wanted` only such places. -/
def CPost (Z : Option Sizes) (nodes : List ir.program.Node) (c : Ctx) (dp : Nat) (S : Place → Set Key)
    (ms : eval.query.machine.Musts) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (π : Place)
    (r : core.result.Result eval.query.machine.KeySet eval.query.table.Halt ×
      eval.query.machine.Musts × eval.query.world.World × eval.heap.Heap ×
      alloc.vec.Vec eval.outcome.Place) : Prop :=
  match r.1 with
  | .Ok ks => ∃ ps', St Z nodes c dp S r.2.1 r.2.2.1 r.2.2.2.1 ps' ∧
      Stp nodes ms W heap ps r.2.1 r.2.2.1 r.2.2.2.1 ps' ∧
      Tracks ms.collect_keys r.2.2.2.1 ks (rule c (Rc c) S π) ∧
      ∀ σ, Needs c (Rc c) π σ → NG c dp π σ ∧ Avail r.2.1 ps' σ
  | .Err (.Need q) => ∃ ps', St Z nodes c dp S r.2.1 r.2.2.1 r.2.2.2.1 ps' ∧
      Stp nodes ms W heap ps r.2.1 r.2.2.1 r.2.2.2.1 ps' ∧
      Lacks nodes ms ps (Nd c dp r.2.2.1 ps' π) r.2.2.2.1 q ∧
      ∀ q' ∈ r.2.2.2.2.val, Lacks nodes ms ps (Nd c dp r.2.2.1 ps' π) r.2.2.2.1 q'
  | .Err (.Stop s) => s = .Index

/-- **`Musts::compute`**: the rule of a place. -/
theorem compute_spec (hrep : (bare c).Fits) (hδ : (bare c).δ = δRust)
    (hZ : SzEnv Z nodes c dp)
    (T : St Z nodes c dp S ms W heap ps) (hroom : heap.cells.val.length ≤ heapRoom)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hg : Gd c dp π) (hm : InG Z π)
    (hs : Sorted π.frame) (hw : ∀ σ, NG c dp π σ → Wait ms ps σ → AtRow σ)
    {wanted : alloc.vec.Vec eval.outcome.Place} (hwanted : wanted.val = []) :
    eval.query.machine.Musts.compute ms W heap p wanted ⦃ CPost Z nodes c dp S ms W heap ps π ⦄ := by
  unfold eval.query.machine.Musts.compute
  refine spec_bind (form_set_spec hrep hδ hZ T hroom hp hg hm hs hw hwanted) ?_
  rintro ⟨r, ms1, W1, heap1, wanted1⟩ hr
  simp only [uncurry]
  cases r with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    cases h <;> exact hr
  | Ok k1 =>
  obtain ⟨ps1, T1, hs1, hk1, hneed, hroom1, hwanted1⟩ := hr
  dsimp only at T1 hs1 hk1 hneed hroom1 hwanted1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hp1 := heapExtends_place hs1.world.heap hp
  obtain ⟨Φ, x⟩ := π
  obtain ⟨hΦ, hx⟩ := hp1
  dsimp only at hΦ hx
  obtain ⟨n, hn⟩ : ∃ n, nodes[p.expr.val]? = some n := by
    cases hx <;> exact ⟨_, by assumption⟩
  rw [vec_index_ok (by rw [T.world.nodesEq]; exact hn), bind_ok]
  refine spec_bind (strict_parts_spec n (by
    rw [(strictIds_rep hx hn).length_eq]
    have h1 := QueryTop.strictParts_le_parts x
    have h2 : x.parts.length ≤ partRoom := QueryTop.goodParts (w := base c dp) (π := ⟨Φ, x⟩) hrep.1 hg
    have := usize_big
    have := partRoom_eq
    omega)) ?_
  intro parts hparts
  refine spec_bind (places_of_rep p.frame Φ (alloc.vec.Vec.deref parts) x.strictParts hΦ
    (by rw [show (alloc.vec.Vec.deref parts).val = parts.val by simp [alloc.vec.Vec.deref], hparts]
        exact strictIds_rep hx hn)) ?_
  intro qs hqs
  have hst : ∀ σ ∈ Parts Φ x.strictParts, Needs c (Rc c) ⟨Φ, x⟩ σ := fun σ h => by
    obtain ⟨q, hq, rfl⟩ := mem_parts.mp h
    exact .strict hq
  refine spec_bind (union_of_spec T1 hroom1 (qs := alloc.vec.Vec.deref qs) (σs := Parts Φ x.strictParts)
    (by rw [show (alloc.vec.Vec.deref qs).val = qs.val by simp [alloc.vec.Vec.deref]]; exact hqs) fun σ h h' => hw σ (hneed σ (hst σ h)).1
      ((hs1.wait T σ).mp h')) ?_
  rintro ⟨r, ms2, W2⟩ hg2
  dsimp only at hg2
  simp only [uncurry]
  cases r with
  | Err h =>
    simp only [bind_ok, from_halt, spec_ok]
    cases h with
    | Stop s => exact hg2
    | Need q =>
      obtain ⟨ps2, T2, hs2, σ, h1, h2, h3⟩ := hg2
      exact ⟨ps2, T2, hs1.trans hs2, ⟨σ, ⟨(hneed σ (hst σ h1)).1, by
        obtain ⟨q, hq, rfl⟩ := mem_parts.mp h1
        exact .strict hq⟩, h2, h3.back T hs1⟩, fun q' hq => by
        dsimp only at hq
        rw [hwanted1] at hq
        simp at hq⟩
  | Ok k2 =>
  obtain ⟨ps2, T2, hs2, hk2, hav2⟩ := hg2
  simp only [bind_ok]
  rw [hs1.musts.mode] at hk2
  refine spec_bind (tracked_union hk1 hk2 hroom1) ?_
  intro k3 hk3
  rw [spec_ok]
  refine ⟨ps2, T2, hs1.trans hs2, ?_, fun σ hn => ?_⟩
  · have : rule c (Rc c) S ⟨Φ, x⟩ = formSet c (Rc c) S Φ x ∪ Join S (Parts Φ x.strictParts) := by
      unfold rule
      congr 1
      ext k
      simp [Join, mem_parts]
    show Tracks ms.collect_keys heap1 k3 (rule c (Rc c) S ⟨Φ, x⟩)
    rw [this]
    exact hk3
  · obtain ⟨h1, h2⟩ := hneed σ hn
    refine ⟨h1, ?_⟩
    rcases h2 with h2 | ⟨q, hq, rfl⟩
    · exact h2.step T1 hs2
    · exact hav2 _ (mem_parts.mpr ⟨q, hq, rfl⟩)

end Lemma.Link.MustLoop
