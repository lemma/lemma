module
public import Proofs.Query.DirectWorld

public import Proofs.Query.WorldRounds
public import Proofs.Query.RequiredNeeds
public import Proofs.Query.RustRequiredSet
public import Proofs.Query.RequiredImage
public import Proofs.Query.WorldSupplies
public import Proofs.Query.SizeEnsure
public import Proofs.QueryCutRounds

/-! **The state of `required`** (`machine.rs`, `Requireds`): the world of the requests that a plan may accept,
with nothing under way (`WState`), and the sets and flags that `required` holds by the ids of the places
(`MState`). `Requireds::get` gives the set of a place that has one, or that is under way and below a row that
a request may yet give; else it asks for the place (`get_spec`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.RequiredLoop

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
open Lemma.Ir.RequiredRule Lemma.Ir.Possible
open Lemma.Link.QueryRequired (KSet kSet_mono ks_copy_spec ks_union_spec ks_inter_spec ks_none_spec)
open Lemma.Link.WorldId (from_err world_id_core getElem?_rep_false)

/-- The context of `c` with the request that supplies nothing. -/
abbrev bare (c : Ctx) : Ctx := { c with req := fun _ => none }

/-- Viability uses the current request. The public mandatory-key computation
starts in the empty request with an accepting depth. -/
abbrev requestContext (c : Ctx) (dp : Option Nat) : Ctx :=
  { c with req := if dp.isSome then fun _ => none else c.req }

/-- The initial world of the chosen solver. -/
noncomputable abbrev base (c : Ctx) (dp : Option Nat) : Late.World :=
  match dp with
  | none => wide c
  | some n => Late.round c n (fun _ _ => False) fun _ _ => False

/-- A good place of the rounds. -/
abbrev Gd (c : Ctx) (dp : Option Nat) (π : Place) : Prop := Late.GoodP (base c dp) c.ann π

/-! ## The sizes of the world -/

/-- What the sizes of the world are counted with: the caps of the records, the context, the frames that
the query starts with, the world that bounds the rounds, and places that are known to be made. -/
structure Sizes where
  C : Size.Caps
  ctx : eval.context.Ctx
  S : Start
  w₀ : World
  G : Place → Prop

/-- What the sizes need of the world of the Rust, when they are counted: the world between two calls, in
which the places of `G` are made. -/
def Sz (Z : Option Sizes) (nodes : List ir.program.Node) (c : Ctx) (dp : Option Nat) (w : Late.World)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) : Prop :=
  ∀ z, Z = some z → Size.Rested z.C z.ctx nodes (requestContext c dp) w z.w₀ z.S W heap ps ∧
    ∀ σ, z.G σ → Late.MadeP w c.ann z.S σ

/-- The place is known to be made, when the sizes are counted. -/
def InG (Z : Option Sizes) (π : Place) : Prop := ∀ z, Z = some z → z.G π

/-- What bounds the sizes: at most `P` places are made, and a call of `World::ensure` adds at most
`b`. -/
structure CutEnv (nodes : List ir.program.Node) (c : Ctx) (dp : Option Nat) (z : Sizes) (P b : Nat) : Prop where
  places : ∀ {w : Late.World} {D : Place → Prop}, Stage (requestContext c dp) w → (w.cut ↔ dp.isSome = true) → Calm (requestContext c dp) (dp.getD 0) w D →
    Late.MadeTable w c.ann z.S → ∀ {gs : List Place}, gs.Nodup →
    (∀ ρ ∈ gs, Late.MadeP w c.ann z.S ρ) → gs.length ≤ P
  one : 1 ≤ b
  ensure : ∀ {w : Late.World} {wd : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {pi : eval.outcome.Place} {π : Place}, Stage (requestContext c dp) w → (w.cut ↔ dp.isSome = true) → Calm (requestContext c dp) (dp.getD 0) w (Done wd ps) →
    Size.Rested z.C z.ctx nodes (requestContext c dp) w z.w₀ z.S wd heap ps → PlaceRep nodes heap pi π →
    Late.MadeP w c.ann z.S π →
    Post (eval.query.world.World.ensure wd heap pi) fun r =>
      (Size.OnErr r.1 (Size.Full (Size.held wd heap + b)) ∧ Size.Fit z.C z.ctx wd heap b r.2.1 r.2.2) ∧
        ∀ id, r.1 = .Ok id → ∃ w' ps', Stage (requestContext c dp) w' ∧ Next w w' ∧
          Size.Rested z.C z.ctx nodes (requestContext c dp) w' z.w₀ z.S r.2.1 r.2.2 ps' ∧
          Calm (requestContext c dp) (dp.getD 0) w' (Done r.2.1 ps') ∧ HStep nodes wd heap ps r.2.1 r.2.2 ps' ∧
          ps'[id.val]? = some π ∧ r.2.1.finished.val[id.val]? = some true ∧
          ∀ σ, Late.MadeP w c.ann z.S σ → Late.MadeP w' c.ann z.S σ

/-- The bounds of the sizes, when they are counted. -/
def SzEnv (Z : Option Sizes) (nodes : List ir.program.Node) (c : Ctx) (dp : Option Nat) : Prop :=
  ∀ z, Z = some z → ∃ P b, CutEnv nodes c dp z P b

/-- A total claim and a partial one. -/
theorem spec_post {α : Type} {x : Result α} {P Q : α → Prop} (h : x ⦃ P ⦄) (h' : Post x Q) :
    x ⦃ fun a => P a ∧ Q a ⦄ := by
  obtain ⟨a, rfl, ha⟩ := spec_imp_exists h
  exact (spec_ok _).mpr ⟨ha, post_ok.mp h'⟩

variable {Z : Option Sizes} {nodes : List ir.program.Node} {c : Ctx} {dp : Option Nat}

theorem Sz.none {w : Late.World} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} :
    Sz none nodes c dp w W heap ps := fun _ h => by cases h

theorem SzEnv.none : SzEnv none nodes c dp := fun _ h => by cases h

theorem InG.none {π : Place} : InG none π := fun _ h => by cases h

/-- The sizes with more places that are known to be made. -/
def Sizes.add (z : Sizes) (N : Place → Prop) : Sizes := { z with G := fun σ => z.G σ ∨ N σ }

/-- More places are known to be made, when the sizes are counted. -/
def more (Z : Option Sizes) (N : Place → Prop) : Option Sizes := Z.map (·.add N)

theorem more_none (Z : Option Sizes) : more Z (fun _ => False) = Z := by
  cases Z with
  | none => rfl
  | some z => simp [more, Sizes.add]

theorem more_more (Z : Option Sizes) (N N' : Place → Prop) :
    more (more Z N) N' = more Z fun σ => N σ ∨ N' σ := by
  cases Z with
  | none => rfl
  | some z => simp [more, Sizes.add, or_assoc]

theorem InG.more {π : Place} (h : InG Z π) (N : Place → Prop) : InG (more Z N) π := fun z hz => by
  obtain ⟨z, rfl, rfl⟩ := Option.map_eq_some_iff.mp hz
  exact Or.inl (h z rfl)

theorem InG.new {π : Place} {N : Place → Prop} (h : N π) : InG (RequiredLoop.more Z N) π := fun z hz => by
  obtain ⟨z, rfl, rfl⟩ := Option.map_eq_some_iff.mp hz
  exact Or.inr h

theorem SzEnv.more (h : SzEnv Z nodes c dp) (N : Place → Prop) : SzEnv (RequiredLoop.more Z N) nodes c dp :=
  fun z hz => by
    obtain ⟨z, rfl, rfl⟩ := Option.map_eq_some_iff.mp hz
    obtain ⟨P, b, E⟩ := h z rfl
    exact ⟨P, b, E.places, E.one, E.ensure⟩

/-- The sizes of a world whose places `World::id` gives. -/
theorem Sz.id {w : Late.World} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (h : Sz Z nodes c dp w W heap ps) (p : eval.outcome.Place) :
    Post (eval.query.world.World.id W p) fun r => ∀ ps', WorldRep nodes (requestContext c dp) w r.2 heap ps' →
      Done r.2 ps' = Done W ps → Sz Z nodes c dp w r.2 heap ps' := by
  refine post_iff.mpr fun r e ps' hW hd z hz => ?_
  obtain ⟨R, hG⟩ := h z hz
  have h1 := ((Size.eval_query_world_World_id R.held p).out e).2
  have h2 := (Size.id_recs Size.elemsOk_empty ⟨by rw [R.rep.table.2.2.1, R.rep.table.1.length_eq], R.elems⟩ p).out e
  refine ⟨⟨hW, R.wf, fun i ρ hi hf => ?_, h2.2, h1.caps, R.outs, R.table⟩, hG⟩
  have h : Done r.2 ps' ρ := ⟨i, hi, hf⟩
  rw [hd] at h
  obtain ⟨j, h1, h2⟩ := h
  exact R.made j ρ h1 h2

/-- The sizes of a world in a heap with more cells. -/
theorem Sz.grow {w : Late.World} {W : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps : List Place}
    (h : Sz Z nodes c dp w W heap ps) (he : HeapExtends heap heap') (hwf : WfHeap nodes heap')
    (hsm : CellsSmall heap') : Sz Z nodes c dp w W heap' ps := fun z hz => by
  obtain ⟨R, hG⟩ := h z hz
  exact ⟨⟨WorldMono.worldRep_mono R.rep he hwf hsm, hwf, R.made,
    ⟨R.elems.1, fun i r h1 h2 => (R.elems.2.1 i r h1 h2).mono he, fun r hr => (R.elems.2.2 r hr).mono he⟩,
    R.held.mono he.1, R.outs, R.table⟩, hG⟩

/-- **`World::record`** of a good place, with the sizes when they are counted. -/
theorem record_sz {w : Late.World} (hS : Stage (requestContext c dp) w) (hc : w.cut ↔ dp.isSome = true) (hrep : (requestContext c dp).Fits)
    (hδ : (requestContext c dp).δ = δRust) (hZ : SzEnv Z nodes c dp)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes (requestContext c dp) w W heap ps) (hC : Calm (requestContext c dp) (dp.getD 0) w (Done W ps)) (hwf : WfHeap nodes heap)
    (hz : Sz Z nodes c dp w W heap ps) {p : eval.outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ)
    (hg : Late.GoodP w c.ann ρ) (hm : ∀ z, Z = some z → Late.MadeP w c.ann z.S ρ) :
    eval.query.world.World.record W heap p ⦃ r => match r.1 with
      | .Ok rc => ∃ w' ps' a, Stage (requestContext c dp) w' ∧ Next w w' ∧ WorldRep nodes (requestContext c dp) w' r.2.1 r.2.2 ps' ∧
          Calm (requestContext c dp) (dp.getD 0) w' (Done r.2.1 ps') ∧ HStep nodes W heap ps r.2.1 r.2.2 ps' ∧
          Done r.2.1 ps' ρ ∧
          RecordRep nodes r.2.2 ps' r.2.1.ways rc a ∧ Late.ARec.Rep w' ρ a ∧
          (∀ j ∈ rc.ways.items.val.map (·.val), j < r.2.1.ways.ways.val.length) ∧
          Sz Z nodes c dp w' r.2.1 r.2.2 ps'
      | .Err s => s = .Index ⦄ := by
  cases Z with
  | none =>
    refine spec_mono (record_spec hS hrep hδ hW hC hwf hp hg) ?_
    rintro ⟨r, W1, heap1⟩ hr
    cases r with
    | Err s => exact hr
    | Ok rc =>
      obtain ⟨w', ps', a, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hr
      exact ⟨w', ps', a, h1, h2, h3, h4, h5, h6, h7, h8, h9, .none⟩
  | some z =>
  obtain ⟨P, b, E⟩ := hZ z rfl
  obtain ⟨R, hG⟩ := hz z rfl
  rw [Lemma.Link.WorldEnsure.record_eq]
  refine spec_bind (spec_post (ensure_spec hS hrep hδ hW hC hwf hp hg) (E.ensure hS hc hC R hp (hm z rfl))) ?_
  rintro ⟨r, W1, heap1⟩ ⟨hr, -, hr'⟩
  simp only [uncurry]
  cases r with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WorldId.from_err, spec_ok]
    exact hr
  | Ok id =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨w1, ps1, hS1, hN, R1, hC1, hst, hi, hf, hmono⟩ := hr' id rfl
    dsimp only at R1 hC1 hst hi hf
    have hW1 := R1.rep
    refine spec_bind (placeTable_record_spec hW1.table (List.getElem?_eq_some_iff.mp hi).1) ?_
    intro r1 hr1
    obtain ⟨full,res,a, ha, hex, hwl, hsz⟩ := hW1.records id.val ρ r1 hi hf hr1
    rw [res.material,bind_ok]
    refine spec_bind (record_copy_spec ha hsz) ?_
    rintro r2 ⟨h2, -, hwe⟩
    simp only [spec_ok]
    refine ⟨w1, ps1, a, hS1, hN, hW1, hC1, hst, ⟨id.val, hi, hf⟩, h2, hex, by rw [hwe]; exact hwl, ?_⟩
    intro z' hz'
    cases hz'
    exact ⟨R1, fun σ h => hmono σ (hG σ h)⟩

/-! ## The world -/

/-- **The world of the Rust in `required`**: it stands for the world of a round whose table is settled. -/
structure WState (Z : Option Sizes) (nodes : List ir.program.Node) (c : Ctx) (dp : Option Nat) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) : Prop where
  ex : ∃ w, Stage (requestContext c dp) w ∧ (w.cut ↔ dp.isSome = true) ∧ WorldRep nodes (requestContext c dp) w W heap ps ∧
    Calm (requestContext c dp) (dp.getD 0) w (Done W ps) ∧ Sz Z nodes c dp w W heap ps
  wf : WfHeap nodes heap

theorem WState.good {w : Late.World} (stage : Stage (requestContext c dp) w) {C : Place → Prop} (hC : Calm (requestContext c dp) (dp.getD 0) w C) (hc : w.cut ↔ dp.isSome = true)
    (π : Place) : Late.GoodP w c.ann π ↔ Gd c dp π := by
  cases dp with
  | none =>
    rw [stage.wide (fun cut => by cases hc.mp cut)]
    exact Iff.rfl
  | some n =>
    obtain ⟨O, E, rfl, -⟩ := hC (hc.mpr rfl)
    exact Iff.rfl

variable {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

theorem hstep_refl (hwf : WfHeap nodes heap) : HStep nodes W heap ps W heap ps :=
  ⟨heapExtends_refl _, hwf, rfl, rfl, List.prefix_refl _, List.prefix_refl _, fun _ h => h⟩

/-- **`World::id`**, also for a place that is not good. -/
theorem id_spec (hW : WState Z nodes c dp W heap ps) {p : eval.outcome.Place} {ρ : Place}
    (hp : PlaceRep nodes heap p ρ) :
    eval.query.world.World.id W p ⦃ r => ∃ ps', WState Z nodes c dp r.2 heap ps' ∧
      HStep nodes W heap ps r.2 heap ps' ∧ match r.1 with
      | .Ok id => ps'[id.val]? = some ρ
      | .Err s => s = .Index ⦄ := by
  obtain ⟨⟨w, hS, hc, hW, hC, hz⟩, hwf⟩ := hW
  refine spec_mono (spec_post (world_id_rep hW hwf hp) (hz.id p)) ?_
  rintro ⟨r, W1⟩ ⟨⟨ps1, hW1, hst1, hdone, hr⟩, hz1⟩
  exact ⟨ps1, ⟨⟨w, hS, hc, hW1, by rw [hdone]; exact hC, hz1 ps1 hW1 hdone⟩, hwf⟩, hst1, hr⟩

/-- `World::rule_id`. -/
theorem rule_id_spec (hW : WState Z nodes c dp W heap ps) {p : eval.outcome.Place} {ρ : Place}
    (hp : PlaceRep nodes heap p ρ) :
    eval.query.world.World.rule_id W p ⦃ r => ∃ ps', WState Z nodes c dp r.2 heap ps' ∧
      HStep nodes W heap ps r.2 heap ps' ∧ match r.1 with
      | .Ok id => ps'[id.val]? = some ρ
      | .Err h => h = .Stop .Index ⦄ := by
  rw [Lemma.Link.WorldStorage.rule_eq]
  refine spec_bind (id_spec hW hp) ?_
  rintro ⟨r, W1⟩ ⟨ps1, h1, h2, h3⟩
  simp only [uncurry]
  cases r with
  | Ok id => exact (spec_ok _).mpr ⟨ps1, h1, h2, h3⟩
  | Err s =>
    dsimp only at h3
    subst h3
    exact (spec_ok _).mpr ⟨ps1, h1, h2, rfl⟩

/-- The world in a heap that extends the heap. -/
theorem WState.grow (hW : WState Z nodes c dp W heap ps) {heap' : eval.heap.Heap}
    (hext : HeapExtends heap heap') (hwf : WfHeap nodes heap') (hsm : CellsSmall heap') :
    WState Z nodes c dp W heap' ps ∧ HStep nodes W heap ps W heap' ps := by
  obtain ⟨⟨w, hS, hc, hW, hC, hz⟩, -⟩ := hW
  exact ⟨⟨⟨w, hS, hc, WorldMono.worldRep_mono hW hext hwf hsm, hC, hz.grow hext hwf hsm⟩, hwf⟩,
    hext, hwf, rfl, rfl, List.prefix_refl _, List.prefix_refl _, fun _ h => h⟩

theorem WState.small (hW : WState Z nodes c dp W heap ps) : CellsSmall heap := by
  obtain ⟨⟨w, -, -, hW, -⟩, -⟩ := hW
  exact hW.small

theorem WState.nodesEq (hW : WState Z nodes c dp W heap ps) : W.ctx.program.exprs.nodes.val = nodes := by
  obtain ⟨⟨w, -, -, hW, -⟩, -⟩ := hW
  exact hW.nodesEq

theorem WState.exprs (hW : WState Z nodes c dp W heap ps) : WfExprs nodes := by
  obtain ⟨⟨w, -, -, hW, -⟩, -⟩ := hW
  rw [← hW.nodesEq]
  exact hW.wfCtx.1.1

theorem WState.table (hW : WState Z nodes c dp W heap ps) : PlaceTableRep nodes heap W.table ps := by
  obtain ⟨⟨w, -, -, hW, -⟩, -⟩ := hW
  exact hW.table

theorem WState.room (hW : WState Z nodes c dp W heap ps) : ps.length ≤ heapRoom + 1 := by
  obtain ⟨⟨w, -, -, hW, -⟩, -⟩ := hW
  exact hW.placesRoom

theorem WState.env (hW : WState Z nodes c dp W heap ps) : PathsSpec.PEnv nodes W.ctx heap (requestContext c dp) := by
  obtain ⟨⟨w, hS, -, hW, -⟩, hwf⟩ := hW
  have hctx : CtxRep W.ctx heap (requestContext c dp) := by
    have := hW.ctx
    rwa [hS.ctx] at this
  exact ⟨hwf, ⟨hctx.1, hW.wfCtx.2.2.2.2, hS.setup.planned.hshaped, hS.setup.planned.hscope.1,
    Encode.partsBelow_of_wf hW.wfCtx.1.1⟩, hctx.2.2.1⟩

/-- `World::facts`: the facts of a path. -/
theorem facts_spec (hW : WState Z nodes c dp W heap ps) (path : Usize) {k : Key}
    (hk : PathRep heap path.val k) :
    eval.query.world.World.facts W heap path ⦃ r => PathsSpec.FactsRep (requestContext c dp) heap r.1 k ∧
      WState Z nodes c dp r.2 heap ps ∧ HStep nodes W heap ps r.2 heap ps ⦄ := by
  have E := hW.env
  obtain ⟨⟨w, hS, hc, hW, hC, hz⟩, hwf⟩ := hW
  obtain ⟨pps, I⟩ := hW.paths
  rw [hS.ctx] at I
  refine spec_mono (spec_post (WorldSupplies.facts_spec E I path k hk) (post_iff.mpr fun _ e => e)) ?_
  rintro ⟨pf, W1⟩ ⟨⟨hf, p1, pps', he, hI', -⟩, e⟩
  dsimp only at he hf ⊢
  subst he
  have hW1 : WorldRep nodes (requestContext c dp) w { W with paths := p1 } heap ps :=
    { hW with paths := ⟨pps', by rw [hS.ctx]; exact hI'⟩ }
  refine ⟨hf, ⟨⟨w, hS, hc, hW1, hC, fun z h => ?_⟩, hwf⟩, heapExtends_refl _, hwf, rfl,
    rfl, List.prefix_refl _, List.prefix_refl _, fun _ h => h⟩
  obtain ⟨R, hG⟩ := hz z h
  exact ⟨⟨hW1, hwf, R.made, R.elems, ((Size.eval_query_world_World_facts R.held path).out e).caps, R.outs,
    R.table⟩, hG⟩

/-! ## The sets and flags -/

/-- The flag `v` is set at the id of a place. -/
def Flag (v : alloc.vec.Vec Bool) (ps : List Place) (π : Place) : Prop :=
  ∃ i : Nat, ps[i]? = some π ∧ v.val[i]? = some true

/-- **The sets and flags of `required`** stand for the sets `S` of the places of the table `ps`: a place
with no entry, or that the table lacks, has every key, and the flag `possible` of a place under way
says that it is below a row that a request may yet give. -/
structure MState (ms : eval.query.machine.Requireds) (heap : eval.heap.Heap) (ps : List Place)
    (S : Place → Set Key) : Prop where
  finishedLen : ms.finished.val.length = ms.sets.val.length
  waitingLen : ms.waiting.val.length = ms.sets.val.length
  possibleLen : ms.possible.val.length = ms.sets.val.length
  reliedLen : ms.relied.val.length = ms.sets.val.length
  le : ms.sets.val.length ≤ ps.length
  sets : ∀ (i : Nat) (π : Place) (ks : eval.query.machine.KeySet), ps[i]? = some π →
    ms.sets.val[i]? = some ks → Tracks ms.collect_keys heap ks (S π)
  rest : ∀ (i : Nat) (π : Place), ps[i]? = some π → ms.sets.val.length ≤ i → S π = Set.univ
  out : ∀ π, π ∉ ps → S π = Set.univ
  possible : ∀ (i : Nat) (π : Place), ps[i]? = some π → ms.waiting.val[i]? = some true → AtRow π →
    ms.possible.val[i]? = some true
  reliedRow : ∀ (i : Nat) π, ps[i]? = some π → ms.relied.val[i]? = some true → AtRow π

/-- What reading sets changes in the sets and flags: new entries, with every key, and the places read
while they are under way. -/
structure Pads (ms ms' : eval.query.machine.Requireds) : Prop where
  pad : ∃ n, ms'.sets.val = ms.sets.val ++ List.replicate n .All ∧
    ms'.finished.val = ms.finished.val ++ List.replicate n false ∧
    ms'.waiting.val = ms.waiting.val ++ List.replicate n false
  relied : ∀ i : Nat, ms.relied.val[i]? = some true → ms'.relied.val[i]? = some true
  changed : ms'.changed = ms.changed
  made : ms'.made = ms.made
  mode : ms'.collect_keys = ms.collect_keys

variable {ms ms' ms'' : eval.query.machine.Requireds} {S : Place → Set Key}

theorem Pads.refl (ms : eval.query.machine.Requireds) : Pads ms ms :=
  ⟨⟨0, by simp, by simp, by simp⟩, fun _ h => h, rfl, rfl, rfl⟩

theorem Pads.trans (a : Pads ms ms') (b : Pads ms' ms'') : Pads ms ms'' := by
  obtain ⟨n, h1, h2, h3⟩ := a.pad
  obtain ⟨m, h4, h5, h6⟩ := b.pad
  refine ⟨⟨n + m, ?_, ?_, ?_⟩, fun i h => b.relied i (a.relied i h), b.changed.trans a.changed,
    b.made.trans a.made, b.mode.trans a.mode⟩
  · rw [h4, h1, List.append_assoc, List.replicate_append_replicate]
  · rw [h5, h2, List.append_assoc, List.replicate_append_replicate]
  · rw [h6, h3, List.append_assoc, List.replicate_append_replicate]

/-- A flag of a table with new places, which do not have it, is the flag before. -/
theorem flag_pad {v v' : alloc.vec.Vec Bool} {ps ps' : List Place} {n : Nat}
    (h : v'.val = v.val ++ List.replicate n false) (hl : v.val.length ≤ ps.length) (hp : ps <+: ps')
    (π : Place) : Flag v' ps' π ↔ Flag v ps π := by
  constructor
  · rintro ⟨i, h1, h2⟩
    rw [h] at h2
    obtain ⟨hi, h2⟩ := getElem?_rep_false h2
    exact ⟨i, QueryWays.pre_get_lt hp (by omega) h1, h2⟩
  · rintro ⟨i, h1, h2⟩
    exact ⟨i, QueryWays.pre_get hp h1, by rw [h]; exact getElem?_app_false h2⟩

/-! ## The state -/

/-- **The state of `required`**: the world, and the sets and flags over its places. -/
structure St (Z : Option Sizes) (nodes : List ir.program.Node) (c : Ctx) (dp : Option Nat) (S : Place → Set Key)
    (ms : eval.query.machine.Requireds) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) : Prop where
  world : WState Z nodes c dp W heap ps
  requireds : MState ms heap ps S

/-- A step of `required` that computes no set. -/
structure Stp (nodes : List ir.program.Node) (ms : eval.query.machine.Requireds)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (ms' : eval.query.machine.Requireds) (W' : eval.query.world.World) (heap' : eval.heap.Heap)
    (ps' : List Place) : Prop where
  world : HStep nodes W heap ps W' heap' ps'
  requireds : Pads ms ms'

variable {W' W'' : eval.query.world.World} {heap' heap'' : eval.heap.Heap} {ps' ps'' : List Place}

theorem St.refl (T : St Z nodes c dp S ms W heap ps) : Stp nodes ms W heap ps ms W heap ps :=
  ⟨hstep_refl T.world.wf, .refl ms⟩

theorem Stp.trans (a : Stp nodes ms W heap ps ms' W' heap' ps')
    (b : Stp nodes ms' W' heap' ps' ms'' W'' heap'' ps'') : Stp nodes ms W heap ps ms'' W'' heap'' ps'' :=
  ⟨a.world.trans b.world, a.requireds.trans b.requireds⟩

/-- The place has its set. -/
abbrev Fin (ms : eval.query.machine.Requireds) (ps : List Place) : Place → Prop := Flag ms.finished ps
/-- The set of the place is under way. -/
abbrev Wait (ms : eval.query.machine.Requireds) (ps : List Place) : Place → Prop := Flag ms.waiting ps
/-- The set of the place was read while it was under way. -/
abbrev Rel (ms : eval.query.machine.Requireds) (ps : List Place) : Place → Prop := Flag ms.relied ps

theorem Stp.fin (T : St Z nodes c dp S ms W heap ps) (h : Stp nodes ms W heap ps ms' W' heap' ps')
    (π : Place) : Fin ms' ps' π ↔ Fin ms ps π := by
  obtain ⟨n, -, h2, -⟩ := h.requireds.pad
  exact flag_pad h2 (by rw [T.requireds.finishedLen]; exact T.requireds.le) h.world.places π

theorem Stp.wait (T : St Z nodes c dp S ms W heap ps) (h : Stp nodes ms W heap ps ms' W' heap' ps')
    (π : Place) : Wait ms' ps' π ↔ Wait ms ps π := by
  obtain ⟨n, -, -, h2⟩ := h.requireds.pad
  exact flag_pad h2 (by rw [T.requireds.waitingLen]; exact T.requireds.le) h.world.places π

theorem Stp.rel (h : Stp nodes ms W heap ps ms' W' heap' ps') {π : Place} :
    Rel ms ps π → Rel ms' ps' π := fun ⟨i, h1, h2⟩ =>
  ⟨i, QueryWays.pre_get h.world.places h1, h.requireds.relied i h2⟩

/-- The set of the place may be read: it has one, or it is under way, below a row that a request may
yet give, and marked as read. -/
def Avail (ms : eval.query.machine.Requireds) (ps : List Place) (π : Place) : Prop :=
  Fin ms ps π ∨ (Wait ms ps π ∧ AtRow π ∧ Rel ms ps π)

theorem Avail.step (T : St Z nodes c dp S ms W heap ps) (h : Stp nodes ms W heap ps ms' W' heap' ps')
    {π : Place} (ha : Avail ms ps π) : Avail ms' ps' π :=
  ha.imp (h.fin T π).mpr fun ⟨h1, h2, h3⟩ => ⟨(h.wait T π).mpr h1, h2, h.rel h3⟩

/-- The place has no set yet and none is under way. -/
def Fresh (ms : eval.query.machine.Requireds) (ps : List Place) (π : Place) : Prop :=
  ¬ Fin ms ps π ∧ ¬ Wait ms ps π

/-- The sets of a table with new places. -/
theorem MState.world {ms : eval.query.machine.Requireds} (M : MState ms heap ps S)
    (hext : HeapExtends heap heap') (hp : ps <+: ps') (hnd : ps'.Nodup) : MState ms heap' ps' S where
  finishedLen := M.finishedLen
  waitingLen := M.waitingLen
  possibleLen := M.possibleLen
  reliedLen := M.reliedLen
  le := M.le.trans hp.length_le
  sets i π ks h1 h2 := Tracks.mono hext (M.sets i π ks (QueryWays.pre_get_lt hp
    ((List.getElem?_eq_some_iff.mp h2).1.trans_le M.le) h1) h2)
  rest i π h1 h2 := by
    by_cases hi : i < ps.length
    · exact M.rest i π (QueryWays.pre_get_lt hp hi h1) h2
    · refine M.out π fun hm => ?_
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
      have hjl := (List.getElem?_eq_some_iff.mp hj).1
      have hj' := QueryWays.pre_get hp hj
      have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp h1).1 hnd).mp (h1.trans hj'.symm)
      omega
  out π h := M.out π fun hm => h (hp.subset hm)
  possible i π h1 h2 h3 := M.possible i π (QueryWays.pre_get_lt hp
    ((List.getElem?_eq_some_iff.mp h2).1.trans_le (M.waitingLen ▸ M.le)) h1) h2 h3

  reliedRow i π h1 h2 := M.reliedRow i π (QueryWays.pre_get_lt hp
    ((List.getElem?_eq_some_iff.mp h2).1.trans_le (M.reliedLen ▸ M.le)) h1) h2

/-! ## `hold` and `get` -/

open plan.occurrences.Direct.Insts

/-- `Requireds::hold`: an entry for the id of a place. -/
theorem try_hold_spec (M : MState ms heap ps S) (hps : ps.length ≤ heapRoom + 1) (id : Usize)
    (hid : id.val < ps.length) :
    eval.query.machine.Requireds.try_hold (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) ms id () ⦃ r =>
      r.1 = .Ok () ∧ MState r.2.1 heap ps S ∧ Pads ms r.2.1 ∧ id.val < r.2.1.sets.val.length ⦄ := by
  have hbig := usize_big
  unfold eval.query.machine.Requireds.try_hold eval.query.machine.Requireds.try_hold_loop
  refine spec_bind (Pₘ := fun x => ∃ ms' : eval.query.machine.Requireds, x = (core.result.Result.Ok (), ms'.collect_keys, ms'.sets, ms'.finished,
    ms'.waiting, ms'.possible, ms'.relied, ms'.changed, ms'.made, ()) ∧ MState ms' heap ps S ∧
      Pads ms ms' ∧ id.val < ms'.sets.val.length) ?_ ?_
  · apply loop.spec_decr_nat (measure := fun q => id.val + 1 - q.1.sets.val.length)
      (inv := fun q => MState q.1 heap ps S ∧ Pads ms q.1)
    · rintro ⟨q, ⟨⟩⟩ ⟨Q, hQ⟩
      dsimp only at Q hQ
      unfold eval.query.machine.Requireds.try_hold_loop.body
      simp only [Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      by_cases hlt : alloc.vec.Vec.len q.sets ≤ id
      · simp only [hlt, ↓reduceIte]
        have hl : q.sets.val.length ≤ id.val := by scalar_tac
        have l1 := Q.finishedLen
        have l2 := Q.waitingLen
        have l3 := Q.possibleLen
        have l4 := Q.reliedLen
        refine spec_bind (alloc.vec.Vec.push_spec q.sets _ (by omega)) ?_
        intro v hv
        refine spec_bind (alloc.vec.Vec.push_spec q.finished _ (by omega)) ?_
        intro v1 hv1
        refine spec_bind (alloc.vec.Vec.push_spec q.waiting _ (by omega)) ?_
        intro v2 hv2
        refine spec_bind (alloc.vec.Vec.push_spec q.possible _ (by omega)) ?_
        intro v3 hv3
        refine spec_bind (alloc.vec.Vec.push_spec q.relied _ (by omega)) ?_
        intro v4 hv4
        rw [spec_ok]
        dsimp only
        have old : ∀ {u u' : alloc.vec.Vec Bool} {i : Nat}, u'.val = u.val ++ [false] →
            u'.val[i]? = some true → u.val[i]? = some true := fun {u u' i} h h' => by
          rw [h, show [false] = List.replicate 1 false from rfl] at h'
          exact (getElem?_rep_false h').2
        refine ⟨⟨⟨by simp [hv, hv1, l1], by simp [hv, hv2, l2], by simp [hv, hv3, l3],
          by simp [hv, hv4, l4], by simp [hv]; omega, ?_, ?_, Q.out, ?_, fun i π h1 h2 => Q.reliedRow i π h1 (old hv4 h2)⟩, hQ.trans ⟨⟨1, hv, hv1, hv2⟩,
            fun i hi => ?_, rfl, rfl, rfl⟩⟩, ?_⟩
        · intro i π ks h1 h2
          dsimp only at h2
          rw [hv] at h2
          by_cases hi : i < q.sets.val.length
          · rw [List.getElem?_append_left hi] at h2
            exact Q.sets i π ks h1 h2
          · rw [List.getElem?_append_right (by omega)] at h2
            have : ks = .All := by
              have := List.mem_of_getElem? h2
              simpa using this
            rw [this]
            rw [Q.rest i π h1 (by omega)]
            exact Tracks.all
        · intro i π h1 h2
          refine Q.rest i π h1 ?_
          simp [hv] at h2
          omega
        · intro i π h1 h2 h3
          dsimp only at h2 ⊢
          rw [hv3]
          exact getElem?_app_false (k := 1) (Q.possible i π h1 (old hv2 h2) h3)
        · dsimp only
          rw [hv4]
          exact getElem?_app_false (k := 1) hi
        · simp [hv]
          omega
      · simp only [hlt, ↓reduceIte, spec_ok]
        exact ⟨q, rfl, Q, hQ, by scalar_tac⟩
    · exact ⟨M, .refl ms⟩
  · rintro _ ⟨ms', rfl, h⟩
    exact (spec_ok _).mpr ⟨rfl,h⟩

def directPad (ms : eval.query.machine.Requireds) (i : Usize) : Result eval.query.machine.Requireds := do
  let (r,t,_) ← ms.try_hold (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) i ()
  plan.types.copied r
  ok t

/-- After direct padding the table covers the requested place. -/
theorem hold_spec (M : MState ms heap ps S) (hps : ps.length ≤ heapRoom + 1) (id : Usize)
    (hid : id.val < ps.length) :
    directPad ms id ⦃ ms' => MState ms' heap ps S ∧ Pads ms ms' ∧
      id.val < ms'.sets.val.length ⦄ := by
  unfold directPad
  refine spec_bind (try_hold_spec M hps id hid) ?_
  rintro ⟨r,t,⟨⟩⟩ ⟨eq,h⟩
  dsimp only at eq
  subst r
  simp only [uncurry,plan.types.copied,bind_ok,spec_ok]
  exact h

def directLookup (ms : eval.query.machine.Requireds) (W : eval.query.world.World)
    (p : eval.outcome.Place) : Result (core.result.Result eval.query.machine.KeySet eval.query.table.Halt ×
      eval.query.machine.Requireds × eval.query.world.World) := do
  let (r,t,_) ← ms.try_get QueryTable.directIds (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) W p ()
  ok (r,t,W)

/-- **`Requireds::get`**: the set of a place, or the place itself when it has none and none is under way.
A place whose set is under way is below a row that a request may yet give (`hw`). -/
theorem try_get_spec (T : St Z nodes c dp S ms W heap ps) (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max)
    {p : eval.outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ)
    (hw : Wait ms ps ρ → AtRow ρ) :
    ms.try_get QueryTable.directIds (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) W p () ⦃ r =>
      St Z nodes c dp S r.2.1 W heap ps ∧
      Stp nodes ms W heap ps r.2.1 W heap ps ∧ match r.1 with
      | .Ok ks => Tracks ms.collect_keys heap ks (S ρ) ∧ Avail r.2.1 ps ρ
      | .Err (.Need q) => q = p ∧ Fresh ms ps ρ
      | .Err (.Stop s) => s = .Index ⦄ := by
  unfold eval.query.machine.Requireds.try_get
  refine spec_bind (placeTable_id_of_spec T.world.exprs T.world.wf T.world.table hp) ?_
  rintro id ⟨no, yes⟩
  cases id with
  | none =>
    rw [spec_ok]
    have absent := no.mp rfl
    have off : ∀ v, ¬ Flag v ps ρ := by
      rintro v ⟨i, hi, _⟩
      exact absent (List.mem_of_getElem? hi)
    exact ⟨T, T.refl, rfl, off _, off _⟩
  | some id =>
  have hr := (yes id rfl).1
  have hnd := T.world.table.2.1
  refine spec_bind (try_hold_spec T.requireds T.world.room id (List.getElem?_eq_some_iff.mp hr).1) ?_
  rintro ⟨status,ms1,⟨⟩⟩ ⟨eq,M2, hpad, hlt⟩
  dsimp only at eq
  subst status
  simp only [uncurry]
  have T2 : St Z nodes c dp S ms1 W heap ps := ⟨T.world, M2⟩
  have hs2 : Stp nodes ms W heap ps ms1 W heap ps := ⟨hstep_refl T.world.wf, hpad⟩
  have uniq : ∀ {v : alloc.vec.Vec Bool} {b : Bool}, v.val[id.val]? = some b →
      (Flag v ps ρ ↔ b = true) := fun {v b} hb => by
    constructor
    · rintro ⟨i, h1, h2⟩
      have hi := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp h1).1 hnd).mp (h1.trans hr.symm)
      subst hi
      rw [hb] at h2
      exact Option.some.inj h2
    · rintro rfl
      exact ⟨id.val, hr, hb⟩
  obtain ⟨b, hb⟩ : ∃ b, ms1.finished.val[id.val]? = some b :=
    ⟨_, List.getElem?_eq_getElem (by rw [M2.finishedLen]; exact hlt)⟩
  obtain ⟨b1, hb1⟩ : ∃ b, ms1.waiting.val[id.val]? = some b :=
    ⟨_, List.getElem?_eq_getElem (by rw [M2.waitingLen]; exact hlt)⟩
  obtain ⟨b2, hb2⟩ : ∃ b, ms1.relied.val[id.val]? = some b :=
    ⟨_, List.getElem?_eq_getElem (by rw [M2.reliedLen]; exact hlt)⟩
  obtain ⟨ks, hks⟩ : ∃ ks, ms1.sets.val[id.val]? = some ks := ⟨_, List.getElem?_eq_getElem hlt⟩
  have hkS := M2.sets id.val ρ ks hr hks
  rw [hs2.requireds.mode] at hkS
  rw [vec_index_ok hb, bind_ok]
  cases b with
  | true =>
    simp only [↓reduceIte]
    rw [vec_index_ok hks, bind_ok]
    obtain ⟨ks1,cp,hk1⟩ := spec_imp_exists (tracked_copy hkS (by omega))
    have run := QueryTable.direct_copy_result (call := eval.query.machine.KeySet.try_copy QueryTable.directIds ks ()) cp
    simp only [run,uncurry,bind_ok,spec_ok]
    exact ⟨T2, hs2, hk1, Or.inl ((uniq hb).mpr rfl)⟩
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [vec_index_ok hb1, bind_ok]
  have hnf : ¬ Fin ms ps ρ := fun h => by
    have := (uniq hb).mp ((hs2.fin T ρ).mpr h)
    cases this
  cases b1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    refine ⟨T2, hs2, trivial, hnf, fun h => ?_⟩
    have := (uniq hb1).mp ((hs2.wait T ρ).mpr h)
    cases this
  | true =>
  simp only [↓reduceIte]
  have hwait : Wait ms1 ps ρ := (uniq hb1).mpr rfl
  have hrow := hw ((hs2.wait T ρ).mp hwait)
  rw [vec_index_ok (M2.possible id.val ρ hr hb1 hrow), bind_ok]
  simp only [↓reduceIte]
  rw [vec_index_mut_ok hb2, bind_ok]
  simp only [uncurry]
  rw [vec_index_ok hks, bind_ok]
  obtain ⟨ks1,cp,hk1⟩ := spec_imp_exists (tracked_copy hkS (by omega))
  have run := QueryTable.direct_copy_result (call := eval.query.machine.KeySet.try_copy QueryTable.directIds ks ()) cp
  simp only [run,uncurry,bind_ok,spec_ok]
  have hrl : id.val < ms1.relied.val.length := by rw [M2.reliedLen]; exact hlt
  have row : ∀ (i : Nat) π, ps[i]? = some π → (ms1.relied.set id true).val[i]? = some true → AtRow π := by
    intro i π loc bit
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set] at bit
    split at bit
    · rename_i eq
      subst i
      cases loc.symm.trans hr
      exact hrow
    · exact M2.reliedRow i π loc bit
  refine ⟨⟨T.world, { M2 with reliedLen := by simpa using M2.reliedLen, reliedRow := row }⟩,
    hs2.trans ⟨hstep_refl T.world.wf, ⟨0, by simp, by simp, by simp⟩, fun i hi => ?_, rfl, rfl, rfl⟩, hk1,
    Or.inr ⟨hwait, hrow, id.val, hr, ?_⟩⟩
  · dsimp only
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set]
    split
    · simp
    · exact hi
  · dsimp only
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hrl]

theorem get_spec (T : St Z nodes c dp S ms W heap ps) (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max)
    {p : eval.outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ)
    (hw : Wait ms ps ρ → AtRow ρ) :
    directLookup ms W p ⦃ r => ∃ ps', St Z nodes c dp S r.2.1 r.2.2 heap ps' ∧
      Stp nodes ms W heap ps r.2.1 r.2.2 heap ps' ∧ match r.1 with
      | .Ok ks => Tracks ms.collect_keys heap ks (S ρ) ∧ Avail r.2.1 ps' ρ
      | .Err (.Need q) => q = p ∧ Fresh ms ps ρ
      | .Err (.Stop s) => s = .Index ⦄ := by
  unfold directLookup
  refine spec_bind (try_get_spec T hroom hp hw) ?_
  rintro ⟨r,t,⟨⟩⟩ h
  exact (spec_ok _).mpr ⟨ps,h⟩

end Lemma.Link.RequiredLoop
