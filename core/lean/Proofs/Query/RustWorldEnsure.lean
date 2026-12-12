module
public import Proofs.Query.RustWorldRulesRec

/-! Part C9a of goal 5, continued: the bridge from the run of the model over the table `T` of the
roots met (`Loop`, `Done`, `Asked` of `Proofs/QueryDemandRunLoop.lean`, which `canonicalize_spec`
gives) to the steps of `ensure` under the representatives of that table (`EnsureStep` with
`ch := firstMet w T`, `Proofs/QueryDemandOrderWf.lean`), in which `ensure_step` and the finiteness
of the demand are stated.

Each `Err` that `advance` of a place `ρ` asked for gives is one step of `ensure` from `ρ`:

- a place on the walk to the root met at a state of the loop of `ρ` (`canonicalize`, `Asked.walk`):
  `EnsureStep.walk`, lower in `ν`;
- the canonical place `c ≠ ρ` that `ρ` is decided as and that is not finished (`advance`):
  `EnsureStep.canon`, as high in `ν`, and its own canonical place;
- a place that the record of `ρ`, its own canonical place, demands (`compute`): `EnsureStep.demand`,
  lower in `ν`.

The order `ν` does not depend on the table, so what `ensure_step` gives under the table of one
moment holds at every later one. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

open Lemma.Ir.FramesSitedProof

variable {w : World} {A : Annotations} {L : Limits}

/-! ## What `ensure` asks for -/

/-- The places asked for from a place asked for are asked for. -/
theorem asked_trans {T : List Key} {π₀ ρ σ : Place} (h1 : Asked w T π₀ ρ)
    (h2 : Asked w T ρ σ) : Asked w T π₀ σ := by
  induction h2 with
  | entry => exact h1
  | walk _ hl hf hw ih => exact .walk ih hl hf hw
  | demand _ hd hq ih => exact .demand ih hd hq
  | global _ hd hq hx ih => exact .global ih hd hq hx

/-! ## Larger tables -/

theorem inT_prefix {T T' : List Key} (hp : T <+: T') {R : Key} (h : InT w T R) : InT w T' R := by
  obtain ⟨x, hx, hk⟩ := h
  exact ⟨x, hp.subset hx, hk⟩

/-- A larger table (that the first is a prefix of) keeps the representatives of the classes in it. -/
theorem firstMet_prefix {T T' : List Key} (hp : T <+: T') {R : Key} (h : InT w T R) :
    firstMet w T' R = firstMet w T R := by
  obtain ⟨U, rfl⟩ := hp
  exact firstMet_find (find_append (firstMet_met h))

theorem loop_prefix {T T' : List Key} (hp : T <+: T') {s s' : Nat} {π π' : Place}
    (h : Loop w T s π s' π') : Loop w T' s π s' π' := by
  induction h with
  | refl => exact .refl
  | step hf hs hin hb _ ih =>
    have he := firstMet_prefix hp hin
    refine .step hf hs (inT_prefix hp hin) (by rw [he]; exact hb) ?_
    rw [he, next_congr he]
    exact ih

theorem done_prefix {T T' : List Key} (hp : T <+: T') {ρ c : Place} (h : Done w T ρ c) :
    Done w T' ρ c :=
  let ⟨s, hl, hn⟩ := h
  ⟨s, loop_prefix hp hl, hn⟩

theorem asked_prefix {T T' : List Key} (hp : T <+: T') {π₀ σ : Place} (h : Asked w T π₀ σ) :
    Asked w T' π₀ σ := by
  induction h with
  | entry => exact .entry
  | walk _ hl hf hw ih => exact .walk ih (loop_prefix hp hl) hf hw
  | demand _ hd hq ih => exact .demand ih (done_prefix hp hd) hq
  | global _ hd hq hx ih => exact .global ih (done_prefix hp hd) hq (done_prefix hp hx)

/-! ## The bridge -/

section Bridge

variable (E : Demand.Env w A L) {T : List Key} (hG : GoodMet w T) {π₀ : Place}
  (hg : GoodP w A π₀) (hF : HoldF (Region w) π₀.frame)

include E hG hg hF

/-- A place asked for is a place of the demand under the representatives of the table, good and
of a region. -/
theorem asked_good {ρ : Place} (hρ : Asked w T π₀ ρ) :
    DemRaw w (firstMet w T) π₀ ρ ∧ GoodP w A ρ ∧ HoldF (Region w) ρ.frame := by
  have hch := firstMet_choice E (goodMet_roots hG)
  have hD := asked_demRaw E hG hg hF hρ
  exact ⟨hD, demRaw_good E hch hg hD, (demRaw_metGood E hG hch hg hF hD).1⟩

/-- **The `Err` of `canonicalize`** (a place on the walk to the root met at a state of the loop of
a place asked for) is a step of `ensure`. -/
theorem ensureStep_walk {ρ π σ : Place} {s n : Nat} (hρ : Asked w T π₀ ρ)
    (hl : Loop w T 0 ρ s π) (hf : FirstRoot (Place.path π) s n)
    (hw : WalkDem w (ToRoot ((Place.path π).take n)) σ) :
    EnsureStep w (firstMet w T) π₀ ρ σ := by
  have hch := firstMet_choice E (goodMet_roots hG)
  obtain ⟨hD, -, hFρ⟩ := asked_good E hG hg hF hρ
  exact .walk hD (state_good E hG hch hl hFρ hf).2.2.2 hw

/-- **The `Err` of `advance` at a canonical place that is not the place** is a step of `ensure`. -/
theorem ensureStep_canon {ρ c : Place} (hρ : Asked w T π₀ ρ) (hd : Done w T ρ c) (hne : c ≠ ρ) :
    EnsureStep w (firstMet w T) π₀ ρ c := by
  have hch := firstMet_choice E (goodMet_roots hG)
  obtain ⟨hD, -, hFρ⟩ := asked_good E hG hg hF hρ
  exact .canon hD (done_canon E hG hch hFρ hd) hne

/-- **The `Err` of `compute`** at a place that is its own canonical place (a place its record
demands) is a step of `ensure`. -/
theorem ensureStep_demand {ρ σ : Place} (hρ : Asked w T π₀ ρ) (hd : Done w T ρ ρ)
    (hq : Demands w ρ σ) : EnsureStep w (firstMet w T) π₀ ρ σ := by
  have hch := firstMet_choice E (goodMet_roots hG)
  obtain ⟨-, -, hFρ⟩ := asked_good E hG hg hF hρ
  exact .demand (done_canon E hG hch hFρ hd) hq

/-- **A step of `ensure` from a place asked for** goes to a good place lower in `ν`, or to its
canonical place, as high, which is its own canonical place (`ensure_step` under the table). -/
theorem asked_step {ρ σ : Place} (hρ : Asked w T π₀ ρ) (h : EnsureStep w (firstMet w T) π₀ ρ σ) :
    GoodP w A σ ∧ (ν w A σ < ν w A ρ ∨
      (ν w A σ = ν w A ρ ∧ Canon w (firstMet w T) 0 σ σ)) := by
  have hch := firstMet_choice E (goodMet_roots hG)
  obtain ⟨-, hgρ, -⟩ := asked_good E hG hg hF hρ
  exact ensure_step E hch (reps_metBy E hG hg hF).2 hgρ h

/-- The walk of `canonicalize` goes lower in `ν`. -/
theorem lower_walk {ρ π σ : Place} {s n : Nat} (hρ : Asked w T π₀ ρ)
    (hl : Loop w T 0 ρ s π) (hf : FirstRoot (Place.path π) s n)
    (hw : WalkDem w (ToRoot ((Place.path π).take n)) σ) :
    GoodP w A σ ∧ ν w A σ < ν w A ρ := by
  have hch := firstMet_choice E (goodMet_roots hG)
  obtain ⟨hD, hgρ, hFρ⟩ := asked_good E hG hg hF hρ
  exact step_props E hch hgρ (Or.inr (Or.inl ⟨_, (state_good E hG hch hl hFρ hf).2.2.2, hw⟩))

/-- A canonical place is as high in `ν` as the place. -/
theorem same_canon {ρ c : Place} (hρ : Asked w T π₀ ρ) (hd : Done w T ρ c) :
    GoodP w A c ∧ ν w A c = ν w A ρ := by
  have hch := firstMet_choice E (goodMet_roots hG)
  obtain ⟨-, hgρ, hFρ⟩ := asked_good E hG hg hF hρ
  obtain ⟨c1, c2, c3, c4⟩ := canon_props E hch (done_canon E hG hch hFρ hd)
  exact ⟨c1.mpr hgρ, ν_eq c3 c2 c4⟩

/-- What the record of a place that is its own canonical place demands is lower in `ν`. -/
theorem lower_demand {ρ σ : Place} (hρ : Asked w T π₀ ρ) (hd : Done w T ρ ρ)
    (hq : Demands w ρ σ) : GoodP w A σ ∧ ν w A σ < ν w A ρ := by
  have hch := firstMet_choice E (goodMet_roots hG)
  obtain ⟨-, hgρ, hFρ⟩ := asked_good E hG hg hF hρ
  exact step_props E hch hgρ (Or.inl ⟨_, done_canon E hG hch hFρ hd, hq⟩)

end Bridge

/-- **The list place of an unknown element is lower in `ν`**: what `element_rules` recalls
(`elemList?`, world.rs `pending_place`) is a good place below the element (`RankedWorld.element`);
the element, a binder, is no leaf. -/
theorem lower_elemList (E : Demand.Env w A L) {ρ σ : Place} (hg : GoodP w A ρ)
    (he : RecordJoin.elemList? ρ = some σ) : GoodP w A σ ∧ ν w A σ < ν w A ρ := by
  obtain ⟨k, l, Ψ, op, hx, hk, rfl⟩ := RecordJoin.elemList?_spec he
  obtain ⟨Φ, x⟩ := ρ
  simp only at hx hk
  subst hx
  obtain ⟨hgσ, hlt⟩ := E.ranked.element hg hk
  have hnρ : ¬ LeafW w ⟨Φ, .binder k⟩ := by
    rintro (⟨f, n, args, h⟩ | ⟨l', fb, D, m, dd, h, -⟩) <;> cases h
  refine ⟨hgσ, ?_⟩
  by_cases hl : LeafW w ⟨Ψ, l⟩
  · exact ν_lt_leaf hl hnρ
  · exact ν_lt_μ hl hnρ hlt

/-! ## The premise `compute` and the post of `advance` -/

/-- `Keeps` but for the places wanted (which `compute` sets when it stops). -/
def KeepsW (W W' : eval.query.world.World) : Prop :=
  Keeps W { W' with wanted := W.wanted }

/-- A place of a table with no two equal places is not finished when its id is not. -/
theorem unfin_of {W : eval.query.world.World} {ps : List Place} (hnd : ps.Nodup) {j : Nat}
    {σ : Place} (hj : ps[j]? = some σ) (hf : W.finished.val[j]? = some false) : Unfin W ps σ := by
  refine ⟨List.mem_of_getElem? hj, ?_⟩
  intro i hi
  have hl : i < ps.length := (List.getElem?_eq_some_iff.mp hi).1
  have e : i = j := (List.Nodup.getElem?_inj hl hnd).mp (hi.trans hj.symm)
  rw [e]
  exact hf

/-- `CanonModel` over the tables of `G` that extend `T0`. -/
theorem canonModel_prefix {w : World} {wid : Bool} {G : List Key → Prop} {ρ : Place}
    (hM : CanonModel w wid G ρ) (T0 : List Key) :
    CanonModel w wid (fun T => G T ∧ T0 <+: T) ρ := by
  refine ⟨fun T π s n hG hl hf => ?_, fun T c hG hd => hM.2 T c hG.1 hd⟩
  obtain ⟨h1, h2⟩ := hM.1 T π s n hG.1 hl hf
  refine ⟨h1, h2, hG.2.trans ?_⟩
  unfold ins
  split
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

/-- The places waiting are at least as high in `ν` as `π` (the places under way in `ensure`, the
nested ones included, are on a chain that goes down in `ν` to the place computed). -/
def WaitLe (w : World) (A : Annotations) (W : eval.query.world.World) (ps : List Place)
    (π : Place) : Prop :=
  ∀ (i : Nat) (σ : Place), W.waiting.val[i]? = some true → ps[i]? = some σ → ν w A π ≤ ν w A σ

/-- What `ensure` of the entry `π` knows of a place `σ` it computes, under the table `T`: it is at
most as high in `ν` as the entry, and it is the canonical place of a place asked for (so a place
that its record demands is asked for, `Asked.demand`). -/
def CompP (w : World) (A : Annotations) (Ask : List Key → Place → Prop) (π : Place)
    (T : List Key) (σ : Place) : Prop :=
  ν w A σ ≤ ν w A π ∧ ∃ ρ, Ask T ρ ∧ Done w T ρ σ

/-- What `compute` of a place `π` may stop with: a place that `π` demands, or, at an unknown
element, the list place it recalls (`element_rules`, `elemList?`), which `π` does not demand
(C9b run 10) but which is asked for when the list operator of the element is the canonical place of
a place asked for (`elem_step`, RustWorldElemOp.lean). -/
def DemE (w : World) (π σ : Place) : Prop :=
  Demands w π σ ∨ RecordJoin.elemList? π = some σ

/-- **Premise (part C9b): `compute`** of a place `π` of `P` that is its own canonical place, in a
world of the model with the context `ctx`, whose request is that of `w` (as `WalkSpec`: nothing
else ties the context of the Rust to `w`), under a table of `G`, whose places waiting are at least as high in `ν` as `π`
(so the `ensure` that `compute` runs for a place lower than `π` (`World::record`) does not meet a
place waiting), and with no place wanted (as `ensure` needs it: `ensure` clears the places wanted
before it runs `advance` again); `P`, of the table and the place, lets the premise be proven by induction on `ν`
together with `ensure` (`CompP`: the place is at most as high as the entry of `ensure` and is the
canonical place of a place asked for under the table, so what it demands is asked for). The heap
grows, the world stays a world of the model with more places under a larger table of `G`, and keeps
what `ensure` relies on but the places wanted, and the records of the finished places (`RecKeep`); the load grows to at most `gc` of it, and the roots
met and the table `reached` by at most `gc` of it. It gives a record exact for `π` (and keeps the
places wanted), or a place that is not finished and that `π` demands or, at an unknown element, its list place
(`DemE`), with the places wanted kept or
demanded by `π` (`World::astep` sets them), at most `gc` of the load.

The place waits (`ensure` sets it before `advance`) and every place that the earlier runs of its
abstract step asked for is finished (`World::astep` gives the abstract step their records and panics
when one has none; `ensure` finishes them before the place runs again). The places asked for by the
other places are kept; when it stops, every place asked for by `π` is finished, the place it stops
with or one of the places wanted (`ensure` pushes those). -/
def ComputeSpec (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (A : Annotations) (wid : Bool) (gc : Nat → Nat) (G : List Key → Prop)
    (P : List Key → Place → Prop) : Prop :=
  ∀ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (p : eval.outcome.Place) (π : Place), W.ctx = ctx → RequestRep heap ctx.request w.ctx.req →
    WfHeap nodes heap → CellsSmall heap → WorldRep nodes heap W w wid ps T →
    G T → PlaceRep nodes heap p π → π ∈ ps → Done w T π π → P T π → WaitLe w A W ps π →
    W.wanted.val = [] → (∀ i : Nat, ps[i]? = some π → W.waiting.val[i]? = some true) →
    (∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), ps[i]? = some π →
      W.asked.val[i]? = some v → AllFin nodes heap W ps v.val) →
    gc (load W heap ps) + 2 ≤ Usize.max →
    eval.query.world.World.compute W heap p ⦃ r =>
      HeapExtends heap r.2.2 ∧ WfHeap nodes r.2.2 ∧ CellsSmall r.2.2 ∧ r.2.1.ctx = W.ctx ∧
      KeepsW W r.2.1 ∧
      RecKeep W r.2.1 ∧ AskedKeep W r.2.1 (fun i => ps[i]? ≠ some π) ∧
      ∃ ps' T', ps <+: ps' ∧ T <+: T' ∧ G T' ∧ WorldRep nodes r.2.2 r.2.1 w wid ps' T' ∧
        load r.2.1 r.2.2 ps' ≤ gc (load W heap ps) ∧
        T'.length + r.2.1.reached.entries.val.length ≤
          T.length + W.reached.entries.val.length + gc (load W heap ps) ∧
        match r.1 with
        | .Ok rc => r.2.1.wanted = W.wanted ∧ ∃ a, RecordRep nodes r.2.2 ps' rc a ∧ ARec.Rep w π a
        | .Err q => ∃ σ, PlaceRep nodes r.2.2 q σ ∧ DemE w π σ ∧ Unfin r.2.1 ps' σ ∧
            r.2.1.wanted.val.length ≤ gc (load W heap ps) ∧
            (∀ x ∈ r.2.1.wanted.val, x ∈ W.wanted.val ∨
              ∃ σ', PlaceRep nodes r.2.2 x σ' ∧ Demands w π σ') ∧
            ∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), ps'[i]? = some π →
              r.2.1.asked.val[i]? = some v →
              FinOr nodes r.2.2 r.2.1 ps' v.val (q :: r.2.1.wanted.val) ⦄

/-- What `advance` of the place `ρ` of `id` gives, from the world `W0` of the places `ps0` under the
table `T0`: a world of the model with more places under a larger table of `G`, within the bounds
`B` (the load) and `BT` (the roots met and the table `reached`), keeping what `ensure` relies on but
the places wanted, and the records of the finished places; `Ok`: `ρ` is finished; `Err q`: a place not finished that is one step of
`ensure` from `ρ` (a place on the walk to a root met by the loop of `ρ`; its canonical place, not
`ρ`; or a place that `ρ`, its own canonical place, demands or, at an unknown element, its list
place (`DemE`), with the places wanted). The places
asked for by the other places are kept; on `Err`, every place asked for by `ρ` is finished, `q` or a
place wanted. -/
def APost (nodes : List ir.program.Node) (w : World) (wid : Bool) (G : List Key → Prop)
    (ρ : Place) (id : Usize) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap)
    (ps0 : List Place) (T0 : List Key) (B BT : Nat)
    (y : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap) :
    Prop :=
  HeapExtends heap0 y.2.2 ∧ WfHeap nodes y.2.2 ∧ CellsSmall y.2.2 ∧ y.2.1.ctx = W0.ctx ∧
  KeepsW W0 y.2.1 ∧
  RecKeep W0 y.2.1 ∧ AskedKeep W0 y.2.1 (fun i => i ≠ id.val) ∧
  ∃ ps T, ps0 <+: ps ∧ T0 <+: T ∧ G T ∧ WorldRep nodes y.2.2 y.2.1 w wid ps T ∧
    load y.2.1 y.2.2 ps ≤ B ∧ T.length + y.2.1.reached.entries.val.length ≤ BT ∧
    match y.1 with
    | .Ok _ => y.2.1.wanted = W0.wanted ∧ y.2.1.finished.val[id.val]? = some true
    | .Err q => ∃ σ, PlaceRep nodes y.2.2 q σ ∧ Unfin y.2.1 ps σ ∧
        (∀ v : alloc.vec.Vec eval.outcome.Place, y.2.1.asked.val[id.val]? = some v →
          FinOr nodes y.2.2 y.2.1 ps v.val (q :: y.2.1.wanted.val)) ∧
        ((y.2.1.wanted = W0.wanted ∧ W0.canon.val[id.val]? = some none ∧
            ∃ π s n, Loop w T 0 ρ s π ∧ FirstRoot (Place.path π) s n ∧
            WalkDem w (ToRoot ((Place.path π).take n)) σ) ∨
         (y.2.1.wanted = W0.wanted ∧ Done w T ρ σ ∧ σ ≠ ρ ∧ ∃ j : Usize, ps[j.val]? = some σ ∧
            y.2.1.canon.val[id.val]? = some (some j) ∧ y.2.1.canon.val[j.val]? = some (some j)) ∨
         (Done w T ρ ρ ∧ DemE w ρ σ ∧ y.2.1.wanted.val.length ≤ B ∧
            ∀ x ∈ y.2.1.wanted.val, x ∈ W0.wanted.val ∨
            ∃ σ', PlaceRep nodes y.2.2 x σ' ∧ Demands w ρ σ'))

end Lemma.Link.QueryWorld
