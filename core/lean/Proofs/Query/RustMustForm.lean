module
public import Proofs.Query.RustMustProjectSet

/-! Part C10b of goal 5, run 2: **`Musts::form_set`** (`machine.rs`): the set by the rule of the
form of a place (`formSet`), or the canonical place (not computed) of a place it needs
(`MustNeeds`), with those of the other member places of a projection after `wanted`. Case by case:
`given` (bound: `pending_place` and `get`; given: the key of the place, `path_push`, when there is
no fallback and no position `0` on the path, `has_zero`), `name` (`member_place` and `get`),
`binder` (`frame_binder`, `frame_positions`, `pending_place` and `get`), `and`/`or`
(`inter_of`), `choose` (`choose_set`), `project` (`project_set`), `violate` (every key), and no
key for every other form. The bound: `formB`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.QueryClose Lemma.Ir.Record

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {G : List Key → Prop}

/-- **`pending_place`** of a thunk: the place of a pending thunk, none for a ready one. -/
theorem pending_place_spec {heap : eval.heap.Heap} {t : Usize} {T : Thunk}
    (h : ThunkRep nodes heap t.val T) :
    eval.query.machine.pending_place heap t ⦃ r => match T with
      | .pending x Φ => ∃ q, r = some q ∧ PlaceRep nodes heap q ⟨Φ, x⟩
      | .ready _ => r = none ⦄ := by
  unfold eval.query.machine.pending_place
  cases h with
  | ready hc _ =>
    rw [vec_index_ok hc, bind_ok, spec_ok]
  | pending hc he hf =>
    rw [vec_index_ok hc, bind_ok, spec_ok]
    exact ⟨_, rfl, hf, he⟩

/-- A step of the heap alone is a step of the world in the run, the measure two more at most. -/
theorem heap_mstep {W : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps : List Place}
    {T : List Key} {wid : Bool} (hM : MWorld nodes ctx w wid G W heap ps T)
    (hS : HeapStep nodes heap heap') (hs : CellsSmall heap') :
    MStep nodes ctx w wid G W heap ps T W heap' ps T ∧ wl W heap' ps T ≤ wl W heap ps T + 2 := by
  obtain ⟨hS1, hl1⟩ := stpR_heap hM.rep hS
  refine ⟨cStep_of_stpR hM hS1 (fun _ => hs), ?_⟩
  unfold wl
  omega

/-- The list operands of a form: of `and`, `or`, the branches of `choose`. -/
def formLen : Expr → Nat
  | .and es => es.length
  | .or es => es.length
  | .choose _ bl _ => bl.length
  | _ => 0

/-- **The bound of `form_set`** on the measure of the world. -/
noncomputable def formB (gE g : Nat → Nat) (D : Finset Place) (x : Expr) (n : Nat) : Nat :=
  projB gE g D n + (mF gE g D)^[1 + 2 * formLen x] n

theorem grows_formB {gE g : Nat → Nat} (hgE : Monotone gE) (hg : Grows g) (D : Finset Place)
    (x : Expr) : Grows (formB gE g D x) := by
  have hP := grows_projB hgE hg D
  have hI := grows_iterate (grows_mF hgE hg D) (1 + 2 * formLen x)
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · unfold formB
    have := hP.1 hab
    have := hI.1 hab
    omega
  · unfold formB
    have := hP.2 n
    omega

/-- What `form_set` gives at the place `π`, from the world `W`, below the bound `B`. -/
def FPost (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) (A : Annotations)
    (G : List Key → Prop) (B : Nat) (ms : eval.query.machine.Musts) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (T : List Key) (π : Place)
    (wanted : alloc.vec.Vec eval.outcome.Place)
    (r : core.result.Result eval.query.machine.KeySet eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap × alloc.vec.Vec eval.outcome.Place) : Prop :=
  ∃ ps' T', MStep nodes ctx w false G W heap ps T r.2.1 r.2.2.1 ps' T' ∧
    MustsRep r.2.2.1 w A ps' ms ∧ wl r.2.1 r.2.2.1 ps' T' ≤ B ∧
    (∀ s, r.1 = .Ok s → r.2.2.2 = wanted ∧
      KSet r.2.2.1 s (formSet w (mustSet w A) π.frame π.expr)) ∧
    (∀ y, r.1 = .Err y → GetErr nodes w r.2.1 r.2.2.1 ps' T' ms (MustNeeds w π) y ∧
      ∃ extra, r.2.2.2.val = wanted.val ++ extra ∧ extra.length ≤ B ∧
        ∀ z ∈ extra, GetErr nodes w r.2.1 r.2.2.1 ps' T' ms (MustNeeds w π) z)

/-- A form with no key. -/
theorem fpost_none {B : Nat} {ms : eval.query.machine.Musts} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {π : Place}
    {wanted : alloc.vec.Vec eval.outcome.Place} (hM : MWorld nodes ctx w false G W heap ps T)
    (hms : MustsRep heap w A ps ms) (hB : wl W heap ps T ≤ B)
    (hS : formSet w (mustSet w A) π.frame π.expr = ∅) :
    (do
      let ks ← eval.query.machine.KeySet.none
      ok (core.result.Result.Ok ks, W, heap, wanted)) ⦃
      FPost nodes ctx w A G B ms W heap ps T π wanted ⦄ := by
  refine spec_bind (ks_none_spec heap) ?_
  intro ks hks
  rw [spec_ok]
  refine ⟨ps, T, MStep.refl hM, hms, hB, fun s hs => ?_, fun y hy => nomatch hy⟩
  cases hs
  rw [hS]
  exact ⟨rfl, hks⟩

/-- A form whose set is that of one place it needs, read by `get`. -/
theorem fpost_get {B : Nat} {ms : eval.query.machine.Musts} {W W1 : eval.query.world.World}
    {heap heap1 : eval.heap.Heap} {ps ps1 : List Place} {T T1 : List Key} {π σ : Place}
    {wanted : alloc.vec.Vec eval.outcome.Place}
    {r : core.result.Result eval.query.machine.KeySet eval.outcome.Place}
    (hst : MStep nodes ctx w false G W heap ps T W1 heap1 ps1 T1)
    (hms : MustsRep heap1 w A ps1 ms) (hB : wl W1 heap1 ps1 T1 ≤ B)
    (hok : ∀ s, r = .Ok s → KSet heap1 s (mustSet w A σ))
    (herr : ∀ x, r = .Err x → GetErr nodes w W1 heap1 ps1 T1 ms (· = σ) x)
    (hS : formSet w (mustSet w A) π.frame π.expr = mustSet w A σ) (hn : MustNeeds w π σ) :
    FPost nodes ctx w A G B ms W heap ps T π wanted (r, W1, heap1, wanted) := by
  refine ⟨ps1, T1, hst, hms, hB, fun s hs => ⟨rfl, ?_⟩, fun y hy => ⟨?_, [], by simp, by simp,
    fun z hz => nomatch hz⟩⟩
  · rw [hS]
    exact hok s hs
  · exact getErr_imp (fun σ' h => by rw [h]; exact hn) (herr y hy)

/-- A form whose set is that of one place it needs, read by `get` after a step from `W0`. -/
theorem fpost_get_run {gE : Nat → Nat} {Ask : List Key → Place → Prop} {D : Finset Place}
    (hwe : WfExprs nodes) (hens : ∀ σ, EnsureAt nodes ctx w A false gE G Ask D σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {B : Nat} {ms : eval.query.machine.Musts} {W0 W : eval.query.world.World}
    {heap0 heap : eval.heap.Heap} {ps0 ps : List Place} {T0 T : List Key} {π σ : Place}
    {q : eval.outcome.Place} {wanted : alloc.vec.Vec eval.outcome.Place}
    (hst0 : MStep nodes ctx w false G W0 heap0 ps0 T0 W heap ps T)
    (hms : MustsRep heap w A ps ms) (hq : PlaceRep nodes heap q σ) (hn : MustNeeds w π σ)
    (hS : formSet w (mustSet w A) π.frame π.expr = mustSet w A σ)
    (hAsk : ∀ T', T0 <+: T' → G T' → ∀ σ, MustNeeds w π σ → Ask T' σ)
    (hB : canF gE D (wl W heap ps T) ≤ B) (hroom : B + 2 ≤ Usize.max) :
    (do
      let (r, world1, heap1) ← eval.query.machine.Musts.get ms W heap q
      ok (r, world1, heap1, wanted)) ⦃
      FPost nodes ctx w A G B ms W0 heap0 ps0 T0 π wanted ⦄ := by
  refine spec_bind (musts_get_spec hwe (hens σ) hst0.state hms hq
    (hAsk T hst0.tpre hst0.state.run σ hn) (by omega)) ?_
  rintro ⟨r, W1, heap1⟩ ⟨ps1, T1, π', hst1, hdone, hms1, hwl1, hok, herr⟩
  dsimp only at hst1 hdone hms1 hwl1 hok herr
  have hst := hst0.trans hst1
  show (ok (r, W1, heap1, wanted) : Result _) ⦃ _ ⦄
  rw [spec_ok]
  refine fpost_get hst hms1 (hwl1.trans hB) (fun s hs => ?_) (fun y hy => ?_) hS hn
  · rw [hcan T1 σ π' hst.state.run (hAsk T1 hst.tpre hst.state.run σ hn) hdone]
    exact hok s hs
  · obtain ⟨c, hpr, hc, hk, hcc⟩ := herr y hy
    exact ⟨c, σ, π', rfl, hdone, hpr, hc, hk, hcc⟩

/-- The place of a thunk, its set by `get` when pending, no key when ready. -/
theorem fpost_pending {gE : Nat → Nat} {Ask : List Key → Place → Prop} {D : Finset Place}
    (hwe : WfExprs nodes) (hens : ∀ σ, EnsureAt nodes ctx w A false gE G Ask D σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {B : Nat} {ms : eval.query.machine.Musts} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {π : Place} {t : Usize}
    {Tk : Thunk} {wanted : alloc.vec.Vec eval.outcome.Place}
    (hM : MWorld nodes ctx w false G W heap ps T) (hms : MustsRep heap w A ps ms)
    (htr : ThunkRep nodes heap t.val Tk)
    (hP : ∀ y Φ', Tk = .pending y Φ' →
      formSet w (mustSet w A) π.frame π.expr = mustSet w A ⟨Φ', y⟩ ∧ MustNeeds w π ⟨Φ', y⟩)
    (hR : ∀ v, Tk = .ready v → formSet w (mustSet w A) π.frame π.expr = ∅)
    (hAsk : ∀ T', T <+: T' → G T' → ∀ σ, MustNeeds w π σ → Ask T' σ)
    (hx0 : wl W heap ps T ≤ B) (hB : canF gE D (wl W heap ps T) ≤ B) (hroom : B + 2 ≤ Usize.max) :
    (do
      let o1 ← eval.query.machine.pending_place heap t
      match o1 with
      | none =>
        let ks ← eval.query.machine.KeySet.none
        ok (core.result.Result.Ok ks, W, heap, wanted)
      | some q =>
        let (r, world1, heap1) ← eval.query.machine.Musts.get ms W heap q
        ok (r, world1, heap1, wanted)) ⦃
      FPost nodes ctx w A G B ms W heap ps T π wanted ⦄ := by
  refine spec_bind (pending_place_spec htr) ?_
  intro o1 ho1
  cases Tk with
  | ready v =>
    subst ho1
    exact fpost_none hM hms hx0 (hR v rfl)
  | pending y Φ' =>
    obtain ⟨q, rfl, hq⟩ := ho1
    obtain ⟨hS, hn⟩ := hP y Φ' rfl
    exact fpost_get_run hwe hens hcan (MStep.refl hM) hms hq hn hS hAsk hB hroom

end Lemma.Link.QueryMust
