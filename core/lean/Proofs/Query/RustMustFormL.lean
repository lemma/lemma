module
public import Proofs.Query.RustMustProjectSetL
public import Proofs.Query.RustMustForm

/-! Route B, layer 6 (rd-run-19): **what `form_set` gives, in the ledger** (`FPostL`): no bound on
the world; the places wanted added are at most `nd π` (rd-run-23). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.RoomLedger Lemma.Ir.Record

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {G : List Key → Prop}

/-- What `form_set` gives at the place `π`, from the world `W`, in the ledger. -/
def FPostL (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (A : Annotations) (G : List Key → Prop) (ms : eval.query.machine.Musts)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (π : Place) (wanted : alloc.vec.Vec eval.outcome.Place)
    (r : core.result.Result eval.query.machine.KeySet eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap × alloc.vec.Vec eval.outcome.Place) : Prop :=
  ∃ ps' T', MustStepL nodes Λ ctx w false G W heap ps T r.2.1 r.2.2.1 ps' T' ∧
    MustsRep r.2.2.1 w A ps' ms ∧
    (∀ s, r.1 = .Ok s → r.2.2.2 = wanted ∧
      KSet r.2.2.1 s (formSet w (mustSet w A) π.frame π.expr)) ∧
    (∀ y, r.1 = .Err y → GetErrAt nodes w r.2.2.1 ps' T' ms (FinishedCanon r.2.1) (MustNeeds w π) y ∧
      ∃ extra, r.2.2.2.val = wanted.val ++ extra ∧ extra.length ≤ nd w π ∧
        ∀ z ∈ extra, GetErrAt nodes w r.2.2.1 ps' T' ms (FinishedCanon r.2.1) (MustNeeds w π) z)

/-- A form with no key. -/
theorem fpost_noneL {ms : eval.query.machine.Musts} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {π : Place}
    {wanted : alloc.vec.Vec eval.outcome.Place} (hM : MWorldL nodes Λ ctx w false G W heap ps T)
    (hms : MustsRep heap w A ps ms)
    (hS : formSet w (mustSet w A) π.frame π.expr = ∅) :
    (do
      let ks ← eval.query.machine.KeySet.none
      ok (core.result.Result.Ok ks, W, heap, wanted)) ⦃
      FPostL nodes Λ ctx w A G ms W heap ps T π wanted ⦄ := by
  refine spec_bind (ks_none_spec heap) ?_
  intro ks hks
  rw [spec_ok]
  refine ⟨ps, T, MustStepL.refl hM, hms, fun s hs => ?_, fun y hy => nomatch hy⟩
  cases hs
  rw [hS]
  exact ⟨rfl, hks⟩

/-- A form whose set is that of one place it needs, read by `get`. -/
theorem fpost_getL {ms : eval.query.machine.Musts} {W W1 : eval.query.world.World}
    {heap heap1 : eval.heap.Heap} {ps ps1 : List Place} {T T1 : List Key} {π σ : Place}
    {wanted : alloc.vec.Vec eval.outcome.Place}
    {r : core.result.Result eval.query.machine.KeySet eval.outcome.Place}
    (hst : MustStepL nodes Λ ctx w false G W heap ps T W1 heap1 ps1 T1)
    (hms : MustsRep heap1 w A ps1 ms)
    (hok : ∀ s, r = .Ok s → KSet heap1 s (mustSet w A σ))
    (herr : ∀ x, r = .Err x → GetErrAt nodes w heap1 ps1 T1 ms (FinishedCanon W1) (· = σ) x)
    (hS : formSet w (mustSet w A) π.frame π.expr = mustSet w A σ) (hn : MustNeeds w π σ) :
    FPostL nodes Λ ctx w A G ms W heap ps T π wanted (r, W1, heap1, wanted) := by
  refine ⟨ps1, T1, hst, hms, fun s hs => ⟨rfl, ?_⟩, fun y hy => ⟨?_, [], by simp, by simp,
    fun z hz => nomatch hz⟩⟩
  · rw [hS]
    exact hok s hs
  · exact getErr_imp (fun σ' h => by rw [h]; exact hn) (herr y hy)

/-- A form whose set is that of one place it needs, read by `get` after a step from `W0`. -/
theorem fpost_get_runL {Ask : List Key → Place → Prop} (hwe : WfExprs nodes)
    (hens : ∀ σ, EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A false Λ.SD G Ask σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {ms : eval.query.machine.Musts} {W0 W : eval.query.world.World}
    {heap0 heap : eval.heap.Heap} {ps0 ps : List Place} {T0 T : List Key} {π σ : Place}
    {q : eval.outcome.Place} {wanted : alloc.vec.Vec eval.outcome.Place}
    (hst0 : MustStepL nodes Λ ctx w false G W0 heap0 ps0 T0 W heap ps T)
    (hms : MustsRep heap w A ps ms) (hq : PlaceRep nodes heap q σ) (hn : MustNeeds w π σ)
    (hS : formSet w (mustSet w A) π.frame π.expr = mustSet w A σ)
    (hAsk : ∀ T', T0 <+: T' → G T' → ∀ σ, MustNeeds w π σ → Ask T' σ) :
    (do
      let (r, world1, heap1) ← eval.query.machine.Musts.get ms W heap q
      ok (r, world1, heap1, wanted)) ⦃
      FPostL nodes Λ ctx w A G ms W0 heap0 ps0 T0 π wanted ⦄ := by
  refine spec_bind (musts_get_specL hwe (hens σ) hst0.stateL hms hq
    (hAsk T hst0.tpre hst0.state.run σ hn)) ?_
  rintro ⟨r, W1, heap1⟩ ⟨ps1, T1, π', hst1, -, hdone, hms1, hok, herr⟩
  dsimp only at hst1 hdone hms1 hok herr
  have hst := hst0.trans hst1
  show (ok (r, W1, heap1, wanted) : Result _) ⦃ _ ⦄
  rw [spec_ok]
  refine fpost_getL hst hms1 (fun s hs => ?_) (fun y hy => ?_) hS hn
  · rw [hcan T1 σ π' hst.state.run (hAsk T1 hst.tpre hst.state.run σ hn) hdone]
    exact hok s hs
  · obtain ⟨c, hpr, hc, hk, hcc⟩ := herr y hy
    exact ⟨c, σ, π', rfl, hdone, hpr, hc, hk, hcc⟩

/-- The place of a thunk, its set by `get` when pending, no key when ready. -/
theorem fpost_pendingL {Ask : List Key → Place → Prop} (hwe : WfExprs nodes)
    (hens : ∀ σ, EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A false Λ.SD G Ask σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {ms : eval.query.machine.Musts} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {π : Place} {t : Usize}
    {Tk : Thunk} {wanted : alloc.vec.Vec eval.outcome.Place}
    (hM : MWorldL nodes Λ ctx w false G W heap ps T) (hms : MustsRep heap w A ps ms)
    (htr : ThunkRep nodes heap t.val Tk)
    (hP : ∀ y Φ', Tk = .pending y Φ' →
      formSet w (mustSet w A) π.frame π.expr = mustSet w A ⟨Φ', y⟩ ∧ MustNeeds w π ⟨Φ', y⟩)
    (hR : ∀ v, Tk = .ready v → formSet w (mustSet w A) π.frame π.expr = ∅)
    (hAsk : ∀ T', T <+: T' → G T' → ∀ σ, MustNeeds w π σ → Ask T' σ) :
    (do
      let o1 ← eval.query.machine.pending_place heap t
      match o1 with
      | none =>
        let ks ← eval.query.machine.KeySet.none
        ok (core.result.Result.Ok ks, W, heap, wanted)
      | some q =>
        let (r, world1, heap1) ← eval.query.machine.Musts.get ms W heap q
        ok (r, world1, heap1, wanted)) ⦃
      FPostL nodes Λ ctx w A G ms W heap ps T π wanted ⦄ := by
  refine spec_bind (pending_place_spec htr) ?_
  intro o1 ho1
  cases Tk with
  | ready v =>
    subst ho1
    exact fpost_noneL hM hms (hR v rfl)
  | pending y Φ' =>
    obtain ⟨q, rfl, hq⟩ := ho1
    obtain ⟨hS, hn⟩ := hP y Φ' rfl
    exact fpost_get_runL hwe hens hcan (MustStepL.refl hM) hms hq hn hS hAsk

end Lemma.Link.QueryMust
