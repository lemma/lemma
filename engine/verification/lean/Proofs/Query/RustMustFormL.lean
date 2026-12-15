module
public import Proofs.Machine.BytesChains
public import Proofs.Query.RustMustProjectSetL
public import Proofs.Query.RustMustForm

/-! Route B, layer 6 (rd-run-19): **what `form_set` gives, in the ledger** (`FPostL`): no bound on
the world; the places wanted added are at most `nd π` (rd-run-23). -/

@[expose] public section

open Classical Lemma.Machine Lemma.Ir.Room

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.RoomLedger Lemma.Ir.Record

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {G : List Key → Prop}

/-- Both buffers built before the binder's position is checked. -/
def PositionsAt (h : eval.heap.Heap) (frame : Usize) (positions : alloc.vec.Vec Usize) : Prop :=
  eval.cells.frame_positions h frame = ok positions ∧
  ∃ binds, eval.cells.frame_binds h frame = ok binds ∧
    eval.cells.frame_positions_loop binds (alloc.vec.Vec.new _) 0#usize = ok positions ∧
    GraphRoom binds.val.length bindBytes ∧ GraphRoom positions.val.length idBytes

theorem positionsAt {W h ps T} {f : Usize} {Φ positions}
    (state : MWorldL nodes Λ ctx w false G W h ps T)
    (fr : FrameRep nodes h f.val Φ)
    (call : eval.cells.frame_positions h f = ok positions) : PositionsAt h f positions := by
  have room := state.small_le
  obtain ⟨bs,read,rep⟩ := spec_imp_exists (s1_frame_binds (f := f) state.wf (by omega) fr)
  refine ⟨call,bs,read,?_⟩
  unfold eval.cells.frame_positions at call
  rw [read,bind_ok] at call
  obtain ⟨v,run,items⟩ := spec_imp_exists
    (Apply.frame_positions_loop_spec bs (alloc.vec.Vec.new _) 0#usize (by simp) (by simp))
  cases Result.ok_injective (call.symm.trans run)
  have size : positions.val.length ≤ Φ.bound.length := by simpa [items] using rep.length_eq.le
  have bytes := mustHeap state
  exact ⟨call,graphRoom (frame_binders_fit state.wf bytes fr rep.length_eq.le) (by decide),
    graphRoom (VecFits.mono (frame_items_fit state.wf bytes fr size) le_rfl (by decide)) (by decide)⟩

/-- Which thunk the generated code tests before calling pending_place. -/
inductive ThunkAt (h : eval.heap.Heap) (frame inst : Usize) : ir.program.Node → Usize → Prop where
  | argument {l fb t} : eval.cells.instance_argument h inst l = ok (some t) →
      ThunkAt h frame inst (.Given l fb) t
  | binder {k t v i} : PositionsAt h frame v → eval.cells.frame_binder h frame k = ok (some t) →
      v.val[k.val]? = some i → (i != 0#usize) = true → ThunkAt h frame inst (.Binder k) t

inductive EmptyAt (W : eval.query.world.World) (h : eval.heap.Heap) (frame inst : Usize) :
    ir.program.Node → Prop where
  | plain {n : ir.program.Node} : (match n with
      | .Given .. | .Name .. | .Binder .. | .Choose .. | .Project .. | .Violate .. => False
      | .And es | .Or es => es.val = []
      | _ => True) → EmptyAt W h frame inst n
  | ready {n t} : ThunkAt h frame inst n t → eval.query.machine.pending_place h t = ok none →
      EmptyAt W h frame inst n
  | fallback {l fb} : eval.cells.instance_argument h inst l = ok none →
      EmptyAt W h frame inst (.Given l (some fb))
  | zero {l path} : eval.cells.instance_argument h inst l = ok none →
      eval.cells.instance_path h inst = ok path → eval.query.canon.has_zero h path = ok true →
      EmptyAt W h frame inst (.Given l none)
  | absent {d l} : eval.cells.instance_definition h inst = ok d → W.ctx.member d l = ok none →
      EmptyAt W h frame inst (.Name l)
  | unbound {k v} : PositionsAt h frame v → eval.cells.frame_binder h frame k = ok none →
      EmptyAt W h frame inst (.Binder k)
  | hidden {k t v i} : PositionsAt h frame v → eval.cells.frame_binder h frame k = ok (some t) →
      v.val[k.val]? = some i → (i != 0#usize) = false → EmptyAt W h frame inst (.Binder k)

inductive ReadAt (W : eval.query.world.World) (h : eval.heap.Heap) (frame inst : Usize) :
    ir.program.Node → eval.outcome.Place → eval.heap.Heap → Prop where
  | pending {n t q} : ThunkAt h frame inst n t → eval.query.machine.pending_place h t = ok (some q) →
      ReadAt W h frame inst n q h
  | name {d l m q hx} : eval.cells.instance_definition h inst = ok d →
      W.ctx.member d l = ok (some m) → eval.cells.member_place h inst l m.expr = ok (q,hx) →
      Machine.GlobalBytes.MemberPlaceWrite h inst l m.expr q hx →
      ReadAt W h frame inst (.Name l) q hx

/-- Dispatch is indexed by the actual node and frame, including on an
early return. In particular a finite empty result can still be a cache hit. -/
inductive FormPath (ms : eval.query.machine.Musts) (W : eval.query.world.World)
    (h : eval.heap.Heap) (wanted : alloc.vec.Vec eval.outcome.Place) (frame inst : Usize) :
    ir.program.Node → KeyAnswer → eval.query.world.World → eval.heap.Heap →
    alloc.vec.Vec eval.outcome.Place → Prop where
  | empty {n s} : EmptyAt W h frame inst n → eval.query.machine.KeySet.none = ok s → StoredKeys s →
      FormPath ms W h wanted frame inst n (.Ok s) W h wanted
  | all {a b c} : FormPath ms W h wanted frame inst (.Violate a b c) (.Ok .All) W h wanted
  | given {l path first id b s hv} : eval.cells.instance_argument h inst l = ok none →
      eval.cells.instance_path h inst = ok path → eval.query.canon.has_zero h path = ok false →
      eval.query.table.IdSet.new = ok first → Machine.GlobalBytes.PathWrite h path (.Label l) id hv →
      first.insert id = ok (b,s) → StoredKeys (.Keys s) →
      FormPath ms W h wanted frame inst (.Given l none) (.Ok (.Keys s)) W hv wanted
  | read {n hx q r V hv} : ReadAt W h frame inst n q hx → HeapExtends h hx → LookupAt ms W hx q r V hv →
      FormPath ms W h wanted frame inst n r V hv wanted
  | junction {n es r V hv} : (n = ir.program.Node.And es ∨ n = .Or es) → es.val ≠ [] →
      ms.inter_of W h frame es.deref = ok (r,V,hv) → InterPath ms frame es.deref W h r V hv →
      FormPath ms W h wanted frame inst n r V hv wanted
  | choose {d bs ty r V hv} : ms.choose_set W h frame d (alloc.vec.Vec.deref bs) = ok (r,V,hv) →
      ChoosePath ms frame d bs.deref W h r V hv →
      FormPath ms W h wanted frame inst (.Choose d bs ty) r V hv wanted
  | project {e l ds ty r V hv more} : ms.project_set W h frame e l wanted = ok (r,V,hv,more) →
      ProjectionPath ms W h frame e l wanted r V hv more →
      FormPath ms W h wanted frame inst (.Project e l ds ty) r V hv more

/-- What `form_set` gives at the place `π`, from the world `W`, in the ledger. -/
def FPostL (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (A : Annotations) (G : List Key → Prop) (ms : eval.query.machine.Musts)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (frame inst : Usize) (n : ir.program.Node) (π : Place) (wanted : alloc.vec.Vec eval.outcome.Place)
    (r : core.result.Result eval.query.machine.KeySet eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap × alloc.vec.Vec eval.outcome.Place) : Prop :=
  (wanted.val = [] → FormPath ms W heap wanted frame inst n r.1 r.2.1 r.2.2.1 r.2.2.2) ∧
  ∃ ps' T', MustStepL nodes Λ ctx w false G W heap ps T r.2.1 r.2.2.1 ps' T' ∧
    MustsRep r.2.2.1 w A ps' ms ∧
    (∀ s, r.1 = .Ok s → r.2.2.2 = wanted ∧
      KSet r.2.2.1 s (formSet w (mustSet w A) π.frame π.expr)) ∧
    (∀ y, r.1 = .Err y → GetErrAt nodes w r.2.2.1 ps' T' ms (FinishedCanon r.2.1) (MustNeeds w π) y ∧
      ∃ extra, r.2.2.2.val = wanted.val ++ extra ∧ extra.length ≤ nd w π ∧
        ∀ z ∈ extra, GetErrAt nodes w r.2.2.1 ps' T' ms (FinishedCanon r.2.1) (MustNeeds w π) z)

variable {frame inst : Usize} {n : ir.program.Node}

/-- A form with no key. -/
theorem fpost_noneL {ms : eval.query.machine.Musts} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {π : Place}
    {wanted : alloc.vec.Vec eval.outcome.Place} (hM : MWorldL nodes Λ ctx w false G W heap ps T)
    (hms : MustsRep heap w A ps ms)
    (why : EmptyAt W heap frame inst n) (hS : formSet w (mustSet w A) π.frame π.expr = ∅) :
    (do
      let ks ← eval.query.machine.KeySet.none
      ok (core.result.Result.Ok ks, W, heap, wanted)) ⦃
      FPostL nodes Λ ctx w A G ms W heap ps T frame inst n π wanted ⦄ := by
  refine spec_bind (with_call (ks_none_spec heap)) ?_
  rintro ks ⟨new,hks⟩
  rw [spec_ok]
  refine ⟨fun _ => .empty why new (emptyKeys hM new hks),ps, T, MustStepL.refl hM, hms, fun s hs => ?_, fun y hy => nomatch hy⟩
  cases hs
  rw [hS]
  exact ⟨rfl, hks⟩

/-- A form whose set is that of one place it needs, read by `get`. -/
theorem fpost_getL {ms : eval.query.machine.Musts} {W W1 : eval.query.world.World}
    {heap heap1 : eval.heap.Heap} {ps ps1 : List Place} {T T1 : List Key} {π σ : Place}
    {wanted : alloc.vec.Vec eval.outcome.Place}
    {r : core.result.Result eval.query.machine.KeySet eval.outcome.Place}
    (path : FormPath ms W heap wanted frame inst n r W1 heap1 wanted)
    (hst : MustStepL nodes Λ ctx w false G W heap ps T W1 heap1 ps1 T1)
    (hms : MustsRep heap1 w A ps1 ms)
    (hok : ∀ s, r = .Ok s → KSet heap1 s (mustSet w A σ))
    (herr : ∀ x, r = .Err x → GetErrAt nodes w heap1 ps1 T1 ms (FinishedCanon W1) (· = σ) x)
    (hS : formSet w (mustSet w A) π.frame π.expr = mustSet w A σ) (hn : MustNeeds w π σ) :
    FPostL nodes Λ ctx w A G ms W heap ps T frame inst n π wanted (r, W1, heap1, wanted) := by
  refine ⟨fun _ => path,ps1, T1, hst, hms, fun s hs => ⟨rfl, ?_⟩, fun y hy => ⟨?_, [], by simp, by simp,
    fun z hz => nomatch hz⟩⟩
  · rw [hS]
    exact hok s hs
  · exact getErr_imp (fun σ' h => by rw [h]; exact hn) (herr y hy)

/-- A form whose set is that of one place it needs, read by `get` after a step from `W0`. -/
theorem fpost_get_runL {Ask : List Key → Place → Prop} (hwe : WfExprs nodes)
    (hens : ∀ σ, EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A false Λ.SD G Ask σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {ms : eval.query.machine.Musts} (cache : CacheKeys ms.sets) {W : eval.query.world.World}
    {heap0 heap : eval.heap.Heap} {ps0 ps : List Place} {T0 T : List Key} {π σ : Place}
    {q : eval.outcome.Place} {wanted : alloc.vec.Vec eval.outcome.Place}
    (source : ReadAt W heap0 frame inst n q heap)
    (hst0 : MustStepL nodes Λ ctx w false G W heap0 ps0 T0 W heap ps T)
    (hms : MustsRep heap w A ps ms) (hq : PlaceRep nodes heap q σ) (hn : MustNeeds w π σ)
    (hS : formSet w (mustSet w A) π.frame π.expr = mustSet w A σ)
    (hAsk : ∀ T', T0 <+: T' → G T' → ∀ σ, MustNeeds w π σ → Ask T' σ) :
    (do
      let (r, world1, heap1) ← eval.query.machine.Musts.get ms W heap q
      ok (r, world1, heap1, wanted)) ⦃
      FPostL nodes Λ ctx w A G ms W heap0 ps0 T0 frame inst n π wanted ⦄ := by
  refine spec_bind (with_call (musts_get_specL hwe (hens σ) hst0.stateL hms hq
    (hAsk T hst0.tpre hst0.state.run σ hn))) ?_
  rintro ⟨r, W1, heap1⟩ ⟨get,ps1, T1, π', hst1, -, hdone, hms1, hok, herr⟩
  dsimp only at hst1 hdone hms1 hok herr
  have hst := hst0.trans hst1
  show (ok (r, W1, heap1, wanted) : Result _) ⦃ _ ⦄
  rw [spec_ok]
  refine fpost_getL (.read source hst0.ext (lookupAt cache get)) hst hms1 (fun s hs => ?_) (fun y hy => ?_) hS hn
  · rw [hcan T1 σ π' hst.state.run (hAsk T1 hst.tpre hst.state.run σ hn) hdone]
    exact hok s hs
  · obtain ⟨c, hpr, hc, hk, hcc⟩ := herr y hy
    exact ⟨c, σ, π', rfl, hdone, hpr, hc, hk, hcc⟩

/-- The place of a thunk, its set by `get` when pending, no key when ready. -/
theorem fpost_pendingL {Ask : List Key → Place → Prop} (hwe : WfExprs nodes)
    (hens : ∀ σ, EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A false Λ.SD G Ask σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {ms : eval.query.machine.Musts} (cache : CacheKeys ms.sets) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {π : Place} {t : Usize}
    {Tk : Thunk} {wanted : alloc.vec.Vec eval.outcome.Place}
    (hM : MWorldL nodes Λ ctx w false G W heap ps T) (hms : MustsRep heap w A ps ms)
    (src : ThunkAt heap frame inst n t) (htr : ThunkRep nodes heap t.val Tk)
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
      FPostL nodes Λ ctx w A G ms W heap ps T frame inst n π wanted ⦄ := by
  refine spec_bind (with_call (pending_place_spec htr)) ?_
  rintro o1 ⟨check,ho1⟩
  cases Tk with
  | ready v =>
    subst ho1
    exact fpost_noneL hM hms (.ready src check) (hR v rfl)
  | pending y Φ' =>
    obtain ⟨q, rfl, hq⟩ := ho1
    obtain ⟨hS, hn⟩ := hP y Φ' rfl
    exact fpost_get_runL hwe hens hcan cache (.pending src check) (MustStepL.refl hM) hms hq hn hS hAsk

end Lemma.Link.QueryMust
