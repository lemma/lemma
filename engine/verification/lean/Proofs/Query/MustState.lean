module

public import Proofs.Query.WorldRounds
public import Proofs.Query.MustNeeds
public import Proofs.Query.RustMustSet
public import Proofs.Query.WorldSupplies
public import Proofs.QueryCutRounds

/-! **The state of `must`** (`machine.rs`, `Musts`): the world of the requests that a plan may accept,
with nothing under way (`WState`), and the sets and flags that `must` holds by the ids of the places
(`MState`). `Musts::get` gives the set of a place that has one, or that is under way and below a row that
a request may yet give; else it asks for the place (`get_spec`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.MustLoop

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
open Lemma.Ir.MustRule Lemma.Ir.Possible
open Lemma.Link.QueryMust (KSet kSet_mono ks_copy_spec ks_union_spec ks_inter_spec ks_none_spec)
open Lemma.Link.WorldId (from_err world_id_core getElem?_rep_false)

/-- The context of `c` with the request that supplies nothing. -/
abbrev bare (c : Ctx) : Ctx := { c with req := fun _ => none }

/-- The world of the first round over the requests that a plan may accept. -/
noncomputable abbrev base (c : Ctx) (dp : Nat) : Late.World :=
  Late.round c dp (fun _ _ => False) fun _ _ => False

/-- A good place of the rounds. -/
abbrev Gd (c : Ctx) (dp : Nat) (π : Place) : Prop := Late.GoodP (base c dp) c.ann π

variable {nodes : List ir.program.Node} {c : Ctx} {dp : Nat}

/-! ## The world -/

/-- **The world of the Rust in `must`**: it stands for the world of a round whose table is settled. -/
structure WState (nodes : List ir.program.Node) (c : Ctx) (dp : Nat) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) : Prop where
  ex : ∃ w, Stage (bare c) w ∧ w.cut ∧ WorldRep nodes (bare c) w W heap ps ∧
    Calm (bare c) dp w (Done W ps)
  wf : WfHeap nodes heap

theorem WState.good {w : Late.World} {C : Place → Prop} (hC : Calm (bare c) dp w C) (hc : w.cut)
    (π : Place) : Late.GoodP w c.ann π ↔ Gd c dp π := by
  obtain ⟨O, E, rfl, -⟩ := hC hc
  exact Iff.rfl

theorem WState.rank {w : Late.World} {C : Place → Prop} (hC : Calm (bare c) dp w C) (hc : w.cut)
    (π : Place) : μ w c.ann π = μ (base c dp) c.ann π := by
  obtain ⟨O, E, rfl, -⟩ := hC hc
  rfl

variable {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

theorem hstep_refl (hwf : WfHeap nodes heap) : HStep nodes W heap ps W heap ps :=
  ⟨heapExtends_refl _, hwf, rfl, rfl, List.prefix_refl _, List.prefix_refl _, fun _ h => h⟩

/-- **`World::id`**, also for a place that is not good. -/
theorem id_spec (hW : WState nodes c dp W heap ps) {p : eval.outcome.Place} {ρ : Place}
    (hp : PlaceRep nodes heap p ρ) :
    eval.query.world.World.id W p ⦃ r => ∃ ps', WState nodes c dp r.2 heap ps' ∧
      HStep nodes W heap ps r.2 heap ps' ∧ match r.1 with
      | .Ok id => ps'[id.val]? = some ρ
      | .Err s => s = .Index ⦄ := by
  obtain ⟨⟨w, hS, hc, hW, hC⟩, hwf⟩ := hW
  refine spec_mono (world_id_core hW.toWorldCore hp) ?_
  rintro ⟨r, W1⟩ ⟨ps1, n, hpre, hlen, hW1, he, hf, hwt, -, hask, -, hr⟩
  dsimp only at hW1 he hf hwt hask hr ⊢
  have hst1 : HStep nodes W heap ps W1 heap ps1 :=
    ⟨heapExtends_refl _, hwf, by rw [he], by rw [he], hpre, by rw [he],
      fun i hi => by rw [hf]; exact getElem?_app_false hi⟩
  have hdone : Done W1 ps1 = Done W ps := by
    funext σ
    refine propext ⟨fun ⟨i, h1, h2⟩ => ?_, fun ⟨i, h1, h2⟩ => ⟨i, QueryWays.pre_get hpre h1,
      hst1.finished i h2⟩⟩
    rw [hf] at h2
    obtain ⟨hl, h2⟩ := getElem?_rep_false h2
    exact ⟨i, QueryWays.pre_get_lt hpre (by rw [← hW.finishedLen]; exact hl) h1, h2⟩
  refine ⟨ps1, ⟨⟨w, hS, hc, { hW1 with idle := ⟨fun b hb => ?_, by rw [he]; exact hW.idle.2.1,
    by rw [he]; exact hW.idle.2.2.1, fun v hv => ?_⟩ }, by rw [hdone]; exact hC⟩, hwf⟩, hst1, hr⟩
  · rw [hwt] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hW.idle.1 b hb
    · exact (List.mem_replicate.mp hb).2
  · rw [hask] at hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hW.idle.2.2.2 v hv
    · rw [(List.mem_replicate.mp hv).2]; simp [alloc.vec.Vec.new]

/-- `World::rule_id`. -/
theorem rule_id_spec (hW : WState nodes c dp W heap ps) {p : eval.outcome.Place} {ρ : Place}
    (hp : PlaceRep nodes heap p ρ) :
    eval.query.world.World.rule_id W p ⦃ r => ∃ ps', WState nodes c dp r.2 heap ps' ∧
      HStep nodes W heap ps r.2 heap ps' ∧ match r.1 with
      | .Ok id => ps'[id.val]? = some ρ
      | .Err h => h = .Stop .Index ⦄ := by
  unfold eval.query.world.World.rule_id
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
theorem WState.grow (hW : WState nodes c dp W heap ps) {heap' : eval.heap.Heap}
    (hext : HeapExtends heap heap') (hwf : WfHeap nodes heap') (hsm : CellsSmall heap') :
    WState nodes c dp W heap' ps ∧ HStep nodes W heap ps W heap' ps := by
  obtain ⟨⟨w, hS, hc, hW, hC⟩, -⟩ := hW
  exact ⟨⟨⟨w, hS, hc, WorldMono.worldRep_mono hW hext hwf hsm, hC⟩, hwf⟩,
    hext, hwf, rfl, rfl, List.prefix_refl _, List.prefix_refl _, fun _ h => h⟩

theorem WState.small (hW : WState nodes c dp W heap ps) : CellsSmall heap := by
  obtain ⟨⟨w, -, -, hW, -⟩, -⟩ := hW
  exact hW.small

theorem WState.nodesEq (hW : WState nodes c dp W heap ps) : W.ctx.program.exprs.nodes.val = nodes := by
  obtain ⟨⟨w, -, -, hW, -⟩, -⟩ := hW
  exact hW.nodesEq

theorem WState.exprs (hW : WState nodes c dp W heap ps) : WfExprs nodes := by
  obtain ⟨⟨w, -, -, hW, -⟩, -⟩ := hW
  rw [← hW.nodesEq]
  exact hW.wfCtx.1.1

theorem WState.table (hW : WState nodes c dp W heap ps) : PlaceTableRep nodes heap W.table ps := by
  obtain ⟨⟨w, -, -, hW, -⟩, -⟩ := hW
  exact hW.table

theorem WState.room (hW : WState nodes c dp W heap ps) : ps.length ≤ Usize.max / 8 + 1 := by
  obtain ⟨⟨w, -, -, hW, -⟩, -⟩ := hW
  exact hW.placesRoom

theorem WState.env (hW : WState nodes c dp W heap ps) : PathsSpec.PEnv nodes W.ctx heap (bare c) := by
  obtain ⟨⟨w, hS, -, hW, -⟩, hwf⟩ := hW
  have hctx : CtxRep W.ctx heap (bare c) := by
    have := hW.ctx
    rwa [hS.ctx] at this
  exact ⟨hwf, ⟨hctx.1, hW.wfCtx.2.2.2.2, hS.setup.planned.hshaped, hS.setup.planned.hscope.1,
    Encode.partsBelow_of_wf hW.wfCtx.1.1⟩, hctx.2.2⟩

/-- `World::facts`: the facts of a path. -/
theorem facts_spec (hW : WState nodes c dp W heap ps) (path : Usize) {k : Key}
    (hk : PathRep heap path.val k) :
    eval.query.world.World.facts W heap path ⦃ r => PathsSpec.FactsRep (bare c) heap r.1 k ∧
      WState nodes c dp r.2 heap ps ∧ HStep nodes W heap ps r.2 heap ps ⦄ := by
  have E := hW.env
  obtain ⟨⟨w, hS, hc, hW, hC⟩, hwf⟩ := hW
  obtain ⟨pps, I⟩ := hW.paths
  rw [hS.ctx] at I
  refine spec_mono (WorldSupplies.facts_spec E I path k hk) ?_
  rintro ⟨pf, W1⟩ ⟨hf, p1, pps', he, hI', -⟩
  dsimp only at he hf ⊢
  subst he
  refine ⟨hf, ⟨⟨w, hS, hc, { hW with paths := ⟨pps', ?_⟩ }, hC⟩, hwf⟩, heapExtends_refl _, hwf, rfl,
    rfl, List.prefix_refl _, List.prefix_refl _, fun _ h => h⟩
  rw [hS.ctx]
  exact hI'

/-! ## The sets and flags -/

/-- The flag `v` is set at the id of a place. -/
def Flag (v : alloc.vec.Vec Bool) (ps : List Place) (π : Place) : Prop :=
  ∃ i : Nat, ps[i]? = some π ∧ v.val[i]? = some true

/-- **The sets and flags of `must`** stand for the sets `S` of the places of the table `ps`: a place
with no entry, or that the table lacks, has every key, and the flag `possible` of a place under way
says that it is below a row that a request may yet give. -/
structure MState (ms : eval.query.machine.Musts) (heap : eval.heap.Heap) (ps : List Place)
    (S : Place → Set Key) : Prop where
  finishedLen : ms.finished.val.length = ms.sets.val.length
  waitingLen : ms.waiting.val.length = ms.sets.val.length
  possibleLen : ms.possible.val.length = ms.sets.val.length
  reliedLen : ms.relied.val.length = ms.sets.val.length
  le : ms.sets.val.length ≤ ps.length
  sets : ∀ (i : Nat) (π : Place) (ks : eval.query.machine.KeySet), ps[i]? = some π →
    ms.sets.val[i]? = some ks → KSet heap ks (S π)
  rest : ∀ (i : Nat) (π : Place), ps[i]? = some π → ms.sets.val.length ≤ i → S π = Set.univ
  out : ∀ π, π ∉ ps → S π = Set.univ
  possible : ∀ (i : Nat) (π : Place), ps[i]? = some π → ms.waiting.val[i]? = some true → AtRow π →
    ms.possible.val[i]? = some true

/-- What reading sets changes in the sets and flags: new entries, with every key, and the places read
while they are under way. -/
structure Pads (ms ms' : eval.query.machine.Musts) : Prop where
  pad : ∃ n, ms'.sets.val = ms.sets.val ++ List.replicate n .All ∧
    ms'.finished.val = ms.finished.val ++ List.replicate n false ∧
    ms'.waiting.val = ms.waiting.val ++ List.replicate n false
  relied : ∀ i : Nat, ms.relied.val[i]? = some true → ms'.relied.val[i]? = some true
  changed : ms'.changed = ms.changed
  made : ms'.made = ms.made

variable {ms ms' ms'' : eval.query.machine.Musts} {S : Place → Set Key}

theorem Pads.refl (ms : eval.query.machine.Musts) : Pads ms ms :=
  ⟨⟨0, by simp, by simp, by simp⟩, fun _ h => h, rfl, rfl⟩

theorem Pads.trans (a : Pads ms ms') (b : Pads ms' ms'') : Pads ms ms'' := by
  obtain ⟨n, h1, h2, h3⟩ := a.pad
  obtain ⟨m, h4, h5, h6⟩ := b.pad
  refine ⟨⟨n + m, ?_, ?_, ?_⟩, fun i h => b.relied i (a.relied i h), b.changed.trans a.changed,
    b.made.trans a.made⟩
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

/-- **The state of `must`**: the world, and the sets and flags over its places. -/
structure St (nodes : List ir.program.Node) (c : Ctx) (dp : Nat) (S : Place → Set Key)
    (ms : eval.query.machine.Musts) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) : Prop where
  world : WState nodes c dp W heap ps
  musts : MState ms heap ps S

/-- A step of `must` that computes no set. -/
structure Stp (nodes : List ir.program.Node) (ms : eval.query.machine.Musts)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (ms' : eval.query.machine.Musts) (W' : eval.query.world.World) (heap' : eval.heap.Heap)
    (ps' : List Place) : Prop where
  world : HStep nodes W heap ps W' heap' ps'
  musts : Pads ms ms'

variable {W' W'' : eval.query.world.World} {heap' heap'' : eval.heap.Heap} {ps' ps'' : List Place}

theorem St.refl (T : St nodes c dp S ms W heap ps) : Stp nodes ms W heap ps ms W heap ps :=
  ⟨hstep_refl T.world.wf, .refl ms⟩

theorem Stp.trans (a : Stp nodes ms W heap ps ms' W' heap' ps')
    (b : Stp nodes ms' W' heap' ps' ms'' W'' heap'' ps'') : Stp nodes ms W heap ps ms'' W'' heap'' ps'' :=
  ⟨a.world.trans b.world, a.musts.trans b.musts⟩

/-- The place has its set. -/
abbrev Fin (ms : eval.query.machine.Musts) (ps : List Place) : Place → Prop := Flag ms.finished ps
/-- The set of the place is under way. -/
abbrev Wait (ms : eval.query.machine.Musts) (ps : List Place) : Place → Prop := Flag ms.waiting ps
/-- The set of the place was read while it was under way. -/
abbrev Rel (ms : eval.query.machine.Musts) (ps : List Place) : Place → Prop := Flag ms.relied ps

theorem Stp.fin (T : St nodes c dp S ms W heap ps) (h : Stp nodes ms W heap ps ms' W' heap' ps')
    (π : Place) : Fin ms' ps' π ↔ Fin ms ps π := by
  obtain ⟨n, -, h2, -⟩ := h.musts.pad
  exact flag_pad h2 (by rw [T.musts.finishedLen]; exact T.musts.le) h.world.places π

theorem Stp.wait (T : St nodes c dp S ms W heap ps) (h : Stp nodes ms W heap ps ms' W' heap' ps')
    (π : Place) : Wait ms' ps' π ↔ Wait ms ps π := by
  obtain ⟨n, -, -, h2⟩ := h.musts.pad
  exact flag_pad h2 (by rw [T.musts.waitingLen]; exact T.musts.le) h.world.places π

theorem Stp.rel (h : Stp nodes ms W heap ps ms' W' heap' ps') {π : Place} :
    Rel ms ps π → Rel ms' ps' π := fun ⟨i, h1, h2⟩ =>
  ⟨i, QueryWays.pre_get h.world.places h1, h.musts.relied i h2⟩

/-- The set of the place may be read: it has one, or it is under way, below a row that a request may
yet give, and marked as read. -/
def Avail (ms : eval.query.machine.Musts) (ps : List Place) (π : Place) : Prop :=
  Fin ms ps π ∨ (Wait ms ps π ∧ AtRow π ∧ Rel ms ps π)

theorem Avail.step (T : St nodes c dp S ms W heap ps) (h : Stp nodes ms W heap ps ms' W' heap' ps')
    {π : Place} (ha : Avail ms ps π) : Avail ms' ps' π :=
  ha.imp (h.fin T π).mpr fun ⟨h1, h2, h3⟩ => ⟨(h.wait T π).mpr h1, h2, h.rel h3⟩

/-- The place has no set yet and none is under way. -/
def Fresh (ms : eval.query.machine.Musts) (ps : List Place) (π : Place) : Prop :=
  ¬ Fin ms ps π ∧ ¬ Wait ms ps π

/-- The sets of a table with new places. -/
theorem MState.world {ms : eval.query.machine.Musts} (M : MState ms heap ps S)
    (hext : HeapExtends heap heap') (hp : ps <+: ps') (hnd : ps'.Nodup) : MState ms heap' ps' S where
  finishedLen := M.finishedLen
  waitingLen := M.waitingLen
  possibleLen := M.possibleLen
  reliedLen := M.reliedLen
  le := M.le.trans hp.length_le
  sets i π ks h1 h2 := kSet_mono hext (M.sets i π ks (QueryWays.pre_get_lt hp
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

/-! ## `hold` and `get` -/

/-- `Musts::hold`: an entry for the id of a place. -/
theorem hold_spec (M : MState ms heap ps S) (hps : ps.length ≤ Usize.max / 8 + 1) (id : Usize)
    (hid : id.val < ps.length) :
    eval.query.machine.Musts.hold ms id ⦃ ms' => MState ms' heap ps S ∧ Pads ms ms' ∧
      id.val < ms'.sets.val.length ⦄ := by
  have hbig := usize_big
  unfold eval.query.machine.Musts.hold eval.query.machine.Musts.hold_loop
  refine spec_bind (Pₘ := fun x => ∃ ms' : eval.query.machine.Musts, x = (ms'.sets, ms'.finished,
    ms'.waiting, ms'.possible, ms'.relied, ms'.changed, ms'.made) ∧ MState ms' heap ps S ∧
      Pads ms ms' ∧ id.val < ms'.sets.val.length) ?_ ?_
  · apply loop.spec_decr_nat (measure := fun q => id.val + 1 - q.sets.val.length)
      (inv := fun q => MState q heap ps S ∧ Pads ms q)
    · rintro q ⟨Q, hQ⟩
      unfold eval.query.machine.Musts.hold_loop.body
      dsimp only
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
          by simp [hv, hv4, l4], by simp [hv]; omega, ?_, ?_, Q.out, ?_⟩, hQ.trans ⟨⟨1, hv, hv1, hv2⟩,
            fun i hi => ?_, rfl, rfl⟩⟩, ?_⟩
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
            exact Q.rest i π h1 (by omega)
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
    exact (spec_ok _).mpr h

/-- **`Musts::get`**: the set of a place, or the place itself when it has none and none is under way.
A place whose set is under way is below a row that a request may yet give (`hw`). -/
theorem get_spec (T : St nodes c dp S ms W heap ps) (hroom : 2 * heap.cells.val.length + 2 ≤ Usize.max)
    {p : eval.outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ)
    (hw : Wait ms ps ρ → AtRow ρ) :
    eval.query.machine.Musts.get ms W p ⦃ r => ∃ ps', St nodes c dp S r.2.1 r.2.2 heap ps' ∧
      Stp nodes ms W heap ps r.2.1 r.2.2 heap ps' ∧ match r.1 with
      | .Ok ks => KSet heap ks (S ρ) ∧ Avail r.2.1 ps' ρ
      | .Err (.Need q) => q = p ∧ Fresh ms ps ρ
      | .Err (.Stop s) => s = .Index ⦄ := by
  unfold eval.query.machine.Musts.get
  refine spec_bind (rule_id_spec T.world hp) ?_
  rintro ⟨r, W1⟩ ⟨ps1, hW1, hst1, hr⟩
  dsimp only at hW1 hst1 hr
  have hnd := hW1.table.2.1
  have M1 := T.musts.world hst1.heap hst1.places hnd
  simp only [uncurry]
  cases r with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    dsimp only at hr
    subst hr
    exact ⟨ps1, ⟨hW1, M1⟩, ⟨hst1, .refl ms⟩, rfl⟩
  | Ok id =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only at hr
  refine spec_bind (hold_spec M1 hW1.room id (List.getElem?_eq_some_iff.mp hr).1) ?_
  intro ms1 ⟨M2, hpad, hlt⟩
  have T2 : St nodes c dp S ms1 W1 heap ps1 := ⟨hW1, M2⟩
  have hs2 : Stp nodes ms W heap ps ms1 W1 heap ps1 := ⟨hst1, hpad⟩
  have uniq : ∀ {v : alloc.vec.Vec Bool} {b : Bool}, v.val[id.val]? = some b →
      (Flag v ps1 ρ ↔ b = true) := fun {v b} hb => by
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
  rw [vec_index_ok hb, bind_ok]
  cases b with
  | true =>
    simp only [↓reduceIte]
    rw [vec_index_ok hks, bind_ok]
    refine spec_bind (ks_copy_spec hkS (by omega)) ?_
    intro ks1 hk1
    rw [spec_ok]
    exact ⟨ps1, T2, hs2, hk1, Or.inl ((uniq hb).mpr rfl)⟩
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [vec_index_ok hb1, bind_ok]
  have hnf : ¬ Fin ms ps ρ := fun h => by
    have := (uniq hb).mp ((hs2.fin T ρ).mpr h)
    cases this
  cases b1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    refine ⟨ps1, T2, hs2, trivial, hnf, fun h => ?_⟩
    have := (uniq hb1).mp ((hs2.wait T ρ).mpr h)
    cases this
  | true =>
  simp only [↓reduceIte]
  have hwait : Wait ms1 ps1 ρ := (uniq hb1).mpr rfl
  have hrow := hw ((hs2.wait T ρ).mp hwait)
  rw [vec_index_ok (M2.possible id.val ρ hr hb1 hrow), bind_ok]
  simp only [↓reduceIte]
  rw [vec_index_mut_ok hb2, bind_ok]
  simp only [uncurry]
  rw [vec_index_ok hks, bind_ok]
  refine spec_bind (ks_copy_spec hkS (by omega)) ?_
  intro ks1 hk1
  rw [spec_ok]
  have hrl : id.val < ms1.relied.val.length := by rw [M2.reliedLen]; exact hlt
  refine ⟨ps1, ⟨hW1, { M2 with reliedLen := by simpa using M2.reliedLen }⟩,
    hs2.trans ⟨hstep_refl hW1.wf, ⟨0, by simp, by simp, by simp⟩, fun i hi => ?_, rfl, rfl⟩, hk1,
    Or.inr ⟨hwait, hrow, id.val, hr, ?_⟩⟩
  · dsimp only
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set]
    split
    · simp
    · exact hi
  · dsimp only
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hrl]

end Lemma.Link.MustLoop
