module
public import Proofs.QueryDemandRunLoop
public import Proofs.QueryRecordRename
public import Proofs.Query.RustPlaceTable
public import Proofs.Query.RustCanon
public import Proofs.Query.RustCanonBelow
public import Proofs.Query.RustDepth
public import Proofs.Query.RustSearchWit
public import Proofs.Machine.Roots
public import Proofs.Query.RustWorldGlobalMemo
public import Proofs.Query.RustCanonWalkSmall

/-! Part C9a of goal 5, the demand of `engine/src/core/eval/query/world.rs` (proof plan 2.6): the world of
the Rust as the state of the Lean model of the run (`Proofs/QueryDemandRunLoop.lean`).

`WorldRep` relates a `World` of the Rust to a Lean world `w`, the places of its table `ps` (by id)
and the table `T` of the roots that `class_root` met, in the order met (the model's `classes`):

- every place id has its canonical place once decided, with its swaps as pairs of roots of one class
  (`SwapsOk`), which give the canonical place (`canonOf`), the place where the loop of the model ends
  (`Done`); a place whose canonical place is not decided has no swaps;
- every finished place has a record that is exact for it (`ARec.Rep`);
- the table `classes` holds the first root of `T` of each key of a class (`ClassesRep`), and the table
  `reached` whether `AInstanceAt` reaches the row of a root (`ReachedRep`);
- the memo of the renamer holds renamed cells (`RenamerRep`, part C4).
- every place that the runs of the abstract step of a place asked for (`asked`) is one that the place
  demands, and is finished when the place is neither finished nor waiting (`AllFin`);
- the table of depths holds least depths (`DepthRep`), and the limits of the world are those of `w`;
- the memo of the global reads (`globals`, `global_sets`) gives at a member a `Globals` that stands
  for exactly its global reads (`GlobalsMemo`, part C9d).

The functions of the Rust that this part does not cover are premises, each a named `Prop`: the site
of a key (`SiteSpec`) and the walk to a root (`WalkSpec`, part C9d). `Renamer::place` and `all_below`
(part C4) are used by their proven specs. The room is explicit: `Usize.max` bounds on the `load` of
a world (its cells, the cells they hold, the memo of the renamer and its places), and a bound `g`
(`Grows`) on the growth of the load by the walk and of the cells held (`kidsSum`) by the functions
that add cells (`KidsSpec`): neither the heap invariant nor `HeapBytes` bounds the cells a cell
holds, which the stacks of `Renamer::cell` and `all_below` hold. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-! ## Relations -/

/-- The swaps of the Rust as pairs of keys: the paths of the two roots of each. -/
def SwapsRep (heap : eval.heap.Heap) (ss : List eval.query.canon.Swap) (ks : List (Key × Key)) :
    Prop :=
  List.Forall₂ (fun s k => PathRep heap s.a.val k.1 ∧ PathRep heap s.b.val k.2) ss ks

/-- The key that `class_root` gives a root: the definition of its site with its positions `0` made
`1`, its rows, and whether `AInstanceAt` reaches its row (1) or not (0). -/
def ClassKey (w : World) (R : Key) (dd n b : Nat) : Prop :=
  w.ctx.evidence.site (Demand.zeroToOne R) = some dd ∧ Key.rows R = n ∧
    (b = 1 ↔ Ren.Reached w R dd) ∧ b ≤ 1

/-- The table `classes` holds the table `T` of the roots met: every root of `T` has a key, and the
table gives at a key the first root of `T` with it. -/
def ClassesRep (heap : eval.heap.Heap) (w : World) (t : eval.table.KeyTable) (T : List Key) :
    Prop :=
  WfKeyTable t ∧ t.entries.val.length ≤ T.length ∧ (∀ x ∈ T, ∃ dd n b, ClassKey w x dd n b) ∧
    (∀ dd n b r, keyGet t dd n b = some r → ∃ x, PathRep heap r x ∧ ClassKey w x dd n b ∧
      T.find? (fun y => decide (SameKey w x y)) = some x) ∧
    ∀ x ∈ T, ∀ dd n b, ClassKey w x dd n b → keyGet t dd n b ≠ none

/-- The table `reached`: a root, by its path, to whether `AInstanceAt` reaches its row. -/
def ReachedRep (heap : eval.heap.Heap) (w : World) (t : eval.table.KeyTable) : Prop :=
  WfKeyTable t ∧ ∀ a b c x, keyGet t a b c = some x → b = 0 ∧ c = 0 ∧ x ≤ 1 ∧
    ∃ R dd, PathRep heap a R ∧ w.ctx.evidence.site (Demand.zeroToOne R) = some dd ∧
      (x = 1 ↔ Ren.Reached w R dd)

/-- Every place of `xs` is a place of the table `ps` that is finished. -/
def AllFin (nodes : List ir.program.Node) (heap : eval.heap.Heap) (W : eval.query.world.World)
    (ps : List Place) (xs : List eval.outcome.Place) : Prop :=
  ∀ p ∈ xs, ∃ (ρ : Place) (j : Nat), PlaceRep nodes heap p ρ ∧ ps[j]? = some ρ ∧
    W.finished.val[j]? = some true

/-- Every place of `xs` is one of `ys`, or a place of the table `ps` that is finished. -/
def FinOr (nodes : List ir.program.Node) (heap : eval.heap.Heap) (W : eval.query.world.World)
    (ps : List Place) (xs ys : List eval.outcome.Place) : Prop :=
  ∀ p ∈ xs, p ∈ ys ∨ ∃ (ρ : Place) (j : Nat), PlaceRep nodes heap p ρ ∧ ps[j]? = some ρ ∧
    W.finished.val[j]? = some true

theorem finOr_of_allFin {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {W : eval.query.world.World} {ps : List Place} {xs : List eval.outcome.Place}
    (h : AllFin nodes heap W ps xs) (ys : List eval.outcome.Place) : FinOr nodes heap W ps xs ys :=
  fun p hp => Or.inr (h p hp)

/-- The world of the Rust is the state of the model: the places of its table `ps`, the roots met
`T`, the canonical places decided with their swaps, the exact records of the finished places, the
tables `classes` and `reached`, the memo of the renamer, the places asked for, the table of depths,
the limits and the memo of the global reads. `wid` says whether the world widens (`query`) or
accepts (`must`). -/
structure WorldRep (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (W : eval.query.world.World) (w : World) (wid : Bool) (ps : List Place) (T : List Key) :
    Prop where
  kind : W.kind = .Widening ↔ wid = true
  table : PlaceTableRep nodes heap W.table ps
  canonLen : W.canon.val.length = ps.length
  swapsLen : W.swaps.val.length = ps.length
  finishedLen : W.finished.val.length = ps.length
  waitingLen : W.waiting.val.length = ps.length
  askedLen : W.asked.val.length = ps.length
  undecided : ∀ i : Nat, W.canon.val[i]? = some none → ∀ v : alloc.vec.Vec eval.query.canon.Swap, W.swaps.val[i]? = some v → v.val = []
  canon : ∀ (i : Nat) (j : Usize), W.canon.val[i]? = some (some j) →
    ∃ (π π' : Place) (v : alloc.vec.Vec eval.query.canon.Swap) (ks : List (Key × Key)),
      ps[i]? = some π ∧ ps[j.val]? = some π' ∧
      W.swaps.val[i]? = some v ∧ SwapsRep heap v.val ks ∧ canonOf ks π = π' ∧ SwapsOk w ks π ∧
      W.canon.val[j.val]? = some (some j) ∧ Done w T π π'
  finished : ∀ (i : Nat) (π : Place) (r : eval.query.table.Record), ps[i]? = some π → W.finished.val[i]? = some true →
    W.table.records.val[i]? = some r → ∃ a, RecordRep nodes heap ps r a ∧ ARec.Rep w π a
  classes : ClassesRep heap w W.classes T
  reached : ReachedRep heap w W.reached
  renamer : RenamerRep nodes heap W.renamer
  swapsLe : ∀ (i : Nat) (π : Place) (v : alloc.vec.Vec eval.query.canon.Swap), ps[i]? = some π →
    W.swaps.val[i]? = some v → v.val.length ≤ (Place.path π).length
  askedDem : ∀ (i : Nat) (σ : Place) (v : alloc.vec.Vec eval.outcome.Place), ps[i]? = some σ →
    W.asked.val[i]? = some v → ∀ p ∈ v.val, ∃ ρ, PlaceRep nodes heap p ρ ∧ Demands w σ ρ
  askedFin : ∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), W.waiting.val[i]? = some false →
    W.finished.val[i]? = some false → W.asked.val[i]? = some v → AllFin nodes heap W ps v.val
  depths : DepthRep nodes heap W.depths
  rowsLimit : W.rows_limit.val = w.rowLimit
  depthLimit : W.depth_limit.val = w.depthLimit
  askedNodup : ∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), W.asked.val[i]? = some v →
    v.val.Nodup
  globals : GlobalsMemo heap W w ps T
  /-- A finished place has its canonical place decided (Rust `world.rs`: `finished[id] = true` is
  set only by `materialize`, reached under `canon[id] = Some(c)`, and by `advance`, after
  `canonicalize` decided `canon[id]`; no write sets `canon` back to `None`). -/
  finCanon : ∀ i : Nat, W.finished.val[i]? = some true → ∃ j : Usize, W.canon.val[i]? = some (some j)
  /-- The canonical place of a finished place is finished (Rust `world.rs`: `advance` sets
  `finished[id]` after `compute` only when `canon[id] = Some(id)`, and `materialize` only under
  `canon[id] = Some(c)` with `finished[c]`; no write resets `finished` or changes a decided
  `canon`). -/
  canonFin : ∀ (i : Nat) (j : Usize), W.finished.val[i]? = some true →
    W.canon.val[i]? = some (some j) → W.finished.val[j.val]? = some true

/-! ## `World::new` -/

/-- `Kind::eq`: equality of kinds. -/
theorem kind_eq_spec (a b : eval.query.world.Kind) :
    eval.query.world.Kind.Insts.CoreCmpPartialEqKind.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [eval.query.world.Kind.Insts.CoreCmpPartialEqKind.eq, eval.query.world.Kind.read_discriminant]

theorem keyTable_new_ok : ∃ t, eval.table.KeyTable.new = ok t ∧ t.entries.val = [] ∧
    WfKeyTable t := by
  obtain ⟨t, ht, he, hw⟩ := spec_imp_exists new_spec
  exact ⟨t, ht, he, hw⟩

theorem keyGet_nil {t : eval.table.KeyTable} (he : t.entries.val = []) (a b c : Nat) :
    keyGet t a b c = none := by
  simp [keyGet, he]

/-- `World::new`: no place and no root met. The accepting world is of a context whose request
supplies nothing. -/
theorem world_new_spec (nodes : List ir.program.Node) (heap : eval.heap.Heap) (w : World)
    (wid : Bool) (ctx : eval.context.Ctx) (kind : eval.query.world.Kind) (rows depth : Usize)
    (hk : kind = .Widening ↔ wid = true)
    (hreq : kind = .Accepting → ctx.request.entries.val = []) (hrows : rows.val = w.rowLimit)
    (hdepth : depth.val = w.depthLimit) :
    eval.query.world.World.new ctx kind rows depth ⦃ W =>
      WorldRep nodes heap W w wid [] [] ∧ W.ctx = ctx ∧ W.kind = kind ∧ W.rows_limit = rows ∧
        W.depth_limit = depth ∧ W.depths.depths.val = [] ⦄ := by
  unfold eval.query.world.World.new
  obtain ⟨t, ht, hte, htw⟩ := keyTable_new_ok
  obtain ⟨pt, hpt, hptr⟩ := spec_imp_exists (placeTable_new_spec nodes heap)
  obtain ⟨rn, hrn, hrnr, -⟩ := spec_imp_exists (renamer_new_spec nodes heap)
  obtain ⟨dt, hdt, -, hdte⟩ := spec_imp_exists (depthTable_new_spec nodes heap)
  have hreq' : ∀ (f : eval.request.Request → Result eval.query.world.World),
      (do
        let b ← eval.query.world.Kind.Insts.CoreCmpPartialEqKind.eq kind
            eval.query.world.Kind.Accepting
        let r ← if b then do
            let b1 ← alloc.vec.Vec.is_empty ctx.request.entries
            massert b1
            ok ctx.request
          else ok ctx.request
        f r) = f ctx.request := by
    intro f
    rw [kind_eq_spec, bind_ok]
    cases kind with
    | Widening => simp
    | Accepting =>
      have he := hreq rfl
      simp [alloc.vec.Vec.is_empty, he, massert]
  rw [hreq']
  rw [hpt, bind_ok, ht, bind_ok, hrn, bind_ok, hdt, bind_ok, spec_ok]
  have hctx : ({ ctx with request := ctx.request } : eval.context.Ctx) = ctx := rfl
  refine ⟨⟨hk, hptr, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, hrnr, ?_, ?_, ?_, ?_, hrows,
    hdepth, ?_, globalsMemo_nil htw hte rfl, fun i h => by simp at h,
    fun i j h => by simp at h⟩, hctx, rfl, rfl, rfl, hdte⟩
  · intro i h
    simp at h
  · intro i j h
    simp at h
  · intro i π r h
    simp at h
  · refine ⟨htw, by simp [hte], fun x hx => by simp at hx, fun dd n b r h => ?_,
      fun x hx => by simp at hx⟩
    rw [keyGet_nil hte] at h
    cases h
  · refine ⟨htw, fun a b c x h => ?_⟩
    rw [keyGet_nil hte] at h
    cases h
  · intro i π v h
    simp at h
  · intro i σ v h
    simp at h
  · intro i v h
    simp at h
  · intro i n h
    rw [hdte] at h
    simp at h
  · intro i v h
    simp at h

/-! ## Growing the places -/

theorem getElem?_append_of {α : Type} {xs ys : List α} {i : Nat} {x : α} (h : xs[i]? = some x) :
    (xs ++ ys)[i]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

theorem forall₂_places_append {fs : List Nat} {πs : List Place} {ps qs : List Place}
    (h : List.Forall₂ (fun i π => ps[i]? = some π) fs πs) :
    List.Forall₂ (fun i π => (ps ++ qs)[i]? = some π) fs πs :=
  h.imp fun _ _ hi => getElem?_append_of hi

/-- A record of the places `ps` is one of more places. -/
theorem recordRep_append {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {ps qs : List Place} {r : eval.query.table.Record} {a : ARec}
    (h : RecordRep nodes heap ps r a) : RecordRep nodes heap (ps ++ qs) r a := by
  obtain ⟨h1, h2, ⟨fs, hf, hf'⟩, ⟨rs, hr, hr'⟩, h5⟩ := h
  exact ⟨h1, h2, ⟨fs, hf, forall₂_places_append hf'⟩, ⟨rs, hr, forall₂_places_append hr'⟩, h5⟩

/-- The loop of `World::id`: the five vectors of the places are padded to the length of the table
with no decision, no swap, not finished, not waiting and nothing asked. -/
theorem id_loop_spec (pt : eval.query.table.PlaceTable) {N : Nat}
    (hN : pt.places.val.length = N)
    (v : alloc.vec.Vec (Option Usize)) (v1 : alloc.vec.Vec (alloc.vec.Vec eval.query.canon.Swap))
    (v2 v3 : alloc.vec.Vec Bool) (v4 : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)) {m : Nat}
    (h0 : v.val.length = m) (h1 : v1.val.length = m) (h2 : v2.val.length = m)
    (h3 : v3.val.length = m) (h4 : v4.val.length = m) (hm : m ≤ N) :
    eval.query.world.World.id_loop pt v v1 v2 v3 v4 ⦃ r =>
      r.1.val = v.val ++ List.replicate (N - m) none ∧
      r.2.1.val = v1.val ++ List.replicate (N - m) (alloc.vec.Vec.new eval.query.canon.Swap) ∧
      r.2.2.1.val = v2.val ++ List.replicate (N - m) false ∧
      r.2.2.2.1.val = v3.val ++ List.replicate (N - m) false ∧
      r.2.2.2.2.val = v4.val ++ List.replicate (N - m) (alloc.vec.Vec.new eval.outcome.Place) ⦄ := by
  have hNmax : N ≤ Usize.max := by rw [← hN]; exact pt.places.property
  unfold eval.query.world.World.id_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec (Option Usize) ×
        alloc.vec.Vec (alloc.vec.Vec eval.query.canon.Swap) × alloc.vec.Vec Bool ×
        alloc.vec.Vec Bool × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) =>
      N - q.1.val.length)
    (inv := fun q => ∃ j, m + j ≤ N ∧
      q.1.val = v.val ++ List.replicate j none ∧
      q.2.1.val = v1.val ++ List.replicate j (alloc.vec.Vec.new eval.query.canon.Swap) ∧
      q.2.2.1.val = v2.val ++ List.replicate j false ∧
      q.2.2.2.1.val = v3.val ++ List.replicate j false ∧
      q.2.2.2.2.val = v4.val ++ List.replicate j (alloc.vec.Vec.new eval.outcome.Place))
  · rintro ⟨a, a1, a2, a3, a4⟩ ⟨j, hj, e0, e1, e2, e3, e4⟩
    dsimp only at e0 e1 e2 e3 e4 ⊢
    unfold eval.query.world.World.id_loop.body
    have hlen : ∀ {α : Type} (x : alloc.vec.Vec α) (y : List α) (z : α),
        x.val = y ++ List.replicate j z → y.length = m → x.val.length = m + j := by
      intro α x y z hx hy
      rw [hx, List.length_append, List.length_replicate, hy]
    have l0 := hlen a v.val none e0 h0
    have l1 := hlen a1 v1.val _ e1 h1
    have l2 := hlen a2 v2.val _ e2 h2
    have l3 := hlen a3 v3.val _ e3 h3
    have l4 := hlen a4 v4.val _ e4 h4
    simp only [eval.query.table.PlaceTable.len, bind_ok]
    by_cases hlt : alloc.vec.Vec.len a < alloc.vec.Vec.len pt.places
    · simp only [hlt, ↓reduceIte]
      have hlt' : m + j < N := by
        have := hlt
        simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val] at this
        simp only [alloc.vec.Vec.length] at this
        omega
      obtain ⟨b0, hb0, hb0v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec a none (by omega))
      obtain ⟨b1, hb1, hb1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec a1
        (alloc.vec.Vec.new eval.query.canon.Swap) (by omega))
      obtain ⟨b2, hb2, hb2v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec a2 false (by omega))
      obtain ⟨b3, hb3, hb3v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec a3 false (by omega))
      obtain ⟨b4, hb4, hb4v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec a4
        (alloc.vec.Vec.new eval.outcome.Place) (by omega))
      rw [hb0, bind_ok, hb1, bind_ok, hb2, bind_ok, hb3, bind_ok, hb4, bind_ok, spec_ok]
      refine ⟨⟨j + 1, by omega, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hb0v, e0, List.append_assoc, List.replicate_succ']
      · rw [hb1v, e1, List.append_assoc, List.replicate_succ']
      · rw [hb2v, e2, List.append_assoc, List.replicate_succ']
      · rw [hb3v, e3, List.append_assoc, List.replicate_succ']
      · rw [hb4v, e4, List.append_assoc, List.replicate_succ']
      · show N - b0.val.length < N - a.val.length
        rw [hb0v, List.length_append]
        simp only [List.length_singleton]
        omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hj' : m + j = N := by
        have := hlt
        simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, not_lt] at this
        simp only [alloc.vec.Vec.length] at this
        omega
      have hk : N - m = j := by omega
      rw [hk]
      exact ⟨e0, e1, e2, e3, e4⟩
  · exact ⟨0, by omega, by simp, by simp, by simp, by simp, by simp⟩

/-- `W'` is `W` with the vectors of the places padded by `k` places: no decision, no swap, not
finished, not waiting, nothing asked; every other field is kept. -/
def Padded (W W' : eval.query.world.World) (k : Nat) : Prop :=
  ∃ (t : eval.query.table.PlaceTable) (c : alloc.vec.Vec (Option Usize))
    (s : alloc.vec.Vec (alloc.vec.Vec eval.query.canon.Swap)) (f wt : alloc.vec.Vec Bool)
    (a : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)),
    W' = { W with table := t, canon := c, swaps := s, finished := f, waiting := wt, asked := a } ∧
    c.val = W.canon.val ++ List.replicate k none ∧
    s.val = W.swaps.val ++ List.replicate k (alloc.vec.Vec.new eval.query.canon.Swap) ∧
    f.val = W.finished.val ++ List.replicate k false ∧
    wt.val = W.waiting.val ++ List.replicate k false ∧
    a.val = W.asked.val ++ List.replicate k (alloc.vec.Vec.new eval.outcome.Place) ∧
    (k = 0 → t = W.table) ∧ t.places.val.take W.table.places.val.length = W.table.places.val ∧
    t.records.val.take W.table.records.val.length = W.table.records.val

theorem getElem?_append_rep {α : Type} {xs : List α} {k i : Nat} {z x : α}
    (h : xs[i]? = some x) : (xs ++ List.replicate k z)[i]? = some x :=
  getElem?_append_of h

theorem getElem?_take_eq {α : Type} {xs ys : List α} (h : ys.take xs.length = xs) {i : Nat}
    {x : α} (hx : xs[i]? = some x) : ys[i]? = some x := by
  have hi := (List.getElem?_eq_some_iff.mp hx).1
  rw [← h, List.getElem?_take] at hx
  simpa [hi] using hx

/-- The places asked for stay finished places of the table with a grown heap, more places and the
finished places kept. -/
theorem allFin_mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    (he : HeapExtends heap heap') {W W' : eval.query.world.World} {ps ps' : List Place}
    (hp : ps <+: ps')
    (hf : ∀ i : Nat, W.finished.val[i]? = some true → W'.finished.val[i]? = some true)
    {xs : List eval.outcome.Place} (h : AllFin nodes heap W ps xs) : AllFin nodes heap' W' ps' xs := by
  intro p hpx
  obtain ⟨ρ, j, h1, h2, h3⟩ := h p hpx
  obtain ⟨t, rfl⟩ := hp
  exact ⟨ρ, j, placeRep_mono (nodesMono_refl nodes) he h1, getElem?_append_of h2, hf j h3⟩

theorem set_true_of {f : List Bool} (i : Nat) {j : Nat} (h : f[j]? = some true) :
    (f.set i true)[j]? = some true := by
  by_cases e : i = j
  · subst e; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).1
  · rw [List.getElem?_set_ne e]; exact h

theorem of_set_true {f : List Bool} {i j : Nat} {b : Bool} (h : (f.set i true)[j]? = some false)
    (hb : f[j]? = some b) : f[j]? = some false := by
  by_cases e : i = j
  · subst e
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hb).1] at h
    cases h
  · rw [List.getElem?_set_ne e] at h; exact h

/-- **`World::id`**: the id of a place; a place that the table lacks is added after its places,
with no decision, no swap and the empty record, and the world stays a world of the model. -/
theorem world_id_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} (hn : WfExprs nodes)
    (hw : WfHeap nodes heap) {W : eval.query.world.World} {w : World} {wid : Bool}
    {ps : List Place} {T : List Key} (h : WorldRep nodes heap W w wid ps T)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π)
    (hroom : ps.length + 2 ≤ Usize.max) :
    eval.query.world.World.id W p ⦃ r => ∃ ps', (ps' = ps ∨ (π ∉ ps ∧ ps' = ps ++ [π])) ∧
      ps'[r.1.val]? = some π ∧ WorldRep nodes heap r.2 w wid ps' T ∧
      Padded W r.2 (ps'.length - ps.length) ∧ ps <+: ps' ⦄ := by
  unfold eval.query.world.World.id
  have hlen := h.table.1.length_eq
  refine spec_bind (placeTable_add_spec hn hw h.table hp hroom) ?_
  rintro ⟨id, pt⟩ ⟨hin, hout⟩
  by_cases hm : π ∈ ps
  · obtain ⟨hpt', hid⟩ := hin hm
    dsimp only at hpt' hid
    subst hpt'
    refine spec_bind (id_loop_spec W.table rfl W.canon W.swaps
      W.finished W.waiting W.asked (m := ps.length) h.canonLen h.swapsLen h.finishedLen
      h.waitingLen h.askedLen (by omega)) ?_
    rintro ⟨c, s, f, wt, a⟩ ⟨e0, e1, e2, e3, e4⟩
    refine (spec_ok _).mpr ?_
    rw [hlen, Nat.sub_self] at e0 e1 e2 e3 e4
    simp only [List.replicate_zero, List.append_nil] at e0 e1 e2 e3 e4
    have ec : c = W.canon := (alloc.vec.Vec.eq_iff _ _).mpr e0
    have es : s = W.swaps := (alloc.vec.Vec.eq_iff _ _).mpr e1
    have ef : f = W.finished := (alloc.vec.Vec.eq_iff _ _).mpr e2
    have ewt : wt = W.waiting := (alloc.vec.Vec.eq_iff _ _).mpr e3
    have ea : a = W.asked := (alloc.vec.Vec.eq_iff _ _).mpr e4
    subst ec es ef ewt ea
    refine ⟨ps, Or.inl rfl, hid, ?_, ⟨W.table, W.canon, W.swaps, W.finished, W.waiting, W.asked,
      rfl, ?_, ?_, ?_, ?_, ?_, fun _ => rfl, by simp, by simp⟩, List.prefix_refl _⟩
    · exact h
    all_goals simp
  · obtain ⟨hid, hrep, hpl, r0, hrec, -⟩ := hout hm
    dsimp only at hid hrep hpl hrec
    refine spec_bind (id_loop_spec pt
      (N := ps.length + 1) (by rw [hpl]; simp [hlen]) W.canon W.swaps
      W.finished W.waiting W.asked (m := ps.length) h.canonLen h.swapsLen h.finishedLen
      h.waitingLen h.askedLen (by omega)) ?_
    rintro ⟨c, s, f, wt, a⟩ ⟨e0, e1, e2, e3, e4⟩
    refine (spec_ok _).mpr ?_
    have hk : ps.length + 1 - ps.length = 1 := by omega
    rw [hk] at e0 e1 e2 e3 e4
    refine ⟨ps ++ [π], Or.inr ⟨hm, rfl⟩, by rw [hid]; simp, ?_, ?_,
      List.prefix_append _ _⟩
    · refine ⟨h.kind, hrep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.classes, h.reached, h.renamer, ?_, ?_,
        ?_, h.depths, h.rowsLimit, h.depthLimit, ?_,
        globalsMemo_mono (heapExtends_refl heap) (List.prefix_append _ _) (List.prefix_refl _) h.globals, ?_,
        ?_⟩
      · show c.val.length = _; rw [e0]; simp [h.canonLen]
      · show s.val.length = _; rw [e1]; simp [h.swapsLen]
      · show f.val.length = _; rw [e2]; simp [h.finishedLen]
      · show wt.val.length = _; rw [e3]; simp [h.waitingLen]
      · show a.val.length = _; rw [e4]; simp [h.askedLen]
      · intro i hi v hv
        show v.val = []
        change c.val[i]? = some none at hi
        change s.val[i]? = some v at hv
        rw [e0] at hi
        rw [e1] at hv
        by_cases hlt : i < ps.length
        · rw [List.getElem?_append_left (by rw [h.canonLen]; exact hlt)] at hi
          rw [List.getElem?_append_left (by rw [h.swapsLen]; exact hlt)] at hv
          exact h.undecided i hi v hv
        · rw [List.getElem?_append_right (by rw [h.swapsLen]; omega)] at hv
          have := (List.getElem?_eq_some_iff.mp hv)
          simp only [List.getElem_replicate] at this
          rw [← this.2]
          rfl
      · intro i j hij
        change c.val[i]? = some (some j) at hij
        rw [e0] at hij
        have hlt : i < ps.length := by
          by_contra hc
          rw [List.getElem?_append_right (by rw [h.canonLen]; omega)] at hij
          have := (List.getElem?_eq_some_iff.mp hij)
          simp only [List.getElem_replicate] at this
          cases this.2
        rw [List.getElem?_append_left (by rw [h.canonLen]; exact hlt)] at hij
        obtain ⟨π1, π2, v, ks, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.canon i j hij
        refine ⟨π1, π2, v, ks, getElem?_append_of h1, getElem?_append_of h2, ?_, h4, h5, h6, ?_, h8⟩
        · show s.val[i]? = some v
          rw [e1]; exact getElem?_append_of h3
        · show c.val[j.val]? = some (some j)
          rw [e0]; exact getElem?_append_of h7
      · intro i ρ r hρ hf hr
        change f.val[i]? = some true at hf
        rw [e2] at hf
        have hlt : i < ps.length := by
          by_contra hc
          rw [List.getElem?_append_right (by rw [h.finishedLen]; omega)] at hf
          have := (List.getElem?_eq_some_iff.mp hf)
          simp only [List.getElem_replicate] at this
          cases this.2
        rw [List.getElem?_append_left (by rw [h.finishedLen]; exact hlt)] at hf
        have hρ' : ps[i]? = some ρ := by
          rw [List.getElem?_append_left hlt] at hρ; exact hρ
        change pt.records.val[i]? = some r at hr
        rw [hrec, List.getElem?_append_left (by rw [h.table.2.2.1]; exact hlt)] at hr
        obtain ⟨a', ha1, ha2⟩ := h.finished i ρ r hρ' hf hr
        exact ⟨a', recordRep_append ha1, ha2⟩
      · intro i ρ v hρ hv
        change s.val[i]? = some v at hv
        rw [e1] at hv
        by_cases hlt : i < ps.length
        · rw [List.getElem?_append_left (by rw [h.swapsLen]; exact hlt)] at hv
          rw [List.getElem?_append_left hlt] at hρ
          exact h.swapsLe i ρ v hρ hv
        · rw [List.getElem?_append_right (by rw [h.swapsLen]; omega)] at hv
          have := (List.getElem?_eq_some_iff.mp hv)
          simp only [List.getElem_replicate] at this
          rw [← this.2]
          simp [alloc.vec.Vec.new]
      · intro i ρ v hρ hv
        change a.val[i]? = some v at hv
        rw [e4] at hv
        by_cases hlt : i < ps.length
        · rw [List.getElem?_append_left (by rw [h.askedLen]; exact hlt)] at hv
          rw [List.getElem?_append_left hlt] at hρ
          exact h.askedDem i ρ v hρ hv
        · rw [List.getElem?_append_right (by rw [h.askedLen]; omega)] at hv
          have := (List.getElem?_eq_some_iff.mp hv)
          simp only [List.getElem_replicate] at this
          rw [← this.2]
          simp [alloc.vec.Vec.new]
      · intro i v hwi hfi hv
        change a.val[i]? = some v at hv
        change wt.val[i]? = some false at hwi
        change f.val[i]? = some false at hfi
        rw [e4] at hv
        rw [e3] at hwi
        rw [e2] at hfi
        by_cases hlt : i < ps.length
        · rw [List.getElem?_append_left (by rw [h.askedLen]; exact hlt)] at hv
          rw [List.getElem?_append_left (by rw [h.waitingLen]; exact hlt)] at hwi
          rw [List.getElem?_append_left (by rw [h.finishedLen]; exact hlt)] at hfi
          refine allFin_mono (heapExtends_refl heap) (List.prefix_append _ _) (fun j hj => ?_)
            (h.askedFin i v hwi hfi hv)
          show f.val[j]? = some true
          rw [e2]; exact getElem?_append_of hj
        · rw [List.getElem?_append_right (by rw [h.askedLen]; omega)] at hv
          have := (List.getElem?_eq_some_iff.mp hv)
          simp only [List.getElem_replicate] at this
          rw [← this.2]
          intro p hp
          simp [alloc.vec.Vec.new] at hp
      · intro i v hv
        change a.val[i]? = some v at hv
        rw [e4] at hv
        by_cases hlt : i < ps.length
        · rw [List.getElem?_append_left (by rw [h.askedLen]; exact hlt)] at hv
          exact h.askedNodup i v hv
        · rw [List.getElem?_append_right (by rw [h.askedLen]; omega)] at hv
          have := (List.getElem?_eq_some_iff.mp hv)
          simp only [List.getElem_replicate] at this
          rw [← this.2]
          simp [alloc.vec.Vec.new]
      · intro i hfi
        change f.val[i]? = some true at hfi
        rw [e2] at hfi
        have hlt : i < ps.length := by
          by_contra hc
          rw [List.getElem?_append_right (by rw [h.finishedLen]; omega)] at hfi
          have := (List.getElem?_eq_some_iff.mp hfi)
          simp only [List.getElem_replicate] at this
          cases this.2
        rw [List.getElem?_append_left (by rw [h.finishedLen]; exact hlt)] at hfi
        obtain ⟨j, hj⟩ := h.finCanon i hfi
        exact ⟨j, show c.val[i]? = _ by rw [e0]; exact getElem?_append_of hj⟩
      · intro i j hfi hcj
        change f.val[i]? = some true at hfi
        change c.val[i]? = some (some j) at hcj
        rw [e2] at hfi
        rw [e0] at hcj
        have hlt : i < ps.length := by
          by_contra hc
          rw [List.getElem?_append_right (by rw [h.finishedLen]; omega)] at hfi
          have := (List.getElem?_eq_some_iff.mp hfi)
          simp only [List.getElem_replicate] at this
          cases this.2
        rw [List.getElem?_append_left (by rw [h.finishedLen]; exact hlt)] at hfi
        rw [List.getElem?_append_left (by rw [h.canonLen]; exact hlt)] at hcj
        show f.val[j.val]? = some true
        rw [e2]
        exact getElem?_append_of (h.canonFin i j hfi hcj)
    · refine ⟨pt, c, s, f, wt, a, rfl, ?_, ?_, ?_, ?_, ?_, fun h0 => ?_, ?_, ?_⟩
      · rw [e0]; simp
      · rw [e1]; simp
      · rw [e2]; simp
      · rw [e3]; simp
      · rw [e4]; simp
      · simp at h0
      · rw [hpl]; simp
      · rw [hrec]; simp

/-! ## `?` of the Rust -/

theorem branch_ok' {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl

theorem branch_err' {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl

theorem from_residual_err' (T : Type) {E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-! ## The keys of the classes -/

theorem classKey_unique {w : World} {R : Key} {dd n b dd' n' b' : Nat}
    (h : ClassKey w R dd n b) (h' : ClassKey w R dd' n' b') : dd = dd' ∧ n = n' ∧ b = b' := by
  obtain ⟨s, r, e, l⟩ := h
  obtain ⟨s', r', e', l'⟩ := h'
  rw [s] at s'
  cases s'
  refine ⟨rfl, r.symm.trans r', ?_⟩
  by_cases hb : b = 1
  · have := e'.mpr (e.mp hb)
    omega
  · have hb' : b' ≠ 1 := fun h1 => hb (e.mpr (e'.mp h1))
    omega

/-- Two roots with the same key of a class are of the same key (`SameKey`). -/
theorem sameKey_of_classKey {w : World} {R x : Key} {dd n b : Nat} (hR : ClassKey w R dd n b)
    (hx : ClassKey w x dd n b) : SameKey w R x := by
  refine ⟨hR.1.trans hx.1.symm, hR.2.1.trans hx.2.1.symm, fun d hd => ?_⟩
  rw [hR.1] at hd
  cases hd
  exact hR.2.2.1.symm.trans hx.2.2.1

/-- A root of the same key of a class has that key. -/
theorem classKey_of_sameKey {w : World} {R x : Key} {dd n b : Nat} (h : SameKey w R x)
    (hR : ClassKey w R dd n b) : ClassKey w x dd n b := by
  refine ⟨h.1.symm.trans hR.1, h.2.1.symm.trans hR.2.1, ?_, hR.2.2.2⟩
  exact hR.2.2.1.trans (h.2.2 dd hR.1)

theorem classesRep_mono {heap heap' : eval.heap.Heap} (he : HeapExtends heap heap') {w : World}
    {t : eval.table.KeyTable} {T : List Key} (h : ClassesRep heap w t T) :
    ClassesRep heap' w t T := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, fun dd n b r hr => ?_, h5⟩
  obtain ⟨x, hx, hk, hf⟩ := h4 dd n b r hr
  exact ⟨x, heapExtends_path he hx, hk, hf⟩

theorem reachedRep_mono {heap heap' : eval.heap.Heap} (he : HeapExtends heap heap') {w : World}
    {t : eval.table.KeyTable} (h : ReachedRep heap w t) : ReachedRep heap' w t := by
  refine ⟨h.1, fun a b c x hx => ?_⟩
  obtain ⟨h1, h2, h3, R, dd, hR, hs, hi⟩ := h.2 a b c x hx
  exact ⟨h1, h2, h3, R, dd, heapExtends_path he hR, hs, hi⟩

theorem partsRep_mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    (he : HeapExtends heap heap') {p : eval.query.table.Parts} {q : AParts}
    (h : PartsRep nodes heap p q) : PartsRep nodes heap' p q := by
  obtain ⟨⟨ls, h1, h2⟩, ⟨is, h3, h4⟩, ⟨os, h5, h6⟩⟩ := h
  exact ⟨⟨ls, h1, h2.imp fun _ _ hv => heapExtends_value he hv⟩,
    ⟨is, h3, h4.imp fun _ _ hv => heapExtends_value he hv⟩,
    ⟨os, h5, h6.imp fun _ _ hv => heapExtends_value he hv⟩⟩

theorem repRep_mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    (he : HeapExtends heap heap') {r : eval.query.table.Rep} {a : ARep}
    (h : RepRep nodes heap r a) : RepRep nodes heap' r a := by
  cases r <;> cases a <;> simp only [RepRep] at h ⊢
  · exact partsRep_mono he h
  · exact heapExtends_value he h
  · exact ⟨h.1, partsRep_mono he h.2⟩

/-- A record of the model stays one when the heap grows. -/
theorem recordRep_mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    (he : HeapExtends heap heap') {ps : List Place} {r : eval.query.table.Record} {a : ARec}
    (h : RecordRep nodes heap ps r a) : RecordRep nodes heap' ps r a := by
  obtain ⟨h1, ⟨ts, h2, h3⟩, h4, h5, h6⟩ := h
  exact ⟨repRep_mono he h1, ⟨ts, h2, h3.imp fun _ _ ht => heapExtends_thunk he ht⟩, h4, h5, h6⟩

/-- A world of the model stays one when the heap grows. -/
theorem worldRep_mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    (he : HeapExtends heap heap') {W : eval.query.world.World} {w : World} {wid : Bool}
    {ps : List Place} {T : List Key} (h : WorldRep nodes heap W w wid ps T) :
    WorldRep nodes heap' W w wid ps T := by
  obtain ⟨hk, ⟨t1, t2, t3, t4, t5, t6⟩, c1, c2, c3, c4, c5, hu, hc, hf, hcl, hr, hrn, hsl, had, haf,
    hdp, hrl, hdl, hnd, hgl, hfc, hcf⟩ := h
  refine ⟨hk, ⟨t1.imp fun _ _ hp => placeRep_mono (nodesMono_refl nodes) he hp, t2, t3, t4, t5, t6⟩,
    c1, c2, c3, c4, c5, hu, fun i j hij => ?_, fun i π r hπ hfi hr' => ?_,
    classesRep_mono he hcl, reachedRep_mono he hr, renamerRep_extend he hrn, hsl,
    fun i σ v hσ hv p hp => ?_,
    fun i v h1 h2 h3 => allFin_mono he (List.prefix_refl _) (fun _ h => h) (haf i v h1 h2 h3),
    QuerySearch.depthRep_extend he hdp, hrl, hdl, hnd,
    globalsMemo_mono he (List.prefix_refl _) (List.prefix_refl _) hgl, hfc, hcf⟩
  · obtain ⟨π1, π2, v, ks, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hc i j hij
    exact ⟨π1, π2, v, ks, a1, a2, a3, a4.imp fun _ _ hp => ⟨heapExtends_path he hp.1,
      heapExtends_path he hp.2⟩, a5, a6, a7, a8⟩
  · obtain ⟨a, ha, hrep⟩ := hf i π r hπ hfi hr'
    exact ⟨a, recordRep_mono he ha, hrep⟩
  · obtain ⟨ρ, h1, h2⟩ := had i σ v hσ hv p hp
    exact ⟨ρ, placeRep_mono (nodesMono_refl nodes) he h1, h2⟩

/-- The table of classes at the key of a root gives the path of its representative, and its class
is in the table. -/
theorem classes_get {heap : eval.heap.Heap} {w : World} {t : eval.table.KeyTable} {T : List Key}
    (h : ClassesRep heap w t T) {R : Key} {dd n b r : Nat} (hR : ClassKey w R dd n b)
    (hr : keyGet t dd n b = some r) : PathRep heap r (firstMet w T R) ∧ InT w T R := by
  obtain ⟨x, hx, hk, hf⟩ := h.2.2.2.1 dd n b r hr
  have hs := sameKey_of_classKey hR hk
  have hf' : T.find? (fun y => decide (SameKey w R y)) = some x := by
    rw [sameKey_pred hs]; exact hf
  rw [firstMet_find hf']
  exact ⟨hx, x, List.mem_of_find?_eq_some hf, hs⟩

theorem classes_absent {heap : eval.heap.Heap} {w : World} {t : eval.table.KeyTable}
    {T : List Key} (h : ClassesRep heap w t T) {R : Key} {dd n b : Nat}
    (hR : ClassKey w R dd n b) (hn : keyGet t dd n b = none) : ¬ InT w T R := by
  rintro ⟨x, hx, hk⟩
  exact h.2.2.2.2 x hx dd n b (classKey_of_sameKey hk hR) hn

/-- `KeyTable::insert` of the key of a root into the table of classes: the table holds the roots met
with the root, and `get` at the key gives its representative. -/
theorem classes_insert {heap : eval.heap.Heap} {w : World} {t : eval.table.KeyTable}
    {T : List Key} (h : ClassesRep heap w t T) {R : Key} {root : Usize} (hp : PathRep heap root.val R)
    {d n i : Usize} (hR : ClassKey w R d.val n.val i.val) (hroom : T.length + 2 ≤ Usize.max) :
    eval.table.KeyTable.insert t (d, n, i) root ⦃ p => ClassesRep heap w p.2 (ins w T R) ∧
      eval.table.KeyTable.get p.2 (d, n, i) ⦃ o =>
        ∃ x, o = some x ∧ PathRep heap x.val (firstMet w (ins w T R) R) ⦄ ⦄ := by
  obtain ⟨hwf, hlen, hkeys, hget, hall⟩ := h
  refine spec_mono (insert_spec t (d, n, i) root hwf (fun _ => by omega)) ?_
  rintro ⟨added, kt⟩ ⟨hins, hkw⟩
  have hkg := keyGet_inserted hins
  dsimp only at hkg
  have hrep : ClassesRep heap w kt (ins w T R) := by
    by_cases hin : InT w T R
    · -- the key is there: the table is kept
      have hT : ins w T R = T := by unfold ins; simp [hin]
      rw [hT]
      obtain ⟨x, hx, hk⟩ := hin
      have hne := hall x hx _ _ _ (classKey_of_sameKey hk hR)
      rcases hins with ⟨-, hnew, -⟩ | ⟨-, -, hkt⟩
      · exfalso
        obtain ⟨e, he, h1, h2, h3⟩ := entry_of_keyGet hne
        apply hnew e he
        rcases e with ⟨⟨a, b, c⟩, v⟩
        simp only at h1 h2 h3 ⊢
        rw [usize_ext h1, usize_ext h2, usize_ext h3]
      · rw [hkt]
        exact ⟨hwf, hlen, hkeys, hget, hall⟩
    · have hT : ins w T R = T ++ [R] := by unfold ins; simp [hin]
      rw [hT]
      have hnone : keyGet t d.val n.val i.val = none := by
        cases hk : keyGet t d.val n.val i.val with
        | none => rfl
        | some r => exact absurd (classes_get ⟨hwf, hlen, hkeys, hget, hall⟩ hR hk).2 hin
      have hfind : T.find? (fun y => decide (SameKey w R y)) = none := by
        cases hf : T.find? (fun y => decide (SameKey w R y)) with
        | none => rfl
        | some x =>
          have hk := List.find?_some hf
          exact absurd ⟨x, List.mem_of_find?_eq_some hf, of_decide_eq_true hk⟩ hin
      refine ⟨hkw, ?_, ?_, fun dd' n' b' r hr => ?_, fun x hx dd' n' b' hk => ?_⟩
      · rcases hins with ⟨-, -, he⟩ | ⟨-, -, hkt⟩
        · rw [he]; simp; omega
        · rw [hkt]; simp; omega
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hkeys x hx
        · simp at hx; subst hx; exact ⟨_, _, _, hR⟩
      · rw [hkg] at hr
        cases hk : keyGet t dd' n' b' with
        | some r' =>
          rw [hk] at hr
          simp only [Option.some_or, Option.some.injEq] at hr
          subst hr
          obtain ⟨x, hx1, hx2, hx3⟩ := hget dd' n' b' r' hk
          exact ⟨x, hx1, hx2, find_append hx3⟩
        | none =>
          rw [hk] at hr
          simp only [Option.none_or] at hr
          split at hr
          · rename_i hc
            obtain ⟨e1, e2, e3⟩ := hc
            simp only [Option.some.injEq] at hr
            subst hr e1 e2 e3
            refine ⟨R, hp, hR, ?_⟩
            rw [List.find?_append, hfind]
            simp [sameKey_refl]
          · cases hr
      · rw [hkg]
        rcases List.mem_append.mp hx with hx | hx
        · have := hall x hx dd' n' b' hk
          cases h' : keyGet t dd' n' b' with
          | some _ => simp
          | none => exact absurd h' this
        · simp at hx
          subst hx
          obtain ⟨e1, e2, e3⟩ := classKey_unique hR hk
          subst e1 e2 e3
          rw [hnone]
          simp
  refine ⟨hrep, spec_mono (get_spec kt (d, n, i) hkw) ?_⟩
  intro o ho
  have hk' := ho
  rw [show ((d, n, i) : Usize × Usize × Usize).1.val = d.val from rfl] at hk'
  cases o with
  | none =>
    exfalso
    obtain ⟨x, hxm, hxk⟩ := inT_ins_self (w := w) T R
    exact hrep.2.2.2.2 x hxm d.val n.val i.val (classKey_of_sameKey hxk hR) (by simpa using hk'.symm)
  | some x =>
    refine ⟨x, rfl, ?_⟩
    have hk2 : keyGet kt d.val n.val i.val = some x.val := by simpa using hk'.symm
    exact (classes_get hrep hR hk2).1

/-! ## `World::root_reached` -/

/-- The fields of a world followed by a value of `α`: the type of `tup`. -/
abbrev WTup (α : Type) : Type :=
  ir.program.Program × ir.annotations.Annotations × eval.context.Tables × eval.request.Request ×
    eval.query.world.Kind × Usize × Usize × eval.query.table.PlaceTable ×
    alloc.vec.Vec (Option Usize) × alloc.vec.Vec (alloc.vec.Vec eval.query.canon.Swap) ×
    alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
    alloc.vec.Vec eval.outcome.Place × Usize × Usize × eval.table.KeyTable × eval.table.KeyTable ×
    eval.query.canon.Renamer × eval.query.table.DepthTable × eval.table.KeyTable ×
    alloc.vec.Vec eval.query.world.Globals × α

/-- The fields of a world followed by `x`: what the loops of `world.rs` give back. -/
def tup {α : Type} (W : eval.query.world.World) (x : α) :=
  (W.ctx.program, W.ctx.annotations, W.ctx.tables, W.ctx.request, W.kind, W.rows_limit,
    W.depth_limit, W.table, W.canon, W.swaps, W.finished, W.waiting, W.asked, W.wanted, W.runs,
    W.gives, W.classes, W.reached, W.renamer, W.depths, W.globals, W.global_sets, x)

/-- The loop of `root_reached`: whether some state is at the instance `target`. -/
theorem root_reached_loop_spec (W : eval.query.world.World) (target : Usize)
    (states : alloc.vec.Vec eval.query.world.Reached) :
    eval.query.world.World.root_reached_loop W target states false 0#usize ⦃ r =>
      r = tup W (decide (∃ s ∈ states.val, s.«instance» = target)) ⦄ := by
  unfold eval.query.world.World.root_reached_loop
  apply loop.spec_decr_nat
    (measure := fun q : Bool × Usize => if q.1 then 0 else states.val.length + 1 - q.2.val)
    (inv := fun q => q.2.val ≤ states.val.length ∧
      (q.1 = true ↔ ∃ s ∈ states.val.take q.2.val, s.«instance» = target) ∧
      (q.1 = true → ∃ s ∈ states.val, s.«instance» = target))
  · rintro ⟨found, i⟩ ⟨hi, hf, hf'⟩
    dsimp only at hi hf hf' ⊢
    unfold eval.query.world.World.root_reached_loop.body
    cases found with
    | true =>
      simp only [↓reduceIte, spec_ok]
      simp only [tup, Prod.mk.injEq, true_and]
      exact (decide_eq_true (hf' rfl)).symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : i < alloc.vec.Vec.len states
      · simp only [hlt, ↓reduceIte]
        have hlt' : i.val < states.val.length := by simpa using hlt
        obtain ⟨s, hs⟩ : ∃ s, states.val[i.val]? = some s :=
          ⟨_, List.getElem?_eq_getElem hlt'⟩
        rw [vec_index_ok hs, bind_ok]
        obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
        rw [hi2, bind_ok, spec_ok]
        have hi2' : i2.val = i.val + 1 := by simpa using hi2v
        have htake : states.val.take i2.val = states.val.take i.val ++ [s] := by
          rw [hi2', List.take_add_one, hs]; rfl
        refine ⟨⟨show i2.val ≤ _ by omega, ?_, ?_⟩, ?_⟩
        · show _ ↔ ∃ s ∈ states.val.take i2.val, _
          rw [htake]
          simp only [decide_eq_true_eq, List.mem_append, List.mem_singleton]
          constructor
          · intro h; exact ⟨s, Or.inr rfl, h⟩
          · rintro ⟨s', hs' | rfl, he⟩
            · exact absurd (hf.mpr ⟨s', hs', he⟩) (by simp)
            · exact he
        · intro h
          exact ⟨s, List.mem_of_getElem? hs, of_decide_eq_true h⟩
        · dsimp only
          split <;> omega
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hi' : i.val = states.val.length := by
          have : ¬ i.val < states.val.length := by simpa using hlt
          omega
        rw [hi', List.take_length] at hf
        simp only [tup, Prod.mk.injEq, true_and]
        cases hd : decide (∃ s ∈ states.val, s.«instance» = target)
        · rfl
        · exact absurd (hf.mpr (of_decide_eq_true hd)) (by simp)
  · exact ⟨by simp, by simp, by simp⟩

/-- A bound on growth: monotone, and at least its argument. The functions of the Rust that this part
takes as premises grow the load by at most `g`. -/
def Grows (g : Nat → Nat) : Prop := Monotone g ∧ ∀ n, n ≤ g n

/-- The load of a world and its heap: the cells, the cells they hold (`kidsSum`, which bounds the
stacks of `Renamer::cell` and `all_below`), the entries of the memo of the renamer, and the
places. -/
def load (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) : Nat :=
  heap.cells.val.length + kidsSum heap heap.cells.val.length + W.renamer.memo.entries.val.length +
    ps.length

/-- The growth of the load by one function that adds cells: the cells at most `2 n + 1` and
`3 n * n` more (`Renamer::place`), the memo `n` more, and the cells held to `g n`. -/
def stepF (g : Nat → Nat) (n : Nat) : Nat := 2 * n + 1 + 3 * n * n + g n

theorem grows_stepF {g : Nat → Nat} (hg : Grows g) : Grows (stepF g) := by
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · have h1 : g a ≤ g b := hg.1 hab
    have h2 : a * a ≤ b * b := Nat.mul_le_mul hab hab
    unfold stepF
    nlinarith
  · unfold stepF
    omega

theorem le_stepF {g : Nat → Nat} (n : Nat) : g n ≤ stepF g n := by
  unfold stepF
  omega

theorem stepF_ge (g : Nat → Nat) (n : Nat) : 2 * n + 1 + g n ≤ stepF g n := by
  unfold stepF
  generalize 3 * n * n = m
  omega

theorem iterate_mono {f : Nat → Nat} (hf : Grows f) (k : Nat) : Monotone f^[k] := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    intro a b h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hf.1 (ih h)

theorem iterate_le_iterate {f : Nat → Nat} (hf : Grows f) {k k' : Nat} (h : k ≤ k') (n : Nat) :
    f^[k] n ≤ f^[k'] n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ih (hf.2 _)

/-- **Premise (part C4, and the cells of `cells.rs`): the cells held by new cells.** The functions
that add cells to the heap in `canonicalize` (`path_of`, `zero_to_one`, `make_instance` of an
instance with no arguments, `Renamer::cell`), under the premises of their proven specs, grow the
cells held (`kidsSum`) to at most `g` of the cells and the cells held before. Proven for
`g := kidsG` (`kidsSpec_holds`, `Proofs/Query/RustKids.lean`); the spans of the cells lie in their
chunks by `WfHeap` (`Lists.spansIn_of_wf`), so a chunk that grows keeps what an old cell holds. -/
def KidsSpec (nodes : List ir.program.Node) (g : Nat → Nat) : Prop :=
  (∀ (heap : eval.heap.Heap) (segs : Slice eval.heap.Seg) (k : Key), WfHeap nodes heap →
    List.Forall₂ SegRep segs.val k → heap.cells.val.length + segs.val.length < Usize.max →
    eval.query.canon.path_of heap segs ⦃ r => kidsSum r.2 r.2.cells.val.length ≤
      g (heap.cells.val.length + kidsSum heap heap.cells.val.length) ⦄) ∧
  (∀ (heap : eval.heap.Heap) (path : Usize) (k : Key), WfHeap nodes heap →
    PathRep heap path.val k → heap.cells.val.length + k.length < Usize.max →
    eval.query.canon.zero_to_one heap path ⦃ r => kidsSum r.2 r.2.cells.val.length ≤
      g (heap.cells.val.length + kidsSum heap heap.cells.val.length) ⦄) ∧
  (∀ (heap : eval.heap.Heap) (d p : Usize) (dl : Nat) (k : Key), WfHeap nodes heap →
    heap.cells.val.length + 2 ≤ Usize.max → NatRep d dl → PathRep heap p.val k →
    eval.cells.make_instance heap d p (alloc.vec.Vec.new eval.heap.Arg) ⦃ r =>
      kidsSum r.2 r.2.cells.val.length ≤
        g (heap.cells.val.length + kidsSum heap heap.cells.val.length) ⦄) ∧
  (∀ (r : eval.query.canon.Renamer) (heap : eval.heap.Heap) (s : eval.query.canon.Swap)
    (id : Usize) (Ra Rb : Key), WfHeap nodes heap → WfExprs nodes →
    RenamerRep nodes heap r → PathRep heap s.a.val Ra → PathRep heap s.b.val Rb →
    Incomparable Ra Rb → Stands nodes heap id.val →
    2 * kidsSum heap (id.val + 1) + 2 ≤ Usize.max →
    heap.cells.val.length + (id.val + 1) * (id.val + Ra.length + Rb.length + 1) + 1 ≤
      Usize.max →
    r.memo.entries.val.length + id.val + 2 ≤ Usize.max →
    eval.query.canon.Renamer.cell r heap s id ⦃ q => kidsSum q.2.2 q.2.2.cells.val.length ≤
      g (heap.cells.val.length + kidsSum heap heap.cells.val.length) ⦄)

/-- The cells held after `Renamer::place`, from those after `Renamer::cell` of its frame. -/
theorem kids_place {nodes : List ir.program.Node} {g : Nat → Nat} (hK : KidsSpec nodes g)
    {r : eval.query.canon.Renamer} {heap : eval.heap.Heap} {s : eval.query.canon.Swap}
    {p : eval.outcome.Place} {Ra Rb : Key} {π : Place} (hw : WfHeap nodes heap)
    (hwe : WfExprs nodes) (hr : RenamerRep nodes heap r) (ha : PathRep heap s.a.val Ra)
    (hb : PathRep heap s.b.val Rb) (hinc : Incomparable Ra Rb) (hp : PlaceRep nodes heap p π)
    (hroomS : 2 * kidsSum heap (p.frame.val + 1) + 2 ≤ Usize.max)
    (hroomC : heap.cells.val.length + (p.frame.val + 1) * (p.frame.val + Ra.length + Rb.length + 1)
      + 1 ≤ Usize.max)
    (hroomM : r.memo.entries.val.length + p.frame.val + 2 ≤ Usize.max) :
    eval.query.canon.Renamer.place r heap s p ⦃ q => kidsSum q.2.2 q.2.2.cells.val.length ≤
      g (heap.cells.val.length + kidsSum heap heap.cells.val.length) ⦄ := by
  unfold eval.query.canon.Renamer.place
  have hs : Stands nodes heap p.frame.val := Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hp.1⟩)))
  refine spec_bind (hK.2.2.2 r heap s p.frame Ra Rb hw hwe hr ha hb hinc hs hroomS hroomC hroomM) ?_
  rintro ⟨i, r1, h1⟩ hk
  exact (spec_ok _).mpr hk

/-- Two specs of one call. -/
theorem spec_and {α : Type} {x : Result α} {P Q : α → Prop} (hP : x ⦃ P ⦄) (hQ : x ⦃ Q ⦄) :
    x ⦃ r => P r ∧ Q r ⦄ := by
  obtain ⟨v, hv, hp⟩ := spec_imp_exists hP
  rw [hv, spec_ok] at hQ
  rw [hv, spec_ok]
  exact ⟨hp, hQ⟩

/-- `W'` keeps what `ensure` relies on of `W`: a finished place stays finished, a decided place
stays decided as it was, the places waiting are kept and the places added do not wait, and the
places wanted are kept. -/
def Keeps (W W' : eval.query.world.World) : Prop :=
  (∀ i : Nat, W.finished.val[i]? = some true → W'.finished.val[i]? = some true) ∧
  (∀ (i : Nat) (j : Usize), W.canon.val[i]? = some (some j) → W'.canon.val[i]? = some (some j)) ∧
  (∃ k, W'.waiting.val = W.waiting.val ++ List.replicate k false) ∧ W'.wanted = W.wanted

theorem keeps_same {W W' : eval.query.world.World} (h1 : W'.finished = W.finished)
    (h2 : W'.canon = W.canon) (h3 : W'.waiting = W.waiting) (h4 : W'.wanted = W.wanted) :
    Keeps W W' :=
  ⟨fun i h => by rw [h1]; exact h, fun i j h => by rw [h2]; exact h,
    ⟨0, by rw [h3]; simp⟩, h4⟩

theorem keeps_refl (W : eval.query.world.World) : Keeps W W := keeps_same rfl rfl rfl rfl

theorem keeps_trans {W W' W'' : eval.query.world.World} (h : Keeps W W') (h' : Keeps W' W'') :
    Keeps W W'' := by
  obtain ⟨a1, a2, ⟨k, a3⟩, a4⟩ := h
  obtain ⟨b1, b2, ⟨k', b3⟩, b4⟩ := h'
  exact ⟨fun i hi => b1 i (a1 i hi), fun i j hi => b2 i j (a2 i j hi),
    ⟨k + k', by rw [b3, a3, List.append_assoc, List.replicate_add]⟩, b4.trans a4⟩

/-- A world padded by `World::id` keeps the one before. -/
theorem keeps_padded {W W' : eval.query.world.World} {k : Nat} (h : Padded W W' k) :
    Keeps W W' := by
  obtain ⟨t, c, s, f, wt, a, rfl, hc, -, hf, hwt, -⟩ := h
  refine ⟨fun i hi => ?_, fun i j hi => ?_, ⟨k, hwt⟩, rfl⟩
  · show f.val[i]? = some true
    rw [hf]; exact getElem?_append_of hi
  · show c.val[i]? = some (some j)
    rw [hc]; exact getElem?_append_of hi

/-- `W'` keeps the places asked for of `W` at the ids of `S`. -/
def AskedKeep (W W' : eval.query.world.World) (S : Nat → Prop) : Prop :=
  ∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), S i → W.asked.val[i]? = some v →
    W'.asked.val[i]? = some v

theorem askedKeep_refl (W : eval.query.world.World) (S : Nat → Prop) : AskedKeep W W S :=
  fun _ _ _ h => h

theorem askedKeep_trans {W W' W'' : eval.query.world.World} {S : Nat → Prop}
    (h : AskedKeep W W' S) (h' : AskedKeep W' W'' S) : AskedKeep W W'' S :=
  fun i v hi hv => h' i v hi (h i v hi hv)

theorem askedKeep_sub {W W' : eval.query.world.World} {S S' : Nat → Prop}
    (h : AskedKeep W W' S) (hs : ∀ i, S' i → S i) : AskedKeep W W' S' :=
  fun i v hi hv => h i v (hs i hi) hv

theorem askedKeep_same {W W' : eval.query.world.World} (h : W'.asked = W.asked) (S : Nat → Prop) :
    AskedKeep W W' S :=
  fun _ _ _ hv => by rw [h]; exact hv

theorem askedKeep_padded {W W' : eval.query.world.World} {k : Nat} (h : Padded W W' k)
    (S : Nat → Prop) : AskedKeep W W' S := by
  obtain ⟨t, c, s, f, wt, a, rfl, -, -, -, -, ha, -⟩ := h
  intro i v _ hv
  show a.val[i]? = some v
  rw [ha]; exact getElem?_append_of hv

/-- `Keeps`, and the places asked for are kept. -/
def KeepsA (W W' : eval.query.world.World) : Prop :=
  Keeps W W' ∧ AskedKeep W W' (fun _ => True)

theorem keepsA_same {W W' : eval.query.world.World} (h1 : W'.finished = W.finished)
    (h2 : W'.canon = W.canon) (h3 : W'.waiting = W.waiting) (h4 : W'.wanted = W.wanted)
    (h5 : W'.asked = W.asked) : KeepsA W W' :=
  ⟨keeps_same h1 h2 h3 h4, askedKeep_same h5 _⟩

theorem keepsA_refl (W : eval.query.world.World) : KeepsA W W :=
  ⟨keeps_refl W, askedKeep_refl W _⟩

theorem keepsA_trans {W W' W'' : eval.query.world.World} (h : KeepsA W W') (h' : KeepsA W' W'') :
    KeepsA W W'' :=
  ⟨keeps_trans h.1 h'.1, askedKeep_trans h.2 h'.2⟩

theorem keepsA_padded {W W' : eval.query.world.World} {k : Nat} (h : Padded W W' k) :
    KeepsA W W' :=
  ⟨keeps_padded h, askedKeep_padded h _⟩

/-- `W'` keeps the record of every place finished in `W`. -/
def RecKeep (W W' : eval.query.world.World) : Prop :=
  ∀ (i : Nat) (r : eval.query.table.Record), W.finished.val[i]? = some true →
    W.table.records.val[i]? = some r → W'.table.records.val[i]? = some r

/-- The memo of the global reads (`globals`, `global_sets`) is kept. Of the functions of the
world, only `World::global_reads_of` writes it (world.rs, at the end of each of its two branches
that compute), and no function of the world calls `global_reads` or `global_reads_of` (only the
machine and `global_places` call `global_reads`), so every function that `global_reads_of` calls,
the walk among them, keeps it. -/
def MemoKeep (W W' : eval.query.world.World) : Prop :=
  W'.globals = W.globals ∧ W'.global_sets = W.global_sets

theorem MemoKeep.refl (W : eval.query.world.World) : MemoKeep W W := ⟨rfl, rfl⟩

theorem MemoKeep.trans {W W' W'' : eval.query.world.World} (a : MemoKeep W W')
    (b : MemoKeep W' W'') : MemoKeep W W'' :=
  ⟨b.1.trans a.1, b.2.trans a.2⟩

/-- `KeepsA`, the records of the finished places, and the memo of the global reads. -/
def KeepsR (W W' : eval.query.world.World) : Prop :=
  KeepsA W W' ∧ RecKeep W W' ∧ MemoKeep W W'

theorem recKeep_same {W W' : eval.query.world.World}
    (h : W'.table.records = W.table.records) : RecKeep W W' :=
  fun _ _ _ hr => by rw [h]; exact hr

theorem keepsR_refl (W : eval.query.world.World) : KeepsR W W :=
  ⟨keepsA_refl W, recKeep_same rfl, MemoKeep.refl W⟩

theorem keepsR_trans {W W' W'' : eval.query.world.World} (h : KeepsR W W') (h' : KeepsR W' W'') :
    KeepsR W W'' :=
  ⟨keepsA_trans h.1 h'.1, fun i r hf hr => h'.2.1 i r (h.1.1.1 i hf) (h.2.1 i r hf hr),
    h.2.2.trans h'.2.2⟩

theorem keepsR_same {W W' : eval.query.world.World} (h1 : W'.finished = W.finished)
    (h2 : W'.canon = W.canon) (h3 : W'.waiting = W.waiting) (h4 : W'.wanted = W.wanted)
    (h5 : W'.asked = W.asked) (h6 : W'.table.records = W.table.records)
    (h7 : W'.globals = W.globals) (h8 : W'.global_sets = W.global_sets) : KeepsR W W' :=
  ⟨keepsA_same h1 h2 h3 h4 h5, recKeep_same h6, h7, h8⟩

/-- `RecKeep` through a world that keeps the finished places. -/
theorem recKeep_trans {W W' W'' : eval.query.world.World} (h : RecKeep W W')
    (hf : ∀ i : Nat, W.finished.val[i]? = some true → W'.finished.val[i]? = some true)
    (h' : RecKeep W' W'') : RecKeep W W'' :=
  fun i r hi hr => h' i r (hf i hi) (h i r hi hr)

/-- Setting the record of an id not finished in `W0` keeps the records of `W0`. -/
theorem recKeep_set {W0 W W' : eval.query.world.World} (h : RecKeep W0 W) {i0 : Nat}
    {r0 : eval.query.table.Record} (hf0 : W0.finished.val[i0]? = some false)
    (ht : W'.table.records.val = W.table.records.val.set i0 r0) : RecKeep W0 W' := by
  intro i r hi hr
  have hne : i0 ≠ i := by
    rintro rfl
    rw [hf0] at hi
    cases hi
  rw [ht, List.getElem?_set_ne hne]
  exact h i r hi hr

theorem keepsR_padded {W W' : eval.query.world.World} {k : Nat} (h : Padded W W' k) :
    KeepsR W W' := by
  refine ⟨keepsA_padded h, fun i r _ hr => ?_, ?_⟩
  · obtain ⟨t, c, s, f, wt, a, rfl, -, -, -, -, -, -, -, ht⟩ := h
    exact getElem?_take_eq ht hr
  · obtain ⟨t, c, s, f, wt, a, rfl, -⟩ := h
    exact MemoKeep.refl W

/-- A miss identifies a physical slot. `recall` interns its argument before testing
the finished flag, even when it returns immediately. -/
structure Unfin (W : eval.query.world.World) (ps : List Place) (σ : Place) : Prop where
  mem : σ ∈ ps
  flag : ∀ i : Nat, ps[i]? = some σ → W.finished.val[i]? = some false

instance {W : eval.query.world.World} {ps : List Place} {σ : Place} :
    CoeFun (Unfin W ps σ) (fun _ => ∀ i : Nat, ps[i]? = some σ → W.finished.val[i]? = some false) :=
  ⟨Unfin.flag⟩

/-- **Premise (part C9d): the walk to a root.** From a world of the model, `walk` (not `wild`) gives
the instances that `AInstanceAt` reaches at the root, or a place on the walk (`WalkDem`) whose record
it needs, which is not finished (`recall` gave `Err`); the heap grows, the world stays a world of the model with more places and the same roots
met, and its context and tables `classes` and `reached` are kept, and what `ensure` relies on
(`Keeps`), and the places asked for (`KeepsA`). With room for `g` of the load,
the load grows to at most that. The world is of the context `ctx` (the walk reads its program,
evidence and request), whose request stands for the request of `w` on the heap. -/
def WalkSpec (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) (wid : Bool)
    (g : Nat → Nat) : Prop :=
  ∀ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (root : Usize) (R : Key), W.ctx = ctx → RequestRep heap ctx.request w.ctx.req →
    WfHeap nodes heap → WorldRep nodes heap W w wid ps T →
    PathRep heap root.val R → g (load W heap ps) + 2 ≤ Usize.max →
    eval.query.world.World.walk W heap root false ⦃ r =>
      HeapExtends heap r.2.2 ∧ WfHeap nodes r.2.2 ∧ (CellsSmall heap → CellsSmall r.2.2) ∧
      r.2.1.ctx = W.ctx ∧ KeepsR W r.2.1 ∧
      r.2.1.classes = W.classes ∧ r.2.1.reached = W.reached ∧
      ∃ ps', ps <+: ps' ∧ load r.2.1 r.2.2 ps' ≤ g (load W heap ps) ∧
      WorldRep nodes r.2.2 r.2.1 w wid ps' T ∧
      match r.1 with
      | .Ok x => ∀ I, (∃ s ∈ x.1.val, InstanceRep nodes r.2.2 s.«instance».val I) ↔
          ∃ rs, AInstanceAt w R I rs
      | .Err q => ∃ σ, PlaceRep nodes r.2.2 q σ ∧ WalkDem w (ToRoot R) σ ∧ Unfin r.2.1 ps' σ ⦄

/-- A world with another table `reached` that holds what `AInstanceAt` reaches. -/
theorem worldRep_reached {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {W : eval.query.world.World} {w : World} {wid : Bool} {ps : List Place} {T : List Key}
    (h : WorldRep nodes heap W w wid ps T) {t : eval.table.KeyTable} (ht : ReachedRep heap w t) :
    WorldRep nodes heap { W with reached := t } w wid ps T :=
  ⟨h.kind, h.table, h.canonLen, h.swapsLen, h.finishedLen, h.waitingLen, h.askedLen, h.undecided,
    h.canon, h.finished, h.classes, ht, h.renamer, h.swapsLe, h.askedDem, h.askedFin, h.depths,
    h.rowsLimit, h.depthLimit, h.askedNodup, h.globals, h.finCanon, h.canonFin⟩

/-- `KeyTable::insert` into the table `reached` of whether the row of a root is reached. -/
theorem reached_insert {heap : eval.heap.Heap} {w : World} {t : eval.table.KeyTable}
    (h : ReachedRep heap w t) {root : Usize} {R : Key} (hp : PathRep heap root.val R) {dd : Nat}
    (hdd : w.ctx.evidence.site (Demand.zeroToOne R) = some dd) (x : Usize)
    (hx : x.val ≤ 1) (hxr : x.val = 1 ↔ Ren.Reached w R dd)
    (hroom : t.entries.val.length + 2 ≤ Usize.max) :
    eval.table.KeyTable.insert t (root, 0#usize, 0#usize) x ⦃ r => ReachedRep heap w r.2 ∧
      r.2.entries.val.length ≤ t.entries.val.length + 1 ⦄ := by
  refine spec_mono (insert_spec t _ x h.1 (fun _ => hroom)) ?_
  rintro ⟨added, t'⟩ ⟨hins, hw'⟩
  refine ⟨⟨hw', fun a b c y hy => ?_⟩, ?_⟩
  rotate_left
  · rcases hins with ⟨-, -, he⟩ | ⟨-, -, he⟩
    · simp [he]
    · simp [he]
  have hkg := keyGet_inserted hins a b c
  dsimp only at hkg
  rw [hkg] at hy
  cases hk : keyGet t a b c with
  | some y' =>
    rw [hk] at hy
    simp only [Option.some_or, Option.some.injEq] at hy
    subst hy
    exact h.2 a b c y' hk
  | none =>
    rw [hk] at hy
    simp only [Option.none_or] at hy
    split at hy
    · rename_i hc
      obtain ⟨e1, e2, e3⟩ := hc
      simp only [Option.some.injEq] at hy
      subst hy
      refine ⟨by simpa using e2.symm, by simpa using e3.symm, hx, R, dd, e1 ▸ hp, hdd, hxr⟩
    · cases hy

/-- **`World::root_reached`**: whether `AInstanceAt` reaches the row of a root at its site
definition, from the table `reached` or by the walk to the root, which it then records; or a place
on the walk whose record the walk needs. -/
theorem root_reached_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) {w : World} {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hw : WfHeap nodes heap)
    {W : eval.query.world.World} (hwalk : WalkSpec nodes W.ctx w wid g)
    (hreq : RequestRep heap W.ctx.request w.ctx.req)
    {ps : List Place} {T : List Key} (h : WorldRep nodes heap W w wid ps T)
    {root : Usize} {R : Key} (hp : PathRep heap root.val R) {dd : Usize}
    (hdd : w.ctx.evidence.site (Demand.zeroToOne R) = some dd.val) (hddl : dd.val < nameLimit)
    (hroom : stepF g (stepF g (load W heap ps)) + 2 ≤ Usize.max)
    (hroomR : W.reached.entries.val.length + 2 ≤ Usize.max) :
    eval.query.world.World.root_reached W heap root dd ⦃ r =>
      HeapExtends heap r.2.2 ∧ WfHeap nodes r.2.2 ∧ (CellsSmall heap → CellsSmall r.2.2) ∧
      r.2.1.ctx = W.ctx ∧ KeepsR W r.2.1 ∧
      r.2.1.classes = W.classes ∧
      r.2.1.reached.entries.val.length ≤ W.reached.entries.val.length + 1 ∧
      ∃ ps', ps <+: ps' ∧
      load r.2.1 r.2.2 ps' ≤ stepF g (stepF g (load W heap ps)) ∧
      WorldRep nodes r.2.2 r.2.1 w wid ps' T ∧
      match r.1 with
      | .Ok b => b = decide (Ren.Reached w R dd.val)
      | .Err q => ∃ σ, PlaceRep nodes r.2.2 q σ ∧ WalkDem w (ToRoot R) σ ∧ Unfin r.2.1 ps' σ ⦄ := by
  unfold eval.query.world.World.root_reached
  refine spec_bind (get_spec W.reached (root, 0#usize, 0#usize) h.reached.1) ?_
  intro o ho
  cases o with
  | some x =>
    rw [spec_ok]
    have hS := grows_stepF hg
    refine ⟨heapExtends_refl _, hw, id, rfl, keepsR_refl W, rfl, Nat.le_succ _, ps, List.prefix_refl _,
      le_trans (hS.2 _) (hS.2 _), h, ?_⟩
    have hk : keyGet W.reached root.val 0 0 = some x.val := by simpa using ho.symm
    obtain ⟨-, -, hx1, R', dd', hR', hs', hiff⟩ := h.reached.2 _ _ _ _ hk
    have e1 := Lists.pathFun hp _ hR'
    subst e1
    rw [hdd] at hs'
    cases hs'
    show decide (x = 1#usize) = decide (Ren.Reached w R dd.val)
    have : x = 1#usize ↔ Ren.Reached w R dd.val := by
      rw [← hiff]
      constructor
      · rintro rfl; rfl
      · intro h1; exact usize_ext (by simpa using h1)
    simp only [this]
  | none =>
    have hS := grows_stepF hg
    have hL0 : load W heap ps ≤ stepF g (load W heap ps) := hS.2 _
    have hL1 := hS.2 (stepF g (load W heap ps))
    have hcl : heap.cells.val.length ≤ load W heap ps := by unfold load; omega
    obtain ⟨target, heap1, hmk, hext1, hlen1, hw1, htgt, hsm1, -⟩ :=
      gv_make_instance (Lemma.Machine.gvInternAt_of hn) hw (by omega)
        (dl := dd.val) ⟨rfl, hddl⟩ hp
    have hk1 := hK.2.2.1 heap dd root dd.val R hw (by omega) ⟨rfl, hddl⟩ hp
    rw [hmk, spec_ok] at hk1
    rw [hmk, bind_ok]
    have h1 : WorldRep nodes heap1 W w wid ps T := worldRep_mono hext1 h
    have hgk : g (heap.cells.val.length + kidsSum heap heap.cells.val.length) ≤
        g (load W heap ps) := hg.1 (by unfold load; omega)
    have hld1 : load W heap1 ps ≤ stepF g (load W heap ps) := by
      have hs := stepF_ge g (load W heap ps)
      have : load W heap1 ps ≤ load W heap ps + 1 + g (load W heap ps) := by
        unfold load at hgk ⊢; simp only at hk1; omega
      omega
    have hgm : g (load W heap1 ps) ≤ stepF g (stepF g (load W heap ps)) :=
      le_trans (hg.1 hld1) (le_stepF _)
    step with hwalk W heap1 ps T root R rfl (gv_requestRep_ext hext1 hreq) hw1 h1
      (pathRep_mono hext1 hp) (by omega) as
      ⟨r, W1, heap2, hext2, hw2, hsm2, hctx, hkp, hcls, hrch, ps', hps', hlen2, h2, hres⟩
    have hsm12 : CellsSmall heap → CellsSmall heap2 := fun h => hsm2 (hsm1 h)
    cases r with
    | Err q =>
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      exact ⟨heapExtends_trans hext1 hext2, hw2, hsm12, hctx, hkp, hcls, by rw [hrch]; omega, ps', hps',
        by omega, h2, hres⟩
    | Ok val =>
      rw [branch_ok', bind_ok]
      obtain ⟨states, lists⟩ := val
      step with root_reached_loop_spec W1 target states as ⟨p, a, t, r1, k, i, i1, pt, v, v1, v2,
        v3, v4, v5, i2, i3, kt, kt1, r2, dt, kt2, v6, found, hfound⟩
      simp only [tup, Prod.mk.injEq] at hfound
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl⟩ := hfound
      have hiff : (∃ s ∈ states.val, s.«instance» = target) ↔ Ren.Reached w R dd.val := by
        have hI := hres (.mk dd.val R [])
        rw [← show (∃ rs, AInstanceAt w R (.mk dd.val R []) rs) ↔ Ren.Reached w R dd.val from
          Iff.rfl, ← hI]
        have htgt2 := heapExtends_instance hext2 htgt
        constructor
        · rintro ⟨s, hs, he⟩
          exact ⟨s, hs, he ▸ htgt2⟩
        · rintro ⟨s, hs, hI'⟩
          refine ⟨s, hs, usize_ext ?_⟩
          exact ((wfHeap_iff.mp hw2).2.1.inst _ _ _ hI' htgt2)
      have hR2 := h2.reached
      have hp2 := heapExtends_path hext2 (pathRep_mono hext1 hp)
      have hroom2 : W1.reached.entries.val.length + 2 ≤ Usize.max := by rw [hrch]; exact hroomR
      by_cases hf : (∃ s ∈ states.val, s.«instance» = target)
      · have hd : decide (∃ s ∈ states.val, s.«instance» = target) = true := decide_eq_true hf
        simp only [hd, ↓reduceIte]
        refine spec_bind (reached_insert hR2 hp2 hdd 1#usize (by simp) (by simp [← hiff, hf])
          hroom2) ?_
        rintro ⟨added, kt3⟩ ⟨hkt3, hkl⟩
        refine (spec_ok _).mpr ?_
        refine ⟨heapExtends_trans hext1 hext2, hw2, hsm12, hctx,
          keepsR_trans hkp (keepsR_same rfl rfl rfl rfl rfl rfl rfl rfl),
          hcls, by rw [← hrch]; exact hkl, ps',
          hps', hlen2.trans hgm, worldRep_reached h2 hkt3, ?_⟩
        show true = decide (Ren.Reached w R dd.val)
        rw [decide_eq_true (hiff.mp hf)]
      · have hd : decide (∃ s ∈ states.val, s.«instance» = target) = false := decide_eq_false hf
        simp only [hd, Bool.false_eq_true, ↓reduceIte]
        refine spec_bind (reached_insert hR2 hp2 hdd 0#usize (by simp)
          (by simp only [← hiff]; simp [hf]) hroom2) ?_
        rintro ⟨added, kt3⟩ ⟨hkt3, hkl⟩
        refine (spec_ok _).mpr ?_
        refine ⟨heapExtends_trans hext1 hext2, hw2, hsm12, hctx,
          keepsR_trans hkp (keepsR_same rfl rfl rfl rfl rfl rfl rfl rfl),
          hcls, by rw [← hrch]; exact hkl, ps',
          hps', hlen2.trans hgm, worldRep_reached h2 hkt3, ?_⟩
        show false = decide (Ren.Reached w R dd.val)
        rw [decide_eq_false (fun h' => hf (hiff.mpr h'))]

/-! ## `key_rows` -/

theorem rowsRev_zero (l : List Nat) : Key.rowsRev (0 :: l) = Key.rowsRev l := by
  rcases l with _ | ⟨y, l⟩
  · simp [Key.rowsRev]
  · rw [Ren.rowsRev_cons2]; simp

/-- A part after a key adds a row exactly when it is a position and the key ends in a label. -/
theorem rows_snoc_eq (k : Key) (s : Segment) :
    Key.rows (k ++ [s]) =
      Key.rows k + if s.kind = 2 ∧ k.getLast?.map Segment.kind = some 0 then 1 else 0 := by
  unfold Key.rows
  rw [List.reverse_append]
  induction k using List.reverseRecOn with
  | nil => simp [Ren.rowsRev_one, Key.rowsRev]
  | append_singleton q t _ =>
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.map_cons, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, Option.map_some, Option.some.injEq, Ren.rowsRev_cons2]
    split <;> simp_all [rowsRev_zero]

/-- `key_rows`: the rows that the path of a key passes through. -/
theorem key_rows_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) (path : Usize) (k : Key) (hp : PathRep heap path.val k) :
    eval.query.astep.key_rows heap path ⦃ r => r.val = Key.rows k ⦄ := by
  unfold eval.query.astep.key_rows
  refine spec_bind (Encode.path_segments_spec heap hw path k hp) ?_
  rintro segs ⟨hs, -⟩
  have hkl := hs.length_eq
  have hmax : segs.val.length ≤ Usize.max := segs.property
  unfold eval.query.astep.key_rows_loop
  apply loop.spec_decr_nat
    (measure := fun q : Usize × Usize => segs.val.length + 1 - q.2.val)
    (inv := fun q => 1 ≤ q.2.val ∧ (q.2.val ≤ segs.val.length ∨ q.2.val = 1) ∧
      q.1.val < q.2.val ∧ q.1.val = Key.rows (k.take q.2.val))
  · rintro ⟨rows, i⟩ ⟨h1, hle, hlt, hr⟩
    dsimp only at h1 hle hlt hr ⊢
    unfold eval.query.astep.key_rows_loop.body
    by_cases hc : i < alloc.vec.Vec.len segs
    · have hc' : i.val < segs.val.length := by simpa using hc
      simp only [hc, ↓reduceIte]
      obtain ⟨s, hs1⟩ : ∃ s, segs.val[i.val]? = some s := ⟨_, List.getElem?_eq_getElem hc'⟩
      rw [vec_index_ok hs1, bind_ok]
      have hki : i.val < k.length := by omega
      have hsg : SegRep s (k[i.val]'hki) := by
        have := hs.get (i := i.val) hc' hki
        simpa [List.getElem?_eq_some_iff.mp hs1 |>.2] using this
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      have htake : k.take (i.val + 1) = k.take i.val ++ [k[i.val]'hki] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hki]; rfl
      have hlast : (k.take i.val).getLast? = k[i.val - 1]? := by
        rw [List.getLast?_eq_getElem?, List.length_take, List.getElem?_take_of_lt (by omega)]
        congr 1
        omega
      have hrows := rows_snoc_eq (k.take i.val) (k[i.val]'hki)
      rw [← htake, hlast] at hrows
      have hi2' : i2.val = i.val + 1 := by simpa using hi2v
      generalize hg : k[i.val]'hki = g at hsg hrows
      cases s with
      | Label u =>
        cases g <;> simp only [SegRep] at hsg
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hi2, spec_ok]
        refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega⟩
        rw [hi2', hr, hrows]; simp [Segment.kind]
      | Application u =>
        cases g <;> simp only [SegRep] at hsg
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hi2, spec_ok]
        refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega⟩
        rw [hi2', hr, hrows]; simp [Segment.kind]
      | Position u =>
        cases g <;> simp only [SegRep] at hsg
        simp only [bind_ok, ↓reduceIte]
        have hi1 : 1 ≤ i.val := h1
        obtain ⟨i1, hi1e, hi1v⟩ := usize_sub_ok (x := i) (y := 1#usize) (by simpa using hi1)
        rw [hi1e, bind_ok]
        have hi1v' : i1.val = i.val - 1 := by simpa using hi1v
        have hlt1 : i1.val < segs.val.length := by omega
        obtain ⟨s1, hs2⟩ : ∃ s, segs.val[i1.val]? = some s :=
          ⟨_, List.getElem?_eq_getElem hlt1⟩
        rw [vec_index_ok hs2, bind_ok]
        have hk1 : i1.val < k.length := by omega
        have hsg1 : SegRep s1 (k[i1.val]'hk1) := by
          have := hs.get (i := i1.val) hlt1 hk1
          simpa [List.getElem?_eq_some_iff.mp hs2 |>.2] using this
        rw [show i.val - 1 = i1.val by omega, List.getElem?_eq_getElem hk1] at hrows
        generalize k[i1.val]'hk1 = g1 at hsg1 hrows
        cases s1 with
        | Label u1 =>
          cases g1 <;> simp only [SegRep] at hsg1
          obtain ⟨r2, hr2, hr2v⟩ := usize_add_ok (x := rows) (y := 1#usize) (by simp; omega)
          simp only [bind_ok, ↓reduceIte, hr2, hi2, spec_ok]
          refine ⟨⟨by omega, by omega, by simp at hr2v; omega, ?_⟩, by omega⟩
          rw [hi2', hrows]; simp [Segment.kind, hr2v, hr]
        | Application u1 =>
          cases g1 <;> simp only [SegRep] at hsg1
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hi2, spec_ok]
          refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega⟩
          rw [hi2', hr, hrows]; simp [Segment.kind]
        | Position u1 =>
          cases g1 <;> simp only [SegRep] at hsg1
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hi2, spec_ok]
          refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega⟩
          rw [hi2', hr, hrows]; simp [Segment.kind]
    · simp only [hc, ↓reduceIte, spec_ok]
      have : ¬ i.val < segs.val.length := by simpa using hc
      rw [hr, List.take_of_length_le (by omega)]
  · refine ⟨by simp, by simp, by simp, ?_⟩
    rcases k with _ | ⟨x, k⟩
    · simp [Key.rows, Key.rowsRev]
    · simp [Key.rows, Ren.rowsRev_one]

/-! ## `World::class_root` -/

/-- **Premise: `Ctx::site`.** The definition of the instance site at the path of a key, as the
evidence of the world has it, and a name. (`site_agree` of `Proofs/Encode/IntakeSite.lean` gives
the site against `Evidence.ofPlan` of a context that agrees with the plan.) -/
def SiteSpec (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) : Prop :=
  ∀ (heap : eval.heap.Heap) (q : Usize) (k : Key), WfHeap nodes heap → PathRep heap q.val k →
    eval.context.Ctx.site ctx heap q ⦃ r => r.map (·.val) = w.ctx.evidence.site k ∧
      ∀ d, r = some d → d.val < nameLimit ⦄

/-- `zero_to_one` of the Rust is `zeroToOne` of the model. -/
theorem map_zeroToOne (k : Key) : k.map QueryCanon.zeroToOne = Demand.zeroToOne k := by
  unfold Demand.zeroToOne
  refine List.map_congr_left (fun s _ => ?_)
  rcases s with l | n | (_ | j) <;> simp [QueryCanon.zeroToOne]

theorem ins_prefix (w : World) (T : List Key) (R : Key) : T <+: ins w T R := by
  unfold ins
  split
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

/-- A world with another table `classes` that holds the roots met with one more. -/
theorem worldRep_classes {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {W : eval.query.world.World} {w : World} {wid : Bool} {ps : List Place} {T : List Key}
    {R : Key} (h : WorldRep nodes heap W w wid ps T) {t : eval.table.KeyTable}
    (ht : ClassesRep heap w t (ins w T R)) :
    WorldRep nodes heap { W with classes := t } w wid ps (ins w T R) :=
  ⟨h.kind, h.table, h.canonLen, h.swapsLen, h.finishedLen, h.waitingLen, h.askedLen, h.undecided,
    fun i j hij => by
      obtain ⟨π1, π2, v, ks, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.canon i j hij
      exact ⟨π1, π2, v, ks, a1, a2, a3, a4, a5, a6, a7, done_ins a8⟩,
    h.finished, ht, h.reached, h.renamer, h.swapsLe, h.askedDem, h.askedFin, h.depths,
    h.rowsLimit, h.depthLimit, h.askedNodup,
    globalsMemo_mono (heapExtends_refl heap) (List.prefix_refl _) (ins_prefix w T R) h.globals,
    h.finCanon, h.canonFin⟩

/-- **`World::class_root`**: the representative of the class of a root, the first root met of its
key (`firstMet` of the roots met with it); or a place on the walk to the root whose record the walk
needs. The site of the root exists and, when the world widens, its row is reached (else the Rust
panics). -/
theorem class_root_small_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) {w : World} {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hw : WfHeap nodes heap)
    {W : eval.query.world.World} (hwalk : WalkSpec nodes W.ctx w wid g)
    (hreq : RequestRep heap W.ctx.request w.ctx.req)
    (hsite : SiteSpec nodes W.ctx w) {ps : List Place} {T : List Key}
    (h : WorldRep nodes heap W w wid ps T) {root : Usize} {R : Key}
    (hp : PathRep heap root.val R)
    (hex : ∃ dd, w.ctx.evidence.site (Demand.zeroToOne R) = some dd)
    (hwid : wid = true → ∀ dd, w.ctx.evidence.site (Demand.zeroToOne R) = some dd →
      Ren.Reached w R dd)
    (hroom : stepF g (stepF g (stepF g (load W heap ps))) + 2 ≤ Usize.max)
    (hroomR : W.reached.entries.val.length + 2 ≤ Usize.max)
    (hroomT : T.length + 2 ≤ Usize.max) :
    eval.query.world.World.class_root W heap root ⦃ r =>
      HeapExtends heap r.2.2 ∧ WfHeap nodes r.2.2 ∧ (CellsSmall heap → CellsSmall r.2.2) ∧
      r.2.1.ctx = W.ctx ∧ KeepsR W r.2.1 ∧
      r.2.1.reached.entries.val.length ≤ W.reached.entries.val.length + 1 ∧
      ∃ ps', ps <+: ps' ∧
      load r.2.1 r.2.2 ps' ≤ stepF g (stepF g (stepF g (load W heap ps))) ∧
      match r.1 with
      | .Ok x => WorldRep nodes r.2.2 r.2.1 w wid ps' (ins w T R) ∧
          PathRep r.2.2 x.val (firstMet w (ins w T R) R)
      | .Err q => WorldRep nodes r.2.2 r.2.1 w wid ps' T ∧
          ∃ σ, PlaceRep nodes r.2.2 q σ ∧ WalkDem w (ToRoot R) σ ∧ Unfin r.2.1 ps' σ ⦄ := by
  unfold eval.query.world.World.class_root
  have hRl : R.length < heap.cells.val.length :=
    lt_of_le_of_lt (QueryCanon.pathRep_length_le hw hp) hp.lt
  have hS := grows_stepF hg
  have hL0 := hS.2 (load W heap ps)
  have hL1 := hS.2 (stepF g (load W heap ps))
  have hL2 := hS.2 (stepF g (stepF g (load W heap ps)))
  have hcl : heap.cells.val.length ≤ load W heap ps := by unfold load; omega
  have hsg := stepF_ge g (load W heap ps)
  have hz := spec_and (zero_to_one_small_spec heap hw root R hp (by omega))
    (hK.2.1 heap root R hw hp (by omega))
  refine spec_bind hz ?_
  rintro ⟨one, heap1⟩ ⟨⟨hext1, hw1, hone, hlen1, hsm1⟩, hk1⟩
  simp only [uncurry_apply_pair] at hext1 hw1 hone hlen1 hsm1 hk1 ⊢
  have hgk : g (heap.cells.val.length + kidsSum heap heap.cells.val.length) ≤
      g (load W heap ps) := hg.1 (by unfold load; omega)
  have hld1 : load W heap1 ps ≤ stepF g (load W heap ps) := by
    have hs := stepF_ge g (load W heap ps)
    have : load W heap1 ps ≤ load W heap ps + R.length + g (load W heap ps) := by
      unfold load at hgk ⊢; omega
    omega
  step with hsite heap1 one (Demand.zeroToOne R) hw1 (by rw [← map_zeroToOne]; exact hone) as
    ⟨o, ho, hol⟩
  cases o with
  | none =>
    exfalso
    obtain ⟨dd, hdd⟩ := hex
    simp [hdd] at ho
  | some d =>
    have hdd : w.ctx.evidence.site (Demand.zeroToOne R) = some d.val := by simpa using ho.symm
    have hp1 := pathRep_mono hext1 hp
    step with key_rows_spec heap1 hw1 root R hp1 as ⟨rows, hrows⟩
    have hgm : stepF g (stepF g (load W heap1 ps)) ≤
        stepF g (stepF g (stepF g (load W heap ps))) := hS.1 (hS.1 hld1)
    step with root_reached_spec hn hg hK hw1 hwalk (gv_requestRep_ext hext1 hreq)
      (worldRep_mono hext1 h) hp1 hdd (hol d rfl)
      (by omega) hroomR as ⟨r, W1, heap2, hext2, hw2, hsm2, hctx, hkp, hcls, hrl, ps', hps', hlen2,
        h2, hres⟩
    have hext12 := heapExtends_trans hext1 hext2
    have hsm12 : CellsSmall heap → CellsSmall heap2 := fun h => hsm2 (hsm1 h)
    cases r with
    | Err q =>
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      exact ⟨hext12, hw2, hsm12, hctx, hkp, hrl, ps', hps', by omega, h2, hres⟩
    | Ok val =>
      simp only at hres
      subst hres
      simp only [branch_ok', bind_ok]
      rw [kind_eq_spec, bind_ok]
      have hass : (¬ decide (W1.kind = .Widening) || decide (Ren.Reached w R d.val)) = true := by
        by_cases hk : W1.kind = .Widening
        · have := hwid (h2.kind.mp hk) d.val hdd
          simp [this]
        · simp [hk]
      simp only [massert, hass, ↓reduceIte, bind_ok]
      have hp2 := heapExtends_path hext2 hp1
      have hkey : ∀ i : Usize, (i.val = 1 ↔ Ren.Reached w R d.val) → i.val ≤ 1 →
          ClassKey w R d.val rows.val i.val :=
        fun i h1 h2 => ⟨hdd, hrows.symm, h1, h2⟩
      have hcl2 : ClassesRep heap2 w W1.classes T := h2.classes
      by_cases hR : Ren.Reached w R d.val
      · simp only [decide_eq_true hR, ↓reduceIte, bind_ok]
        step with classes_insert hcl2 hp2 (hkey 1#usize (by simp [hR]) (by simp)) hroomT as
          ⟨added, kt, hkt, hget⟩
        refine spec_bind hget ?_
        rintro o ⟨x, rfl, hx⟩
        simp only [spec_ok]
        exact ⟨hext12, hw2, hsm12, hctx, keepsR_trans hkp (keepsR_same rfl rfl rfl rfl rfl rfl rfl rfl), hrl,
          ps', hps',
          le_trans hlen2 hgm, worldRep_classes h2 hkt, hx⟩
      · simp only [decide_eq_false hR, Bool.false_eq_true, ↓reduceIte, bind_ok]
        step with classes_insert hcl2 hp2 (hkey 0#usize (by simp [hR]) (by simp)) hroomT as
          ⟨added, kt, hkt, hget⟩
        refine spec_bind hget ?_
        rintro o ⟨x, rfl, hx⟩
        simp only [spec_ok]
        exact ⟨hext12, hw2, hsm12, hctx, keepsR_trans hkp (keepsR_same rfl rfl rfl rfl rfl rfl rfl rfl), hrl,
          ps', hps',
          le_trans hlen2 hgm, worldRep_classes h2 hkt, hx⟩

/-- **`World::class_root`** (`class_root_small_spec` without the cells kept small). -/
theorem class_root_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) {w : World} {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hw : WfHeap nodes heap)
    {W : eval.query.world.World} (hwalk : WalkSpec nodes W.ctx w wid g)
    (hreq : RequestRep heap W.ctx.request w.ctx.req)
    (hsite : SiteSpec nodes W.ctx w) {ps : List Place} {T : List Key}
    (h : WorldRep nodes heap W w wid ps T) {root : Usize} {R : Key}
    (hp : PathRep heap root.val R)
    (hex : ∃ dd, w.ctx.evidence.site (Demand.zeroToOne R) = some dd)
    (hwid : wid = true → ∀ dd, w.ctx.evidence.site (Demand.zeroToOne R) = some dd →
      Ren.Reached w R dd)
    (hroom : stepF g (stepF g (stepF g (load W heap ps))) + 2 ≤ Usize.max)
    (hroomR : W.reached.entries.val.length + 2 ≤ Usize.max)
    (hroomT : T.length + 2 ≤ Usize.max) :
    eval.query.world.World.class_root W heap root ⦃ r =>
      HeapExtends heap r.2.2 ∧ WfHeap nodes r.2.2 ∧ r.2.1.ctx = W.ctx ∧ KeepsR W r.2.1 ∧
      r.2.1.reached.entries.val.length ≤ W.reached.entries.val.length + 1 ∧
      ∃ ps', ps <+: ps' ∧
      load r.2.1 r.2.2 ps' ≤ stepF g (stepF g (stepF g (load W heap ps))) ∧
      match r.1 with
      | .Ok x => WorldRep nodes r.2.2 r.2.1 w wid ps' (ins w T R) ∧
          PathRep r.2.2 x.val (firstMet w (ins w T R) R)
      | .Err q => WorldRep nodes r.2.2 r.2.1 w wid ps' T ∧
          ∃ σ, PlaceRep nodes r.2.2 q σ ∧ WalkDem w (ToRoot R) σ ∧ Unfin r.2.1 ps' σ ⦄ :=
  spec_mono (class_root_small_spec hn hg hK hw hwalk hreq hsite h hp hex hwid hroom hroomR hroomT)
    fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩

end Lemma.Link.QueryWorld
