module

public import Proofs.Query.WorldRep
public import Proofs.Query.WorldId
public import Proofs.Query.WorldRepMono
public import Proofs.Query.RecordSame
public import Proofs.QueryRecord
public import Proofs.Query.RustPlaceTable
public import Proofs.Query.RustRecord
public import Proofs.Steps.GivenAt
public import Proofs.Machine.PlaceRoom
public import Proofs.QueryFiniteWorlds
public import Proofs.QueryLateWithin

/-! **What the rules of `World::compute` (`world.rs`) share.** `compute` finishes no place, so the
records it reads are fixed: `R` gives the record of each finished place (`Known`), from the world
that `compute` starts in to the world it ends in. A rule gives its result and what it adds to the
record, or the places it needs first, or a stop for the indices (`Post`); two steps make one
(`Post.after`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
open Lemma.Link.WorldId (from_err world_id_core getElem?_rep_false)

/-! ## The order of the demand -/

/-- The values of the order of the demand. -/
abbrev Rk : Type := Nat ×ₗ Nat ×ₗ (Nat ×ₗ Nat ×ₗ Nat ×ₗ Nat ×ₗ Nat)

/-- The order of the demand: leaves first (`LeafW`); among leaves, fewer rows on the path of the
instance; then the measure `μ`. -/
noncomputable def ν (w : Late.World) (A : Annotations) (π : Place) : Rk :=
  toLex (if LeafW w π then 0 else 1,
    toLex (if LeafW w π then Key.rows π.frame.instance.path else 0, μ w A π))

/-! ## The steps of a round -/

/-- **What one step of a round keeps**: from the world `W` of the places `ps` on `heap` to the world
`W'` of `n` more places `ps'` on `heap'`, the heap is extended and well formed, and the context,
the kind, the stack, the flag `changed`, which places wait, the records of the round before, the
places read late and the places made are kept; the new places do not wait and have no record of the
round before. -/
structure Step (nodes : List ir.program.Node) (c : Ctx) (w : Late.World)
    (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (W' : eval.query.world.World)
    (heap' : eval.heap.Heap) (ps' : List Place) (n : Nat) : Prop where
  heap : HeapExtends heap heap'
  wf : WfHeap nodes heap'
  ctx : W'.ctx = W.ctx
  kind : W'.kind = W.kind
  places : ps <+: ps'
  len : ps'.length = ps.length + n
  ways : W.ways.ways.val <+: W'.ways.ways.val
  stack : W'.stack = W.stack
  changed : W'.changed = W.changed
  made : W'.made = W.made
  waiting : W'.waiting.val = W.waiting.val ++ List.replicate n false
  prev : W'.prev.val = W.prev.val ++ List.replicate n WorldId.emptyRec
  later : W.later.items.val.map (·.val) <+: W'.later.items.val.map (·.val)
  core : WorldCore nodes c w W' heap' ps'

/-- A place that the computation of the record of `π` needs first: good, below `π` in the order of
the demand, not finished, and in a frame that satisfies every check that the frame of `π` does. -/
def NeedOf (nodes : List ir.program.Node) (c : Ctx) (w : Late.World) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (π : Place) (q : eval.outcome.Place) : Prop :=
  ∃ ρ, PlaceRep nodes heap q ρ ∧ Late.GoodP w c.ann ρ ∧
    ν w c.ann ρ < ν w c.ann π ∧
    (∀ i : Nat, ps[i]? = some ρ → W.finished.val[i]? = some false) ∧ Late.Within w c.ann π ρ

/-- A good place whose frame satisfies every check that the frame of `π` does. -/
def Near (w : Late.World) (A : Annotations) (π ρ : Place) : Prop :=
  Late.GoodP w A ρ ∧ Late.Within w A π ρ

theorem usize_big : Usize.max ≥ 2 ^ 31 := by scalar_tac

theorem usize_pos_iff (k : Usize) : k > 0#usize ↔ 0 < k.val := by scalar_tac

theorem from_halt {T : Type} (h : eval.query.table.Halt) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame eval.query.table.Halt) (.Err h) = ok (.Err h) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-! ## The records that `compute` reads -/

/-- The record `r` of the Rust stands for the exact record `a` of the place `π` (`ExactRec`). -/
def RecAt (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ps : List Place)
    (ws : eval.query.ways.Ways) (w : Late.World) (π : Place) (r : eval.query.table.Record) (a : ARec) :
    Prop :=
  RecordRep nodes heap ps ws r a ∧ Late.ARec.Rep w π a ∧
    (∀ j ∈ r.ways.items.val.map (·.val), j < ws.ways.val.length) ∧
    QueryTable.recSize r a + 2 ≤ Usize.max

/-- The record `r` of the Rust stands for the record `a` of a late read. -/
def LateAt (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ps : List Place)
    (ws : eval.query.ways.Ways) (r : eval.query.table.Record) (a : ARec) : Prop :=
  RecordRep nodes heap ps ws r a ∧ (∀ j ∈ r.ways.items.val.map (·.val), j < ws.ways.val.length) ∧
    QueryTable.recSize r a + 2 ≤ Usize.max

/-- The place `ρ` of the table is among those that the rounds read late (`World::later`). -/
def InLater (W : eval.query.world.World) (ps : List Place) (ρ : Place) : Prop :=
  ∃ i : Nat, ps[i]? = some ρ ∧ i ∈ W.later.items.val.map (·.val)

/-- The place `p` of the Rust is finished. -/
def Finished (nodes : List ir.program.Node) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (p : eval.outcome.Place) : Prop :=
  ∃ (ρ : Place) (i : Nat), PlaceRep nodes heap p ρ ∧ ps[i]? = some ρ ∧ W.finished.val[i]? = some true

/-- The record of a place that the round before did not meet. -/
def noRec : ARec := ⟨ARep.empty, [], [], [], false⟩

/-- **The world of `compute`** but for what is asked at its place: a world on a well formed heap, in
which no place is wanted, the record of every finished place `π` is `R π`, and the record that a late
read of `π` gives is `E π` (`noRec` for a place that is not in the table). -/
structure Open (nodes : List ir.program.Node) (c : Ctx) (w : Late.World) (R E : Place → ARec)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) : Prop where
  core : WorldCore nodes c w W heap ps
  wf : WfHeap nodes heap
  wanted : W.wanted.val = []
  recs : ∀ (i : Nat) (π : Place) (r : eval.query.table.Record), ps[i]? = some π →
    W.finished.val[i]? = some true → W.table.records.val[i]? = some r →
    RecAt nodes heap ps W.ways w π r (R π)
  table : Record.LateTable w R E
  prev : w.cut → ∀ (i : Nat) (π : Place) (r : eval.query.table.Record), ps[i]? = some π →
    W.prev.val[i]? = some r → LateAt nodes heap ps W.ways r (E π)
  fresh : w.cut → ∀ π, π ∉ ps → E π = noRec

/-- **The world of `compute`** at the place of the id `id` (`Open`): every place asked for at `id` is
finished, each asked for once. -/
structure Known (nodes : List ir.program.Node) (c : Ctx) (w : Late.World) (R E : Place → ARec)
    (id : Nat)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) : Prop
    extends Open nodes c w R E W heap ps where
  asked : ∀ v : alloc.vec.Vec eval.outcome.Place, W.asked.val[id]? = some v →
    v.val.Nodup ∧ ∀ p ∈ v.val, Finished nodes W heap ps p

/-- **What a rule of `compute` at the place of the id `id` keeps** (`Step`): `n` more places, none
of them finished, the records of the finished places, and the places asked for at the other ids. The
frame of each place more that is read late satisfies every check that the frame of the place of `id`
does. The places asked for at `id` are not fewer. -/
structure Move (nodes : List ir.program.Node) (c : Ctx) (w : Late.World) (id : Nat) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (W' : eval.query.world.World)
    (heap' : eval.heap.Heap) (ps' : List Place) (n : Nat) : Prop where
  step : Step nodes c w W heap ps W' heap' ps' n
  finished : W'.finished.val = W.finished.val ++ List.replicate n false
  records : ∀ i : Nat, W.finished.val[i]? = some true →
    W'.table.records.val[i]? = W.table.records.val[i]?
  asked : ∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), i ≠ id →
    W'.asked.val[i]? = some v → W.asked.val[i]? = some v ∨ v.val = []
  laterIn : ∀ i ∈ W'.later.items.val.map (·.val), i ∈ W.later.items.val.map (·.val) ∨
    ∃ π ρ, ps'[id]? = some π ∧ ps'[i]? = some ρ ∧ Late.Within w c.ann π ρ
  grown : ∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), W.asked.val[i]? = some v →
    ∃ v' : alloc.vec.Vec eval.outcome.Place, W'.asked.val[i]? = some v' ∧ v.val.length ≤ v'.val.length

/-- **What a rule of `compute` gives** at the place `π` of the id `id`: a result with what `Q` says
of it and of the table of places, with the records `R` still those of the finished places; or the
places it needs first (`NeedOf`), among them every place asked for at `id` that is not finished; or
a stop for the indices. -/
def Post (nodes : List ir.program.Node) (c : Ctx) (w : Late.World) (R E : Place → ARec) (id : Nat)
    (π : Place) (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) {T : Type}
    (r : core.result.Result T eval.query.table.Halt) (W' : eval.query.world.World)
    (heap' : eval.heap.Heap) (Q : T → List Place → Prop) : Prop :=
  match r with
  | .Ok t => ∃ ps' n, Move nodes c w id W heap ps W' heap' ps' n ∧ Known nodes c w R E id W' heap' ps' ∧
      Q t ps'
  | .Err (.Need q) => ∃ ps' n, Move nodes c w id W heap ps W' heap' ps' n ∧
      W'.wanted.val.length + 1 ≤ Usize.max ∧ (q :: W'.wanted.val).Nodup ∧
      (∀ x ∈ q :: W'.wanted.val, NeedOf nodes c w W' heap' ps' π x) ∧
      ∀ v : alloc.vec.Vec eval.outcome.Place, W'.asked.val[id]? = some v →
        v.val.Nodup ∧ ∀ p ∈ v.val, Finished nodes W' heap' ps' p ∨ p ∈ q :: W'.wanted.val
  | .Err (.Stop s) => s = .Index

/-! ## Sets of ids -/

/-- The set of ids `s` holds the places of `ps` of which `S` holds. -/
def PlacesOf (ps : List Place) (s : eval.query.table.IdSet) (S : Place → Prop) : Prop :=
  ∃ xs, IdSetRep s xs ∧ (∀ x ∈ xs, x < ps.length) ∧ ∀ σ, S σ ↔ ∃ x ∈ xs, ps[x]? = some σ

/-- The set of ids `s` holds the cells of the thunks of which `E` holds. -/
def ThunksOf (nodes : List ir.program.Node) (heap : eval.heap.Heap) (s : eval.query.table.IdSet)
    (E : Thunk → Prop) : Prop :=
  ∃ xs, IdSetRep s xs ∧ (∀ x ∈ xs, ∃ t, ThunkRep nodes heap x t) ∧
    ∀ t, E t ↔ ∃ x ∈ xs, ThunkRep nodes heap x t

/-- The set of ids `s` holds ways that read the places of which `S` holds. -/
def WaysOf (ps : List Place) (ws : eval.query.ways.Ways) (s : eval.query.table.IdSet)
    (S : Place → Prop) : Prop :=
  ∃ ys, IdSetRep s ys ∧ (∀ j ∈ ys, j < ws.ways.val.length) ∧
    ∀ σ, S σ ↔ ∃ i, ps[i]? = some σ ∧ ∃ j ∈ ys, WayReads ws j i

/-- A rep of the Rust stands for the rep `A` but for the order of its parts (`ARep.Same`). -/
def RepOf (nodes : List ir.program.Node) (heap : eval.heap.Heap) (r : eval.query.table.Rep)
    (A : ARep) : Prop :=
  ∃ C, RepRep nodes heap r C ∧ ARep.Same C A

/-- What a record adds to the elements of a place (`Elems`): the thunks of which `E` holds and the
families of which `F` holds. -/
def ElemsOf (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ps : List Place)
    (el : eval.query.world.Elems) (E : Thunk → Prop) (F : Place → Prop) : Prop :=
  ThunksOf nodes heap el.elems E ∧ PlacesOf ps el.families F

/-- The cells of the heap are few enough for a rule: at most `k` more than `storage::room`
allows. -/
def Fit (heap : eval.heap.Heap) (k : Nat) : Prop := heap.cells.val.length ≤ Usize.max / 8 + k

/-! ## Steps made one after the other -/

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World}

theorem getElem?_padded {xs : List Bool} {k i : Nat} (h : xs[i]? = some true) :
    (xs ++ List.replicate k false)[i]? = some true := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

theorem Move.refl {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (h : WorldCore nodes c w W heap ps) (hwf : WfHeap nodes heap) (id : Nat) :
    Move nodes c w id W heap ps W heap ps 0 :=
  ⟨⟨heapExtends_refl _, hwf, rfl, rfl, List.prefix_refl _, rfl, List.prefix_refl _, rfl, rfl, rfl,
    by simp, by simp, List.prefix_refl _, h⟩, by simp, fun _ _ => rfl, fun _ _ _ h => Or.inl h,
      fun _ h => Or.inl h, fun _ v h => ⟨v, h, Nat.le_refl _⟩⟩

theorem Move.trans {id n m : Nat} {W W1 W2 : eval.query.world.World}
    {heap heap1 heap2 : eval.heap.Heap} {ps ps1 ps2 : List Place}
    (a : Move nodes c w id W heap ps W1 heap1 ps1 n)
    (b : Move nodes c w id W1 heap1 ps1 W2 heap2 ps2 m) :
    Move nodes c w id W heap ps W2 heap2 ps2 (n + m) := by
  refine ⟨⟨heapExtends_trans a.step.heap b.step.heap, b.step.wf, b.step.ctx.trans a.step.ctx,
    b.step.kind.trans a.step.kind, a.step.places.trans b.step.places, ?_,
    a.step.ways.trans b.step.ways, b.step.stack.trans a.step.stack,
    b.step.changed.trans a.step.changed, ?_, ?_, ?_, a.step.later.trans b.step.later, b.step.core⟩, ?_, fun i hi => ?_,
    fun i v hi hv => ?_, fun i hi => ?_, fun i v hv => ?_⟩
  · rw [b.step.len, a.step.len]; omega
  · rw [b.step.made, a.step.made]
  · rw [b.step.waiting, a.step.waiting, List.append_assoc, List.replicate_add]
  · rw [b.step.prev, a.step.prev, List.append_assoc, List.replicate_add]
  · rw [b.finished, a.finished, List.append_assoc, List.replicate_add]
  · rw [b.records i (by rw [a.finished]; exact getElem?_padded hi), a.records i hi]
  · rcases b.asked i v hi hv with h | h
    · exact a.asked i v hi h
    · exact Or.inr h
  · rcases b.laterIn i hi with h | ⟨π, ρ, hπ, hρ, h⟩
    · rcases a.laterIn i h with h | ⟨π, ρ, hπ, hρ, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨π, ρ, QueryWays.pre_get b.step.places hπ, QueryWays.pre_get b.step.places hρ, h⟩
    · exact Or.inr ⟨π, ρ, hπ, hρ, h⟩
  · obtain ⟨v1, h1, l1⟩ := a.grown i v hv
    obtain ⟨v2, h2, l2⟩ := b.grown i v1 h1
    exact ⟨v2, h2, l1.trans l2⟩

theorem Post.after {id n : Nat} {π : Place} {R E : Place → ARec} {W W1 W' : eval.query.world.World}
    {heap heap1 heap' : eval.heap.Heap} {ps ps1 : List Place} {T : Type}
    {r : core.result.Result T eval.query.table.Halt} {Q : T → List Place → Prop}
    (a : Move nodes c w id W heap ps W1 heap1 ps1 n)
    (h : Post nodes c w R E id π W1 heap1 ps1 r W' heap' Q) :
    Post nodes c w R E id π W heap ps r W' heap' Q := by
  rcases r with t | q | s
  · obtain ⟨ps', m, hm, h⟩ := h
    exact ⟨ps', n + m, a.trans hm, h⟩
  · obtain ⟨ps', m, hm, h⟩ := h
    exact ⟨ps', n + m, a.trans hm, h⟩
  · exact h

theorem Post.mono {id : Nat} {π : Place} {R E : Place → ARec} {W W' : eval.query.world.World}
    {heap heap' : eval.heap.Heap} {ps : List Place} {T : Type}
    {r : core.result.Result T eval.query.table.Halt} {Q Q' : T → List Place → Prop}
    (h : Post nodes c w R E id π W heap ps r W' heap' Q) (hQ : ∀ t ps', Q t ps' → Q' t ps') :
    Post nodes c w R E id π W heap ps r W' heap' Q' := by
  rcases r with t | q | s
  · obtain ⟨ps', m, hm, hK, h⟩ := h
    exact ⟨ps', m, hm, hK, hQ _ _ h⟩
  · exact h
  · exact h

/-- The places needed first or a stop are the same for a result of another type. -/
theorem Post.err {id : Nat} {π : Place} {R E : Place → ARec} {W W' : eval.query.world.World}
    {heap heap' : eval.heap.Heap} {ps : List Place} {T T' : Type} {h : eval.query.table.Halt}
    {Q : T → List Place → Prop} {Q' : T' → List Place → Prop}
    (hp : Post nodes c w R E id π W heap ps (.Err h) W' heap' Q) :
    Post nodes c w R E id π W heap ps (.Err h) W' heap' Q' := by
  cases h <;> exact hp

/-! ## What is kept when a world grows -/

theorem recordRep_ways {heap : eval.heap.Heap} {ps : List Place} {ws ws' : eval.query.ways.Ways}
    {n : Nat} (hw : WaysWf ws' n) (hp : ws.ways.val <+: ws'.ways.val)
    {r : eval.query.table.Record} {a : ARec}
    (hj : ∀ j ∈ r.ways.items.val.map (·.val), j < ws.ways.val.length)
    (h : RecordRep nodes heap ps ws r a) : RecordRep nodes heap ps ws' r a := by
  obtain ⟨h1, h2, h3, ⟨rs, ys, hrs, hys, hlt, hiff⟩, h5⟩ := h
  refine ⟨h1, h2, h3, ⟨rs, ys, hrs, hys, hlt, fun π => ?_⟩, h5⟩
  rw [hiff π]
  constructor
  · rintro ⟨i, hi, hor⟩
    exact ⟨i, hi, hor.imp_right fun ⟨k, hk, h⟩ => ⟨k, hk, QueryWays.wayReads_prefix hp h⟩⟩
  · rintro ⟨i, hi, hor⟩
    exact ⟨i, hi, hor.imp_right fun ⟨k, hk, h⟩ =>
      ⟨k, hk, QueryWays.wayReads_old hw hp h (hj k (by rw [hys.1]; exact hk))⟩⟩

theorem RecAt.mono {heap heap' : eval.heap.Heap} {ps ps' : List Place}
    {ws ws' : eval.query.ways.Ways} {w : Late.World} {π : Place} {r : eval.query.table.Record}
    {a : ARec} (hext : HeapExtends heap heap') (hps : ps <+: ps') (hw : WaysWf ws ps.length)
    (hw' : WaysWf ws' ps'.length) (hp : ws.ways.val <+: ws'.ways.val)
    (h : RecAt nodes heap ps ws w π r a) : RecAt nodes heap' ps' ws' w π r a := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨qs, rfl⟩ := hps
  exact ⟨recordRep_ways hw' hp h3 (WorldId.recordRep_places hw (WorldMono.recordRep_mono hext h1)),
    h2, fun j hj => (h3 j hj).trans_le hp.length_le, h4⟩

theorem LateAt.mono {heap heap' : eval.heap.Heap} {ps ps' : List Place}
    {ws ws' : eval.query.ways.Ways} {r : eval.query.table.Record} {a : ARec}
    (hext : HeapExtends heap heap') (hps : ps <+: ps') (hw : WaysWf ws ps.length)
    (hw' : WaysWf ws' ps'.length) (hp : ws.ways.val <+: ws'.ways.val)
    (h : LateAt nodes heap ps ws r a) : LateAt nodes heap' ps' ws' r a := by
  obtain ⟨h1, h3, h4⟩ := h
  obtain ⟨qs, rfl⟩ := hps
  exact ⟨recordRep_ways hw' hp h3 (WorldId.recordRep_places hw (WorldMono.recordRep_mono hext h1)),
    fun j hj => (h3 j hj).trans_le hp.length_le, h4⟩

theorem lateAt_empty {heap : eval.heap.Heap} {ps : List Place} {ws : eval.query.ways.Ways} :
    LateAt nodes heap ps ws WorldId.emptyRec noRec := by
  obtain ⟨-, -, h1, h2⟩ := Classical.choose_spec WorldId.emptyRec_exists
  refine ⟨WorldId.emptyRec_rep nodes heap ps ws, fun j hj => ?_, ?_⟩
  · change j ∈ ((Classical.choose WorldId.emptyRec_exists).ways.items.val.map (·.val)) at hj
    rw [h1] at hj
    cases hj
  · show QueryTable.recSize (Classical.choose WorldId.emptyRec_exists) _ + 2 ≤ _
    unfold QueryTable.recSize
    rw [h1, h2]
    simp [noRec, ARec.size, ARep.size, ARep.empty, ARep.parts, AParts.size, AParts.empty]
    scalar_tac

theorem InLater.move {id n : Nat} {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} (M : Move nodes c w id W heap ps W' heap' ps' n) {ρ : Place}
    (h : InLater W ps ρ) : InLater W' ps' ρ := by
  obtain ⟨i, hi, hl⟩ := h
  exact ⟨i, QueryWays.pre_get M.step.places hi, M.step.later.subset hl⟩

theorem Finished.move {id n : Nat} {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} (M : Move nodes c w id W heap ps W' heap' ps' n) {p : eval.outcome.Place}
    (h : Finished nodes W heap ps p) : Finished nodes W' heap' ps' p := by
  obtain ⟨ρ, i, hp, hi, hf⟩ := h
  exact ⟨ρ, i, heapExtends_place M.step.heap hp, QueryWays.pre_get M.step.places hi,
    by rw [M.finished]; exact getElem?_padded hf⟩

/-- The records stay known when a rule moves the world on. -/
theorem Open.move {R E : Place → ARec} {id n : Nat} {W W' : eval.query.world.World}
    {heap heap' : eval.heap.Heap} {ps ps' : List Place} (K : Open nodes c w R E W heap ps)
    (M : Move nodes c w id W heap ps W' heap' ps' n) (hwanted : W'.wanted.val = []) :
    Open nodes c w R E W' heap' ps' := by
  refine ⟨M.step.core, M.step.wf, hwanted, fun i π r hπ hf hr => ?_, K.table,
    fun hc i π r hπ hr => ?_, fun hc π hπ => K.fresh hc π fun h => hπ (M.step.places.subset h)⟩
  · rw [M.finished] at hf
    obtain ⟨hil, hf⟩ := getElem?_rep_false hf
    rw [M.records i hf] at hr
    rw [K.core.finishedLen] at hil
    exact (K.recs i π r (QueryWays.pre_get_lt M.step.places hil hπ) hf hr).mono M.step.heap
      M.step.places K.core.ways M.step.core.ways M.step.ways
  · rw [M.step.prev] at hr
    by_cases hil : i < ps.length
    · rw [List.getElem?_append_left (by rw [K.core.prevLen]; exact hil)] at hr
      exact (K.prev hc i π r (QueryWays.pre_get_lt M.step.places hil hπ) hr).mono M.step.heap
        M.step.places K.core.ways M.step.core.ways M.step.ways
    · rw [List.getElem?_append_right (by rw [K.core.prevLen]; omega)] at hr
      have hr := (List.getElem?_eq_some_iff.mp hr).2
      rw [List.getElem_replicate] at hr
      subst hr
      rw [K.fresh hc π fun h => ?_]
      · exact lateAt_empty
      · obtain ⟨j, hj⟩ := List.getElem?_of_mem h
        have hjl := (List.getElem?_eq_some_iff.mp hj).1
        have := (M.step.core.table.2.1.getElem?_inj (List.getElem?_eq_some_iff.mp hπ).1).mp
          (hπ.trans (QueryWays.pre_get M.step.places hj).symm)
        omega

theorem Known.move {R E : Place → ARec} {id n : Nat} {W W' : eval.query.world.World}
    {heap heap' : eval.heap.Heap} {ps ps' : List Place} (K : Known nodes c w R E id W heap ps)
    (M : Move nodes c w id W heap ps W' heap' ps' n) (hwanted : W'.wanted.val = [])
    (hasked : ∀ v : alloc.vec.Vec eval.outcome.Place, W'.asked.val[id]? = some v →
      W.asked.val[id]? = some v ∨ v.val = []) : Known nodes c w R E id W' heap' ps' := by
  refine ⟨K.toOpen.move M hwanted, fun v hv => ?_⟩
  rcases hasked v hv with h | h
  · exact ⟨(K.asked v h).1, fun p hp => ((K.asked v h).2 p hp).move M⟩
  · rw [h]; simp

/-- The records of the finished places of a world, and those that its late reads give. A place that is not
finished has no record (`noRec`). -/
theorem exists_known_none {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldCore nodes c w W heap ps) (hwf : WfHeap nodes heap)
    (hwanted : W.wanted.val = []) {id : Nat}
    (hasked : ∀ v : alloc.vec.Vec eval.outcome.Place, W.asked.val[id]? = some v →
      v.val.Nodup ∧ ∀ p ∈ v.val, Finished nodes W heap ps p) :
    ∃ R E : Place → ARec, Known nodes c w R E id W heap ps ∧ ∀ π, R π = noRec ∨ ∃ (i : Nat)
      (r : eval.query.table.Record), ps[i]? = some π ∧ W.finished.val[i]? = some true ∧
        W.table.records.val[i]? = some r := by
  have inj : ∀ {i i' : Nat} {π : Place}, ps[i]? = some π → ps[i']? = some π → i = i' := fun hi hi' =>
    (hW.table.2.1.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1).mp (hi.trans hi'.symm)
  have h : ∀ π : Place, ∃ a : ARec, (∀ (i : Nat) (r : eval.query.table.Record), ps[i]? = some π →
      W.finished.val[i]? = some true → W.table.records.val[i]? = some r →
      RecAt nodes heap ps W.ways w π r a) ∧ (a = noRec ∨ ∃ (i : Nat)
      (r : eval.query.table.Record), ps[i]? = some π ∧ W.finished.val[i]? = some true ∧
        W.table.records.val[i]? = some r) := by
    intro π
    by_cases h : ∃ (i : Nat) (r : eval.query.table.Record), ps[i]? = some π ∧
        W.finished.val[i]? = some true ∧ W.table.records.val[i]? = some r
    · obtain ⟨i, r, hi, hf, hr⟩ := h
      obtain ⟨a, ha⟩ := hW.records i π r hi hf hr
      refine ⟨a, fun i' r' hi' hf' hr' => ?_, Or.inr ⟨i, r, hi, hf, hr⟩⟩
      cases inj hi hi'
      rw [hr] at hr'
      cases hr'
      exact ha
    · exact ⟨noRec, fun i r hi hf hr => absurd ⟨i, r, hi, hf, hr⟩ h, Or.inl rfl⟩
  choose R hR hRn using h
  by_cases hc : w.cut
  · have h : ∀ π : Place, ∃ a : ARec, RecordJoin.LateRep w π a ∧ (π ∉ ps → a = noRec) ∧
        ∀ (i : Nat) (r : eval.query.table.Record), ps[i]? = some π → W.prev.val[i]? = some r →
          LateAt nodes heap ps W.ways r a := by
      intro π
      by_cases h : π ∈ ps
      · obtain ⟨i, hi⟩ := List.getElem?_of_mem h
        have hil : i < W.prev.val.length := by
          rw [hW.prevLen]; exact (List.getElem?_eq_some_iff.mp hi).1
        obtain ⟨a, h1, h2, h3, h4⟩ := hW.prev i π _ hi (List.getElem?_eq_getElem hil)
        refine ⟨a, h2 hc, fun hn => absurd h hn, fun i' r' hi' hr' => ?_⟩
        cases inj hi hi'
        rw [List.getElem?_eq_getElem hil] at hr'
        cases hr'
        exact ⟨h1, h3, h4⟩
      · exact ⟨noRec, RecordJoin.lateRep_empty (hW.prevNone hc π h) (hW.lateElem hc π),
          fun _ => rfl, fun i r hi _ => absurd (List.mem_of_getElem? hi) h⟩
    choose E hE using h
    exact ⟨R, E, ⟨⟨hW, hwf, hwanted, fun i π r hi hf hr => hR π i r hi hf hr,
      ⟨fun h => absurd hc h, fun _ p => (hE p).1⟩, fun _ i π r hi hr => (hE π).2.2 i r hi hr,
      fun _ π h => (hE π).2.1 h⟩, hasked⟩, hRn⟩
  · exact ⟨R, R, ⟨⟨hW, hwf, hwanted, fun i π r hi hf hr => hR π i r hi hf hr,
      ⟨fun _ => rfl, fun h => absurd h hc⟩, fun h => absurd h hc, fun h => absurd h hc⟩, hasked⟩, hRn⟩

/-- The records of the finished places of a world, and those that its late reads give. -/
theorem exists_known {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldCore nodes c w W heap ps) (hwf : WfHeap nodes heap)
    (hwanted : W.wanted.val = []) {id : Nat}
    (hasked : ∀ v : alloc.vec.Vec eval.outcome.Place, W.asked.val[id]? = some v →
      v.val.Nodup ∧ ∀ p ∈ v.val, Finished nodes W heap ps p) :
    ∃ R E : Place → ARec, Known nodes c w R E id W heap ps := by
  obtain ⟨R, E, K, -⟩ := exists_known_none hW hwf hwanted hasked
  exact ⟨R, E, K⟩

/-! ## Sets that grow -/

theorem PlacesOf.mono {ps ps' : List Place} (hp : ps <+: ps') {s : eval.query.table.IdSet}
    {S : Place → Prop} (h : PlacesOf ps s S) : PlacesOf ps' s S := by
  obtain ⟨xs, hs, hl, hS⟩ := h
  refine ⟨xs, hs, fun x hx => (hl x hx).trans_le hp.length_le, fun σ => (hS σ).trans ?_⟩
  exact ⟨fun ⟨x, hx, hσ⟩ => ⟨x, hx, QueryWays.pre_get hp hσ⟩,
    fun ⟨x, hx, hσ⟩ => ⟨x, hx, QueryWays.pre_get_lt hp (hl x hx) hσ⟩⟩

theorem PlacesOf.congr {ps : List Place} {s : eval.query.table.IdSet} {S S' : Place → Prop}
    (h : PlacesOf ps s S) (hS : ∀ σ, S' σ ↔ S σ) : PlacesOf ps s S' := by
  obtain ⟨xs, hs, hl, h⟩ := h
  exact ⟨xs, hs, hl, fun σ => (hS σ).trans (h σ)⟩

theorem PlacesOf.empty {ps : List Place} {s : eval.query.table.IdSet} (h : IdSetRep s []) :
    PlacesOf ps s fun _ => False :=
  ⟨[], h, by simp, by simp⟩

theorem nodup_lt_length {xs : List Nat} (hn : xs.Nodup) {n : Nat} (h : ∀ x ∈ xs, x < n) :
    xs.length ≤ n := by
  have := List.Nodup.length_le_card (α := Fin n) (l := xs.pmap (fun x h => ⟨x, h⟩) h)
    (hn.pmap (fun _ _ _ _ h => by simpa using h))
  simpa using this

theorem PlacesOf.length {ps : List Place} {s : eval.query.table.IdSet} {S : Place → Prop}
    (h : PlacesOf ps s S) : s.items.val.length ≤ ps.length := by
  obtain ⟨xs, hs, hl, -⟩ := h
  rw [idSetRep_length hs]
  exact nodup_lt_length hs.2.1 hl

theorem thunkRep_lt {heap : eval.heap.Heap} {i : Nat} {t : Thunk}
    (h : ThunkRep nodes heap i t) : i < heap.cells.val.length := by
  cases h <;> exact (List.getElem?_eq_some_iff.mp (by assumption)).1

theorem ThunksOf.mono {heap heap' : eval.heap.Heap} (he : HeapExtends heap heap')
    {s : eval.query.table.IdSet} {E : Thunk → Prop} (h : ThunksOf nodes heap s E) :
    ThunksOf nodes heap' s E := by
  obtain ⟨xs, hs, hex, hE⟩ := h
  refine ⟨xs, hs, fun x hx => (hex x hx).imp fun _ h => heapExtends_thunk he h,
    fun t => (hE t).trans ?_⟩
  constructor
  · rintro ⟨x, hx, ht⟩
    exact ⟨x, hx, heapExtends_thunk he ht⟩
  · rintro ⟨x, hx, ht⟩
    obtain ⟨t', ht'⟩ := hex x hx
    have := Lists.thunkFun (heapExtends_thunk he ht') t ht
    subst this
    exact ⟨x, hx, ht'⟩

theorem ThunksOf.congr {heap : eval.heap.Heap} {s : eval.query.table.IdSet} {E E' : Thunk → Prop}
    (h : ThunksOf nodes heap s E) (hE : ∀ t, E' t ↔ E t) : ThunksOf nodes heap s E' := by
  obtain ⟨xs, hs, hl, h⟩ := h
  exact ⟨xs, hs, hl, fun t => (hE t).trans (h t)⟩

theorem ThunksOf.empty {heap : eval.heap.Heap} {s : eval.query.table.IdSet} (h : IdSetRep s []) :
    ThunksOf nodes heap s fun _ => False :=
  ⟨[], h, by simp, by simp⟩

theorem ThunksOf.length {heap : eval.heap.Heap} {s : eval.query.table.IdSet} {E : Thunk → Prop}
    (h : ThunksOf nodes heap s E) : s.items.val.length ≤ heap.cells.val.length := by
  obtain ⟨xs, hs, hex, -⟩ := h
  rw [idSetRep_length hs]
  exact nodup_lt_length hs.2.1 fun x hx => thunkRep_lt (hex x hx).choose_spec

theorem WaysOf.mono {ps ps' : List Place} {ws ws' : eval.query.ways.Ways} (hp : ps <+: ps')
    (hw : WaysWf ws ps.length) (hw' : WaysWf ws' ps'.length) (hws : ws.ways.val <+: ws'.ways.val)
    {s : eval.query.table.IdSet} {S : Place → Prop} (h : WaysOf ps ws s S) :
    WaysOf ps' ws' s S := by
  obtain ⟨ys, hs, hl, hS⟩ := h
  refine ⟨ys, hs, fun j hj => (hl j hj).trans_le hws.length_le, fun σ => (hS σ).trans ?_⟩
  constructor
  · rintro ⟨i, hi, j, hj, h⟩
    exact ⟨i, QueryWays.pre_get hp hi, j, hj, QueryWays.wayReads_prefix hws h⟩
  · rintro ⟨i, hi, j, hj, h⟩
    have h0 := QueryWays.wayReads_old hw' hws h (hl j hj)
    exact ⟨i, QueryWays.pre_get_lt hp (WorldId.wayReads_lt hw h0) hi, j, hj, h0⟩

theorem RepOf.mono {heap heap' : eval.heap.Heap} (he : HeapExtends heap heap')
    {r : eval.query.table.Rep} {A : ARep} (h : RepOf nodes heap r A) : RepOf nodes heap' r A :=
  h.imp fun _ h => ⟨WorldMono.repRep_mono he h.1, h.2⟩

theorem ElemsOf.mono {heap heap' : eval.heap.Heap} (he : HeapExtends heap heap')
    {ps ps' : List Place} (hp : ps <+: ps') {el : eval.query.world.Elems} {E : Thunk → Prop}
    {F : Place → Prop} (h : ElemsOf nodes heap ps el E F) : ElemsOf nodes heap' ps' el E F :=
  ⟨h.1.mono he, h.2.mono hp⟩

theorem valueRep_lt {heap : eval.heap.Heap} {i : Nat} {v : Value}
    (h : ValueRep nodes heap i v) : i < heap.cells.val.length := by
  cases h <;> exact (List.getElem?_eq_some_iff.mp (by assumption)).1

/-- The parts of a rep are cells of the heap, each once in its part. -/
theorem repRep_size {heap : eval.heap.Heap} {r : eval.query.table.Rep} {A : ARep}
    (h : RepRep nodes heap r A) : A.size ≤ 3 * heap.cells.val.length := by
  have hset : ∀ {β : Type} {s : eval.query.table.IdSet} {g : Nat → β → Prop} {l : List β}
      {xs : List Nat}, IdSetRep s xs → List.Forall₂ g xs l →
      (∀ i b, g i b → i < heap.cells.val.length) → l.length ≤ heap.cells.val.length := by
    intro β s g l xs hs hf hg
    rw [← hf.length_eq]
    refine nodup_lt_length hs.2.1 fun x hx => ?_
    clear hs
    induction hf with
    | nil => simp at hx
    | cons h1 _ ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg _ _ h1
      · exact ih hx
  have hparts : ∀ {p : eval.query.table.Parts} {P : AParts}, PartsRep nodes heap p P →
      P.size ≤ 3 * heap.cells.val.length := by
    rintro p P ⟨⟨ls, h1, h2⟩, ⟨is, h3, h4⟩, ⟨os, h5, h6⟩⟩
    have a1 := hset h1 h2 fun _ _ h => valueRep_lt h
    have a2 := hset h3 h4 fun _ _ h => valueRep_lt h
    have a3 := hset h5 h6 fun _ _ h => valueRep_lt h
    unfold AParts.size
    omega
  unfold ARep.size
  cases r <;> cases A <;> simp only [RepRep] at h
  · exact hparts h
  · simp [ARep.parts, AParts.empty, AParts.size]
  · exact hparts h.2

end Lemma.Link.WorldEnsure
