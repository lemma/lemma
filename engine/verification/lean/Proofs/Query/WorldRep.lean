module

public import Specification.Link.QueryReps
public import Proofs.Paths.Facts
public import Proofs.Query.RustRecord
public import Proofs.Query.NeedStack
public import Proofs.QueryRecordJoin
public import Proofs.Query.MetMemo
public import Proofs.QueryLateWithin
public import Specification.Link.Works

/-! The state of the Rust query (`engine/src/core/eval/query/world.rs`, `machine.rs`) as the Lean
world it computes in: the records of the places it finished are exact (`ARec.Rep`), the
walks along paths are the instances that `AInstanceAt` reaches, and the global reads are those of
`OpenRead`. A closure (`Closed`) holds exactly the places of `Pending` or `Reaches`, and the `given`s
among them. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.PathsSpec

namespace Lemma.Link

open Lemma.Ir

/-- The world of the requests that widen the request of `c`, with no late reads. -/
noncomputable def wide (c : Ctx) : Late.World := (c.widening c.ann).whole

/-- An outcome that a good place may have. -/
def GoodOut (w : Late.World) (A : Annotations) (r : Place) (o : Outcome) : Prop :=
  Late.GoodP w A r ∧ Late.MayOut w r o

/-- The places that reading a unit along a key `R` reads on the lists of its rows
(`UnitReads.list`): the places on the way to an instance at a row of `R`, and the list of that row,
when reading a unit along a path reads it. -/
def ListsOnWay (w : World) (R : Key) (ρ : Place) : Prop :=
  ∃ q l j rest i rs D m, R = q ++ [.label l, .position j] ++ rest ∧ AInstanceAt w q i rs ∧
    w.ctx.prog.definitions[i.definition]? = some D ∧ D.member l = some m ∧ w.RowsRead i l m ∧
    ρ ∈ rs ++ [⟨i.frame l, m.expr⟩]

/-- The way `k` of `ws` reads exactly the places of which `S` holds. -/
def WayOf (ps : List Place) (ws : eval.query.ways.Ways) (k : Nat) (S : Place → Prop) : Prop :=
  k < ws.ways.val.length ∧ ∀ ρ, S ρ ↔ ∃ i, ps[i]? = some ρ ∧ WayReads ws k i

/-- A walk of the Rust along the key `R` (`Walk`): its state is the instance that `AInstanceAt`
reaches at `R`, with the way that reads the places on the route to it, or it has no state and no
instance is at `R` (there is at most one, by one route: `Walk.ainst_unique`); and the way of its
lists reads the places of `ListsOnWay`. -/
def WalkRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ps : List Place)
    (ws : eval.query.ways.Ways) (w : World) (R : Key) (wk : eval.query.world.Walk) : Prop :=
  ((wk.state = none ∧ ∀ I rs, ¬ AInstanceAt w R I rs) ∨
    ∃ s I rs, wk.state = some s ∧ AInstanceAt w R I rs ∧ InstanceRep nodes heap s.1.val I ∧
      WayOf ps ws s.2.val (· ∈ rs)) ∧
  WayOf ps ws wk.lists.val (ListsOnWay w R)

/-- The walks made (`World::walks`) along the paths `wps`, each once, with their index: the walk along
every path (`WalkRep`), and with a path the one above it. -/
def WalksRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ps : List Place)
    (ws : eval.query.ways.Ways) (w : World) (ix : eval.paths.PathIndex)
    (walks : List eval.query.world.Walk) (wps : List Usize) : Prop :=
  IxRep ix wps ∧ walks.length = wps.length ∧
    (∀ (k : Nat) (p : Usize) (wk : eval.query.world.Walk), wps[k]? = some p →
      walks[k]? = some wk → ∃ R, PathRep heap p.val R ∧ WalkRep nodes heap ps ws w R wk) ∧
    ∀ p ∈ wps, ∀ o s, heap.cells.val[p.val]? = some (.PathPush o s) → o ∈ wps

/-- The global reads of the `given` of the member `l` of the definition `d` (`OpenRead`, but for the
frame): what reading a unit that a value of its shape may name may read. -/
def GlobalRead (w : World) (d l : Nat) (ρ : Place) : Prop :=
  ∃ D m rv f rs, w.ctx.prog.definitions[d]? = some D ∧ D.member l = some m ∧
    Shape w.ctx d l m.ty rv ∧ rv.Names f ∧ UnitReads w f rs ∧ ρ ∈ rs

/-- A stored reference borrows only from a finished, self-contained record.
Only widening uses this form. Late reads always have their own material. -/
def Resolves (w : Late.World) (W : eval.query.world.World)
    (r full : eval.query.table.Record) : Prop :=
  (r.shared = false ∧ full = r) ∨
  (r.shared = true ∧ ¬ w.cut ∧ ∃ (i : Usize) (p : eval.query.table.Record),
    r.reads.items.val = [i] ∧ W.finished.val[i.val]? = some true ∧
    W.table.records.val[i.val]? = some p ∧ p.shared = false ∧ r.rep.is_top = .ok false ∧
    full = { r with elems := p.elems, families := p.families, shared := false })

theorem Resolves.keep {w : Late.World} {W V : eval.query.world.World}
    {r full : eval.query.table.Record} (h : Resolves w W r full)
    (keep : ∀ (i : Nat) (p : eval.query.table.Record), W.finished.val[i]? = some true →
      W.table.records.val[i]? = some p →
      V.finished.val[i]? = some true ∧ V.table.records.val[i]? = some p) :
    Resolves w V r full := by
  rcases h with own | ⟨shared,wide,i,p,read,done,get,localCopy,eq⟩
  · exact .inl own
  obtain ⟨flag,stored⟩ := keep _ _ done get
  exact .inr ⟨shared,wide,i,p,read,flag,stored,localCopy,eq⟩

theorem Resolves.accepting {w : Late.World} {W : eval.query.world.World}
    {r full : eval.query.table.Record} (h : Resolves w W r full) (cut : w.cut) :
    full = r := h.elim And.right fun h => (h.2.1 cut).elim

/-- **The exact record** `r` of a place `π` in the world `w`: it stands for the record that the
rules of the world give (`ARec.Rep`), its ways are ways of `ws`, and it can be copied. -/
def ExactRec (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ps : List Place)
    (ws : eval.query.ways.Ways) (w : Late.World) (π : Place) (r : eval.query.table.Record) : Prop :=
  ∃ a, RecordRep nodes heap ps ws r a ∧ Late.ARec.Rep w π a ∧
    (∀ j ∈ r.ways.items.val.map (·.val), j < ws.ways.val.length) ∧
    QueryTable.recSize r a + 2 ≤ Usize.max

/-- The record `r` that the world keeps of the round before for a place `π` of a world `w` with late
reads (`World::prev`): it stands for what the late reads of the place give (`LateRep`). -/
def PrevRec (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ps : List Place)
    (ws : eval.query.ways.Ways) (w : Late.World) (π : Place) (r : eval.query.table.Record) : Prop :=
  ∃ a, RecordRep nodes heap ps ws r a ∧ (w.cut → RecordJoin.LateRep w π a) ∧
    (∀ j ∈ r.ways.items.val.map (·.val), j < ws.ways.val.length) ∧
    QueryTable.recSize r a + 2 ≤ Usize.max

/-- **The world of the Rust** stands for the world `w` of a round of `c`: its context, its table
of places `ps`, the exact records of the places it finished (with the ways `W.ways`), the records of
the round before (`prev`), which a world with late reads, that of the requests a plan may accept, has
of no other place, the way `0` that reads nothing, and the facts of the paths it met. In the world of
the requests that widen the request it holds what is found of the paths that supplied values name, the
walks it made and the global reads it found too (a set for every entry). The table of places and the ways grow only after a room check (`World::id`,
`World::add_way`), so each holds at most one more than `storage::room` allows. This holds also while
a computation is under way (`ensure`). -/
structure WorldCore (nodes : List ir.program.Node) (c : Ctx) (w : Late.World)
    (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) : Prop where
  ctx : CtxRep W.ctx heap w.ctx
  kind : W.kind = .Accepting ↔ w.cut
  wfCtx : WfCtx W.ctx heap
  small : CellsSmall heap
  nodesEq : W.ctx.program.exprs.nodes.val = nodes
  table : PlaceTableRep nodes heap W.table ps
  finishedLen : W.finished.val.length = ps.length
  waitingLen : W.waiting.val.length = ps.length
  prevLen : W.prev.val.length = ps.length
  askedLen : W.asked.val.length = ps.length
  ways : WaysWf W.ways ps.length
  placesRoom : ps.length ≤ heapRoom + 1
  waysRoom : W.ways.ways.val.length ≤ heapRoom + 1
  wayZero : WayOf ps W.ways 0 fun _ => False
  records : ∀ (i : Nat) (π : Place) (r : eval.query.table.Record), ps[i]? = some π →
    W.finished.val[i]? = some true → W.table.records.val[i]? = some r →
    ∃ full, Resolves w W r full ∧ ExactRec nodes heap ps W.ways w π full
  prev : ∀ (i : Nat) (π : Place) (r : eval.query.table.Record), ps[i]? = some π →
    W.prev.val[i]? = some r → PrevRec nodes heap ps W.ways w π r
  prevNone : w.cut → ∀ π, π ∉ ps → ∀ o, ¬ w.out π o
  lateElem : w.cut → ∀ π t, w.elem π t → ∃ o, w.out π o
  later : ∃ xs, IdSetRep W.later xs ∧ ∀ i ∈ xs, ∃ ρ, ps[i]? = some ρ ∧ Late.GoodP w c.ann ρ
  asked : ∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), W.asked.val[i]? = some v →
    ∀ p ∈ v.val, ∃ ρ, PlaceRep nodes heap p ρ ∧ Late.GoodP w c.ann ρ ∧
      ∀ π, ps[i]? = some π → Late.Within w c.ann π ρ ∧ Wants w.ctx (GoodOut w c.ann) π ρ
  paths : ∃ pps, PathsInv W.ctx heap w.ctx W.paths pps
  named : W.kind = .Widening →
    Follow.NamedOk (wide c) c.ann nodes W.ctx heap W.named W.met
  walks : W.kind = .Widening → ∃ wps, WalksRep nodes heap ps W.ways w W.walk_index W.walks.val wps
  globals : W.kind = .Widening → (WfKeyTable W.globals ∧
      W.globals.entries.val.length ≤ W.global_sets.val.length) ∧
    ∀ d l k, keyGet W.globals d l 0 = some k →
    ∃ s xs, W.global_sets.val[k]? = some s ∧ IdSetRep s xs ∧ (∀ i ∈ xs, i < ps.length) ∧
      ∀ ρ, (∃ i ∈ xs, ps[i]? = some ρ) ↔ GlobalRead w d l ρ

/-- **The world of the Rust between two calls** (`WorldCore`) with no computation under way:
no place waits, none is on the stack, none is wanted and none has asked for places. -/
structure WorldRep (nodes : List ir.program.Node) (c : Ctx) (w : Late.World)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) : Prop
    extends WorldCore nodes c w W heap ps where
  idle : (∀ b ∈ W.waiting.val, b = false) ∧ NeedStackSpec.StackRep W.stack [] ∧
    W.wanted.val = [] ∧ ∀ v ∈ W.asked.val, v.val = []

/-- The places of a closure from `π`: `Pending` or `Reaches` of the world. -/
def Closes (w : World) (π : Place) : eval.query.machine.Closure → Place → Prop
  | .Pending => Pending w π
  | .Reaches => Reaches w π

/-- A `given` met (`GivenAt`) that no argument binds, at the place `ps[g.place]` of the closure: the
path of its instance, its definition and label, whether it has a fallback, the value the request
of `c` supplies at its key, and whether a request of the world may yet supply it. -/
def GivenRep (c : Ctx) (vals : List eval.request.ReqVal) (heap : eval.heap.Heap) (ps : List Place)
    (w : World) (g : eval.query.machine.GivenAt) : Prop :=
  ∃ Φ l fb, ps[g.place.val]? = some ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
    PathRep heap g.«instance».val Φ.instance.path ∧ g.definition.val = Φ.instance.definition ∧
    g.label.val = l ∧ g.fallback = fb.isSome ∧
    (match g.supplied with
      | none => c.req (Φ.keyOf l) = none
      | some v => ∃ rv, c.req (Φ.keyOf l) = some rv ∧ ReqValRep vals heap v.val rv) ∧
    (g.«open» = true ↔ w.Supplies Φ l)

/-- Physical membership and unbound givens for a set of visited places. -/
def ClosedOver (c : Ctx) (vals : List eval.request.ReqVal) (heap : eval.heap.Heap)
    (ps : List Place) (k : eval.query.machine.Closure) (visited : Place → Prop)
    (cl : eval.query.machine.Closed) : Prop :=
  cl.closure = k ∧
  ∃ xs, IdSetRep cl.places xs ∧ (∀ i ∈ xs, i < ps.length) ∧
    (∀ ρ, (∃ i ∈ xs, ps[i]? = some ρ) ↔ visited ρ) ∧
    (∀ g ∈ cl.givens.val, g.place.val ∈ xs ∧ GivenRep c vals heap ps (c.widening c.ann) g) ∧
    ∀ Φ l fb, visited ⟨Φ, .given l fb⟩ → Φ.instance.argument l = none →
      ∃ g ∈ cl.givens.val, ps[g.place.val]? = some ⟨Φ, .given l fb⟩

/-- **A closure of the Rust from `π`** in the world of the requests that widen `c`: of its kind, its
places by their ids in `ps` exactly the places of `Closes`, and its `given`s exactly those among
them that no argument binds. -/
def ClosedRep (c : Ctx) (vals : List eval.request.ReqVal) (heap : eval.heap.Heap)
    (ps : List Place) (k : eval.query.machine.Closure) (π : Place)
    (cl : eval.query.machine.Closed) : Prop :=
  ClosedOver c vals heap ps k (Closes (c.widening c.ann) π k) cl

end Lemma.Link
