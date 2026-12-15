module
public import Proofs.Query.RoomLedgerWalk

/-! The room of the walks, route B, layer 5 (rw-run-1): **the walk part of the universe**. What
`World::walk` interns and gives ids, read off the Rust (world.rs `walk`, `app_children`,
`rows_place`, `rows_read`, `row_children`, `list_read`):

- `walk`: the root instance (`make_instance(root, 0, [])`);
- at a part `application n` of the key, per state of an instance `I`: `app_children` interns the
  frame `make_frame(I, owner)` and the key `path_push(path(I), Application(n))`, and gives an id to
  the place `⟨frame, e⟩` of the application;
- at a part `label l` (a row `[label l, position j]`), per state of an instance `I`: `rows_read`
  interns the key `path_push(path(I), Label(l))` when no argument binds `l`, `rows_place` the frame
  `make_frame(I, Some(l))` when the walk reads the list (`World.RowsRead`), and `row_children` and
  `list_read` give an id to the place `⟨frame, m.expr⟩` of the list.

`WalkObj`/`WalkPlace` are these objects and places for a walk along `R` (`wild` or not), at the
instances a state may be of (`WAt`); `walkCover_of` gives `WalkCover` from them, and
`walkCover_family` for every key of a family the walks start at (the premises `hcov` of
`walkLedger_holds` and `walkWildL_holds`). Each walk object belongs to `U.obj` or the current table charge.
The walk places belong to `U.places`. -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Ir.Demand Lemma.Link.RoomLedger

/-- **The objects a walk along `R` interns** (`World::walk`). -/
inductive WalkObj (w : World) (wild : Bool) (R : Key) : SObj → Prop where
  /-- `walk`: the root instance. -/
  | root : WalkObj w wild R (.inst (.mk w.ctx.prog.root [] []))
  /-- `app_children`: the frame of the application `n` of an instance a state may be of. -/
  | appFrame {i : Nat} {I : Instance} {n : Nat} {l : Option Nat} {e : Expr} (hi : i < R.length)
      (hW : WAt w wild (R.take i) I) (hn : R[i]? = some (.application n))
      (he : w.ctx.evidence.application I.definition n = some (l, e)) :
      WalkObj w wild R (.frame (I.frameOf l))
  /-- `app_children`: the key of the instances of the application `n`. -/
  | appKey {i : Nat} {I : Instance} {n : Nat} {l : Option Nat} {e : Expr} (hi : i < R.length)
      (hW : WAt w wild (R.take i) I) (hn : R[i]? = some (.application n))
      (he : w.ctx.evidence.application I.definition n = some (l, e)) :
      WalkObj w wild R (.key (I.path ++ [.application n]))
  /-- `rows_read`: the key of the member `l` that no argument binds. -/
  | rowsKey {i : Nat} {I : Instance} {l : Nat} (hi : i < R.length) (hW : WAt w wild (R.take i) I)
      (hl : R[i]? = some (.label l)) (ha : I.argument l = none) :
      WalkObj w wild R (.key (I.path ++ [.label l]))
  /-- `rows_place`: the frame of the list of the member `l` that the walk reads. -/
  | rowsFrame {i : Nat} {I : Instance} {l : Nat} {D : Definition} {m : MemberDecl}
      (hi : i < R.length) (hW : WAt w wild (R.take i) I) (hl : R[i]? = some (.label l))
      (hD : w.ctx.prog.definitions[I.definition]? = some D) (hm : D.member l = some m)
      (hr : w.RowsRead I l m) : WalkObj w wild R (.frame (I.frame l))

/-- **The places a walk along `R` gives ids** (`World::walk`). -/
inductive WalkPlace (w : World) (wild : Bool) (R : Key) : Place → Prop where
  /-- `app_children`: the place of the application `n`. -/
  | app {i : Nat} {I : Instance} {n : Nat} {l : Option Nat} {e : Expr} (hi : i < R.length)
      (hW : WAt w wild (R.take i) I) (hn : R[i]? = some (.application n))
      (he : w.ctx.evidence.application I.definition n = some (l, e)) :
      WalkPlace w wild R ⟨I.frameOf l, e⟩
  /-- `row_children`, `list_read`: the place of the list of the member `l` the walk reads. -/
  | rows {i : Nat} {I : Instance} {l : Nat} {D : Definition} {m : MemberDecl}
      (hi : i < R.length) (hW : WAt w wild (R.take i) I) (hl : R[i]? = some (.label l))
      (hD : w.ctx.prog.definitions[I.definition]? = some D) (hm : D.member l = some m)
      (hr : w.RowsRead I l m) : WalkPlace w wild R ⟨I.frame l, m.expr⟩

/-- **The cover of a walk from its universe**: a universe holding the objects and the places of a
walk along `R` covers it. -/
theorem walkCover_of {U : Univ} {w : World} {wild : Bool} {R : Key}
    (hO : ∀ o, WalkObj w wild R o → ∀ T, o ∈ U.obj ∨ o ∈ U.robj T)
    (hP : ∀ π, WalkPlace w wild R π → π ∈ U.places) :
    WalkCover U w wild R := by
  refine ⟨hO _ .root, fun i I hi hW => ⟨fun n hn T l e he => ?_, fun l hl T => ?_⟩⟩
  · exact ⟨hO _ (.appFrame hi hW hn he) T, hP _ (.app hi hW hn he),
      hO _ (.appKey hi hW hn he) T⟩
  · exact ⟨fun ha => hO _ (.rowsKey hi hW hl ha) T, fun D m hD hm hr =>
      ⟨hO _ (.rowsFrame hi hW hl hD hm hr) T, hP _ (.rows hi hW hl hD hm hr)⟩⟩

/-- The objects of the walks along the keys of a family `Wk`. -/
def WalkObjs (w : World) (wild : Bool) (Wk : Key → Prop) (o : SObj) : Prop :=
  ∃ R, Wk R ∧ WalkObj w wild R o

/-- The places of the walks along the keys of a family `Wk`. -/
def WalkPlaces (w : World) (wild : Bool) (Wk : Key → Prop) (π : Place) : Prop :=
  ∃ R, Wk R ∧ WalkPlace w wild R π

/-- **The premise `hcov` of `walkLedger_holds` (`wild = false`) and `walkWildL_holds`
(`wild = true`) from the universe**: a universe holding the objects and the places of the walks
along the keys of `Wk` covers every walk along one of them. -/
theorem walkCover_family {U : Univ} {w : World} {wild : Bool} {Wk : Key → Prop}
    (hO : ∀ o, WalkObjs w wild Wk o → ∀ T, o ∈ U.obj ∨ o ∈ U.robj T)
    (hP : ∀ π, WalkPlaces w wild Wk π → π ∈ U.places) :
    ∀ R, Wk R → WalkCover U w wild R :=
  fun R hR => walkCover_of (fun o h => hO o ⟨R, hR, h⟩) (fun π h => hP π ⟨R, hR, h⟩)

end Lemma.Link.QueryWorld
