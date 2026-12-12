module
public import Proofs.QueryWorldTS
public import Proofs.TypeSound.P_OccTyped
public import Proofs.RankOcc

/-! Layer 9 of the room (route B), CNT, the list lengths (`world_listLen_le` of `room_design`): in a
world of a plan (`TS.Hyp`: the widening and the accepting world), every list or table a place may
have is at most as long as the evidence of every occurrence the place is well typed at. So the
reads per element of a list operator (`rd1 * len al`) and the frames of its body count the
elements of one list by `len`; a place that may have several lists (a `Top` place) is counted by
`el` instead (`Occ.elS`, `occWF`'s `t`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.QueryDepthW

variable {w : World} {A : Annotations} {L : Limits}

/-- **A list or a table of a well-typed place of a world of a plan is at most as long as the
evidence of its occurrence**, for every occurrence it is well typed at. -/
theorem world_listLen_le (H : TS.Hyp w A L) {π : Place} {v : Value} {ts : List Thunk}
    (h : MayOut w π (.val v)) (hv : v.asList? = some ts) {d : Nat} {Γ : Scope} {ns : List Nat}
    {a : Ann} (hP : PlaceTyW w.ctx.prog A π d Γ ns a) (hs : ¬ π.expr.IsSizeOf) :
    ts.length ≤ a.length := by
  obtain ⟨T, hT⟩ := occTyped w.ctx A L d Γ ns π.expr a H.setup hP.1 hs
  exact (TS.valTyW_elems (TS.mayOut_ok H h v rfl (TS.not_rigid_of_asList hv) d Γ ns a hP T hT)
    hv).1

/-- **`world_listLen_le` at the tied occurrences of a place**: at every occurrence of its
expression in its definition, with the operators and the owner of its frame, at which its frame is
well typed. -/
theorem world_listLen_le_occ (H : TS.Hyp w A L) {π : Place} {v : Value} {ts : List Thunk}
    (h : MayOut w π (.val v)) (hv : v.asList? = some ts) {d : Nat} {Γ : Scope} {ns : List Nat}
    {ops : List (Nat × Nat)} {a : Ann}
    (hocc : OccR w.ctx.prog A d Γ ns ops π.frame.operators π.frame.owner π.expr a)
    (hF : FrameTyW w.ctx.prog A π.frame Γ ns) (hs : ¬ π.expr.IsSizeOf) :
    ts.length ≤ a.length :=
  world_listLen_le H h hv ⟨hocc.toOcc, hF⟩ hs

end Lemma.Link.RoomCount
