module

public import Proofs.Query.RustLists2Lookup
public import Proofs.Query.RustLists2Room

/-! Part C8 of goal 5, run 7: **the premises of `lookupPost_holds`** that the query world and the
room of the query give. `hpu` is `qWorld_pinned` at the table place (given, so good); `hroomR`,
`hroomH` and `hks` are `lookup_rooms`, from `queryRoom ≤ roomCap` (`Planned.hroom`), the count at the
place (`LookupCount`) and the heap within the query's cells. Left as premises: `hTab` (a value of a
table place is a table without repeated keys) and `MapPrem` (the search). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Link.QueryAStep Lemma.Link.QueryTable Lemma.Link.QuerySearch

/-- **`lookup` in a query world within the room of the query**, its post and the read of its
error (`lookup_read_spec`): `hpu` from `qWorld_pinned` and the rooms from `lookup_rooms`. -/
theorem lookupRead_of_room (Lm : LoopEnv) (Lim : Nat) {w : World} {A : Annotations} {LL : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gv : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame} {t : Expr}
    {ks : List Expr} {Hb Sz : Nat} {P : Program} {N : Nat}
    (hn : WfExprs ctx.program.exprs.nodes.val) (hw : WfHeap ctx.program.exprs.nodes.val heap)
    (hcs : CellsSmall heap) (hD : DepthRep ctx.program.exprs.nodes.val heap depths)
    (hrr : ReadRepsRep ctx.program.exprs.nodes.val heap rr gv R)
    (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ)) (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val (.lookup t ks))
    (hlim : limit.val = w.depthLimit)
    (hW : QWorld w A) (hgp : ∀ ρ ∈ gv, GoodP w A ρ)
    (hTab : ¬ MayBePresent w ⟨Φ, t⟩ → (⟨Φ, t⟩ : Place) ∈ gv → ∀ v, MayOut w ⟨Φ, t⟩ (.val v) →
      ∃ rows, v = .keyed rows ∧ Distinct rows)
    (hbig : 2 ^ 45 ≤ Usize.max) (hroom : P.queryRoom A N ≤ Room.roomCap)
    (hcount : LookupCount P A N w Φ t ks)
    (hcells : heap.cells.val.length ≤ Room.H0 P A N + Room.Hq P A N)
    (hMap : LookGate w gv R Φ t ks → MapPrem Lm Lim { ctx, reps := rr, limit } place w A LL
      ctx.program.exprs.nodes.val heap gv R ⟨Φ, .lookup t ks⟩ more Hb Sz) :
    eval.query.astep.lists.lookup ctx heap depths { ctx, reps := rr, limit } place more ⦃ r =>
      AStepPost ctx.program.exprs.nodes.val w gv ⟨Φ, .lookup t ks⟩ heap more r ∧
      (∀ q, r.1 = .Err q → r.2.2.2 = more ∧ ∃ σ, PlaceRep ctx.program.exprs.nodes.val r.2.1 q σ ∧
        AStepErrRead w gv ⟨Φ, .lookup t ks⟩ σ) ∧
      (∀ G, (LookGate w gv R Φ t ks → Hb ≤ G) →
        r.2.1.cells.val.length ≤ heap.cells.val.length + G) ∧
      (∀ q, r.1 = .Err q → ¬ LookupDone gv R Φ t ks) ∧
      (∀ res, r.1 = .Ok res → LookupDone gv R Φ t ks) ⦄ := by
  obtain ⟨hR, hH, hK⟩ := lookup_rooms hbig hroom hcount hcells
  exact lookup_read_spec Lm Lim hn hw hcs hD hrr hEx hsz hΦ hop hlim
    (fun hnp hin o o' h h' => qWorld_pinned hW (hgp _ hin) hnp h h') hTab
    (fun _ rows h => hR rows h) hH hK hMap

/-- **`lookup` in a query world within the room of the query**: `lookupPost_holds` with `hpu` from
`qWorld_pinned` and the rooms from `lookup_rooms`. -/
theorem lookupPost_of_room (Lm : LoopEnv) (Lim : Nat) {w : World} {A : Annotations} {LL : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gv : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame} {t : Expr}
    {ks : List Expr} {Hb Sz : Nat} {P : Program} {N : Nat}
    (hn : WfExprs ctx.program.exprs.nodes.val) (hw : WfHeap ctx.program.exprs.nodes.val heap)
    (hcs : CellsSmall heap) (hD : DepthRep ctx.program.exprs.nodes.val heap depths)
    (hrr : ReadRepsRep ctx.program.exprs.nodes.val heap rr gv R)
    (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ)) (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val (.lookup t ks))
    (hlim : limit.val = w.depthLimit)
    (hW : QWorld w A) (hgp : ∀ ρ ∈ gv, GoodP w A ρ)
    (hTab : ¬ MayBePresent w ⟨Φ, t⟩ → (⟨Φ, t⟩ : Place) ∈ gv → ∀ v, MayOut w ⟨Φ, t⟩ (.val v) →
      ∃ rows, v = .keyed rows ∧ Distinct rows)
    (hbig : 2 ^ 45 ≤ Usize.max) (hroom : P.queryRoom A N ≤ Room.roomCap)
    (hcount : LookupCount P A N w Φ t ks)
    (hcells : heap.cells.val.length ≤ Room.H0 P A N + Room.Hq P A N)
    (hMap : LookGate w gv R Φ t ks → MapPrem Lm Lim { ctx, reps := rr, limit } place w A LL
      ctx.program.exprs.nodes.val heap gv R ⟨Φ, .lookup t ks⟩ more Hb Sz) :
    LookupPost ctx heap depths limit rr place more w gv ⟨Φ, .lookup t ks⟩ :=
  spec_mono (lookupRead_of_room Lm Lim hn hw hcs hD hrr hEx hsz hΦ hop hlim hW hgp hTab hbig hroom
    hcount hcells hMap) fun _ h => h.1

end Lemma.Link.QueryLists
