module
public import Proofs.Query.RoomLedgerWalkGlobKids
public import Proofs.Query.RoomLedgerWalkRawQuery
public import Proofs.Query.RustCloseLoopL

/-! Query entry specializations for canonical roots and exact raw read routes. -/

@[expose] public section

namespace Lemma.Link.QueryWorld

open Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Link.RoomCount Lemma.Link.QueryCanon

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Lemma.Ir.Entry} {e : Lemma.Ir.Entry} {T : List Key}

/-- All roots already in a query table are in the walk universe of that table. -/
theorem qRun_table_walkXr (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hR : QRun c A L e T) :
    ∀ R ∈ T, R ∈ walkXr (c.widening A L) A c.req L.rows T :=
  table_sub_walkXr (env_widening hS) hS.intake.2.2 (run_query hS hT he hR).1
    (qRun_paths hS hT he hR)

/-- The positive innermost root of the canonical result of an asked place belongs to the walk. -/
theorem qRun_done_root_walkXr (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hR : QRun c A L e T) {ρ σ : Place} (ha : QAsk c A L e T ρ)
    (hd : Done (c.widening A L) T ρ σ) :
    ∀ b, Innermost (Place.path σ) b → 0 < b →
      (Place.path σ).take b ∈ walkXr (c.widening A L) A c.req L.rows T := by
  have hg := (run_query hS hT he hR).1
  exact done_root_walkXr (env_widening hS) hS.intake.2.2 hg (qRun_paths hS hT he hR)
    ((asked_query hS hT he).1 T hg ρ ha).2 hd

end Lemma.Link.QueryWorld

namespace Lemma.Link.QueryClose

open Lemma.Ir Lemma.Link.RoomLedger

/-- At the start of close the empty base needs no relative key charge. -/
theorem routeCover_zero (U : Univ) (T : List Key) (ρ : Place) : RouteCover U T 0 ρ :=
  fun h => False.elim (Nat.lt_irrefl 0 h)

/-- The same start condition at the table returned by ensure. -/
theorem routeAfter_zero (U : Univ) (w : World) (G : List Key → Prop) (T : List Key) (ρ : Place) :
    RouteAfter U w G T 0 ρ := fun Tf _ _ _ _ => routeCover_zero U Tf ρ

open Lemma.Ir.Demand Lemma.Ir.FramesSitedProof Lemma.Link.QueryWorld Lemma.Link.RoomCount

/-- Use the source region and the original read, before canonicalization changes it.
At a visit lookup, the raw place id gives membership in the charged set via `MWorldL.places`.
The universe inclusion is the interface for the relative-key heap charge. -/
theorem qRun_rawRouteAfter {c : Ctx} {A : Annotations} {L : Limits} {es : List Lemma.Ir.Entry}
    {e : Lemma.Ir.Entry} {T : List Key} {U : Univ} {source read : Place} {b : Nat}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hR : QRun c A L e T) (ha : QAsk c A L e T read)
    (hf : HoldF (Region (c.widening A L)) source.frame)
    (hs : Innermost (Place.path source) b) (ho : MayReadOwn (c.widening A L) source read)
    {places : Finset Place} (hid : read ∈ places)
    (hcov : rawReadObjs places (Room.rhoMax c.prog A L.rows)
      (Room.Kd c.prog (Room.rhoMax c.prog A L.rows)) ⊆ U.robj T) :
    RouteAfter U (c.widening A L) (QRun c A L e) T b read := by
  intro Tf _ hpre _ _
  refine RouteCover.mono (T := T) ?_ hpre
  intro hb n hn hmax k hk hne
  exact Or.inr (hcov (qRun_raw_prefix hS hT he hR ha hf hs ho hid hb (.inr ⟨hn, hmax⟩) hk hne))

/-- The visit loop's raw read id supplies its charge at the input table of the actual call. -/
theorem qRun_routeAtLookup {c : Ctx} {A : Annotations} {L : Limits} {es : List Lemma.Ir.Entry}
    {e : Lemma.Ir.Entry} {T : List Key} {Λ : QueryMust.Ledg} {source read : Place} {b id : Nat}
    {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hM : QueryMust.MWorldL nodes Λ ctx (c.widening A L) true (QRun c A L e) W heap ps T)
    (hread : ps[id]? = some read) (ha : QAsk c A L e T read)
    (hf : HoldF (Region (c.widening A L)) source.frame)
    (hs : Innermost (Place.path source) b) (ho : MayReadOwn (c.widening A L) source read)
    (hcov : rawReadObjs (Λ.U.slots T) (Room.rhoMax c.prog A L.rows)
      (Room.Kd c.prog (Room.rhoMax c.prog A L.rows)) ⊆ Λ.U.robj T) :
    RouteAfter Λ.U (c.widening A L) (QRun c A L e) T b read :=
  qRun_rawRouteAfter hS hT he hM.run ha hf hs ho (hM.places (List.mem_of_getElem? hread)) hcov

/-- Semantic own reads at the canonical source are asked. A cover of the finite set of
asked reads supplies the close loop's full premise, including reads before any id lookup. -/
theorem qRun_readsCover {c : Ctx} {A : Annotations} {L : Limits} {es : List Lemma.Ir.Entry}
    {e : Lemma.Ir.Entry} {T : List Key} {U : Univ} {pre source : Place}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hR : QRun c A L e T) (ha : QAsk c A L e T pre) (hd : Done (c.widening A L) T pre source)
    (hcov : rawReadObjs ((asked_query hS hT he).2 T (run_query hS hT he hR).1).toFinset
      (Room.rhoMax c.prog A L.rows) (Room.Kd c.prog (Room.rhoMax c.prog A L.rows)) ⊆ U.robj T) :
    ReadsCover U (c.widening A L) (QRun c A L e) T source := by
  have hf := (canon_facts (env_widening hS) (run_query hS hT he hR).1
    (QueryDepthW.Rank.answer_good_widening hS _ hT e he) (entry_region_widening hS hT he)
    (entry_noZ hS hT he) ha hd).2.1
  intro b hs read ho
  have hr := read_asked ha hd (Record.mayReadOwn_mayRead ho)
  refine qRun_rawRouteAfter hS hT he hR hr hf hs ho ?_ hcov
  simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hr

end Lemma.Link.QueryClose
