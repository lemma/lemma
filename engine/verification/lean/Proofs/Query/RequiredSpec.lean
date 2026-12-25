module

public import Proofs.Query.RustWorldNew
public import Proofs.Query.RequiredLoop
public import Proofs.Query.WorldStage
public import Proofs.Query.WorldWide
public import Proofs.QueryCleanEntry

/-! **`required`** at the place of an entry of an answer, from the world that `World::new` makes: the keys
of `RequiredByForm`, or a stop for the indices (`required_entry_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.RequiredLoop

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.WorldEnsure

/-- The encoded data of a context fits without its request. -/
theorem representable_none {c : Ctx} (h : c.Fits) : (bare c).Fits := by
  exact ⟨h.1, h.2.1, ⟨[], by simp⟩, by simp⟩

/-- The empty accepting world is ready for either result representation. -/
theorem entry_state {nodes : List ir.program.Node} {c : Ctx} (hS : Setup c c.ann)
    {W : eval.query.world.World} {heap : eval.heap.Heap}
    (hW : WorldRep nodes c (worldOf c .Accepting) W heap []) (hk : W.kind = .Accepting)
    (hwf : WfHeap nodes heap) : WState none nodes c c.rowDepth W heap [] := by
  have hS' : Setup (bare c) (bare c).ann := QueryDepthW.TS.setup_none hS
  have hd : WorldEnsure.Done W [] = fun _ => False := by
    funext ρ
    simp [WorldEnsure.Done]
  refine ⟨⟨worldOf c .Accepting, ?_, ⟨fun _ => rfl, fun _ => trivial⟩, ?_, fun _ => ⟨_, _, rfl, ?_⟩, .none⟩, hwf⟩
  · exact stage_round hS' rfl (Late.table_empty (bare c) c.rowDepth)
  · exact { hW with named := fun h => by rw [hk] at h; cases h }
  · rw [hd]
    exact Late.Settled.start (bare c) c.rowDepth

/-- **`required`** of the place of an entry of an answer. -/
theorem required_entry_spec {nodes : List ir.program.Node} {c : Ctx} {es : List Entry} {e : Entry}
    (hS : Setup c c.ann) (hT : TotalLaw c es) (he : e ∈ es) (hrep : c.Fits) (hδ : c.δ = δRust)
    {W : eval.query.world.World} {heap : eval.heap.Heap}
    (hW : WorldRep nodes c (worldOf c .Accepting) W heap []) (hk : W.kind = .Accepting)
    (hwf : WfHeap nodes heap) {place : eval.outcome.Place} (hp : PlaceRep nodes heap place e.place) :
    eval.query.machine.required W heap place ⦃ r => match r.1 with
      | .Ok mk => KeyFound (RequiredByForm c c.ann e.place) r.2.2 mk
      | .Err s => s = .Index ⦄ := by
  have hg := CleanEntry.entry_round hS hT (O := fun _ _ => False) (E := fun _ _ => False) he
  refine required_core (Z := none) (depth := c.rowDepth) (ps := []) (representable_none hrep) hδ .none .none
    (entry_state hS hW hk hwf) hk hp hg.1 hg.2

/-- The viability pass starts at the caller's widening table. -/
theorem viability_entry_spec {nodes : List ir.program.Node} {c : Ctx} {es : List Entry} {e : Entry}
    (hS : Setup c c.ann) (hT : TotalLaw c es) (he : e ∈ es) (hrep : c.Fits) (hδ : c.δ = δRust)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c (wide c) W heap ps)
    (hwf : WfHeap nodes heap) {place : eval.outcome.Place} (hp : PlaceRep nodes heap place e.place) :
    eval.query.machine.try_solve plan.occurrences.Direct.Insts.Lemma_irEvalQueryMachineRequiredBuffer W heap place false () ⦃ r => match r.1 with
      | .Ok result => Solution ⟨W, heap, ps⟩ false nodes c none e.place r.2.1 r.2.2.1 result
      | .Err s => s = .Index ⦄ := by
  have hg := CleanEntry.entry_round hS hT (O := fun _ _ => False) (E := fun _ _ => False) he
  refine solve_core false (c := c) (Z := none) (dp := none) (ps := ps) hrep hδ .none .none
    ?_ (by simp) hp ?_ hg.2
  · exact ⟨⟨wide c, stage_wide hS, by change False ↔ false = true; simp, hW, wide_calm, .none⟩, hwf⟩
  · exact wide_good (QueryDepthW.Rank.answer_good_widening hS _ hT e he)

end Lemma.Link.RequiredLoop
