module

public import Proofs.Query.RustWorldNew
public import Proofs.Query.MustLoop
public import Proofs.Query.WorldStage
public import Proofs.QueryCleanEntry

/-! **`must`** at the place of an entry of an answer, from the world that `World::new` makes: the keys
of `Must`, or a stop for the indices (`must_entry_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.MustLoop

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
  refine ⟨⟨worldOf c .Accepting, ?_, trivial, ?_, fun _ => ⟨_, _, rfl, ?_⟩, .none⟩, hwf⟩
  · exact stage_round hS' rfl (Late.table_empty (bare c) c.rowDepth)
  · exact { hW with named := fun h => by rw [hk] at h; cases h }
  · rw [hd]
    exact Late.Settled.start (bare c) c.rowDepth

/-- **`must`** of the place of an entry of an answer. -/
theorem must_entry_spec {nodes : List ir.program.Node} {c : Ctx} {es : List Entry} {e : Entry}
    (hS : Setup c c.ann) (hT : TotalLaw c es) (he : e ∈ es) (hrep : c.Fits) (hδ : c.δ = δRust)
    {W : eval.query.world.World} {heap : eval.heap.Heap}
    (hW : WorldRep nodes c (worldOf c .Accepting) W heap []) (hk : W.kind = .Accepting)
    (hwf : WfHeap nodes heap) {place : eval.outcome.Place} (hp : PlaceRep nodes heap place e.place) :
    eval.query.machine.must W heap place ⦃ r => match r.1 with
      | .Ok mk => MustGood c e.place r.2.2 mk
      | .Err s => s = .Index ⦄ := by
  have hg := CleanEntry.entry_round hS hT (O := fun _ _ => False) (E := fun _ _ => False) he
  refine must_core (Z := none) (dp := c.rowDepth) (ps := []) (representable_none hrep) hδ .none .none
    (entry_state hS hW hk hwf) hk hp hg.1 hg.2

/-- The viability pass uses the empty request, independently of the widening request. -/
theorem viability_entry_spec {nodes : List ir.program.Node} {c : Ctx} {es : List Entry} {e : Entry}
    (hS : Setup c c.ann) (hT : TotalLaw c es) (he : e ∈ es) (hrep : c.Fits) (hδ : c.δ = δRust)
    {W : eval.query.world.World} {heap : eval.heap.Heap}
    (hW : WorldRep nodes c (worldOf c .Accepting) W heap []) (hk : W.kind = .Accepting)
    (hwf : WfHeap nodes heap) {place : eval.outcome.Place} (hp : PlaceRep nodes heap place e.place) :
    eval.query.machine.solve W heap place false ⦃ r => match r.1 with
      | .Ok result => Solution heap false nodes (bare c) c.rowDepth e.place r.2.1 r.2.2 result
      | .Err s => s = .Index ⦄ := by
  have hg := CleanEntry.entry_round hS hT (O := fun _ _ => False) (E := fun _ _ => False) he
  refine solve_core false (c := bare c) (Z := none) (dp := c.rowDepth) (ps := []) (representable_none (c := c) hrep) hδ .none .none
    ?_ hk hp hg.1 hg.2
  obtain ⟨⟨w, st, cut, rep, calm, -⟩, wf⟩ := entry_state hS hW hk hwf
  exact ⟨⟨w, st, cut, rep, calm, .none⟩, wf⟩

end Lemma.Link.MustLoop
