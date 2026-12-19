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
theorem representable_none {c : Ctx} (h : c.Representable) : (bare c).Representable := by
  have hn : (1 : Nat) < nameLimit := by unfold nameLimit; norm_num
  refine ⟨h.1, h.2.1, ⟨[], by simp; omega, by simp⟩, by simp, ⟨[[]], by simp; omega, ?_⟩,
    ⟨[], by simp; omega, ?_⟩⟩
  · rintro k (rfl | ⟨k0, x, hx, -⟩ | ⟨y, ⟨k0, x, hx, -⟩, -⟩)
    · simp
    · cases hx
    · cases hx
  · rintro y ⟨k0, x, hx, -⟩
    cases hx

/-- **`must`** of the place of an entry of an answer. -/
theorem must_entry_spec {nodes : List ir.program.Node} {c : Ctx} {es : List Entry} {e : Entry}
    (hS : Setup c c.ann) (hT : TotalLaw c es) (he : e ∈ es) (hrep : c.Representable) (hδ : c.δ = δRust)
    {W : eval.query.world.World} {heap : eval.heap.Heap}
    (hW : WorldRep nodes c (worldOf c .Accepting) W heap []) (hk : W.kind = .Accepting)
    (hwf : WfHeap nodes heap) {place : eval.outcome.Place} (hp : PlaceRep nodes heap place e.place) :
    eval.query.machine.must W heap place ⦃ r => match r.1 with
      | .Ok mk => MustGood c e.place r.2.2 mk
      | .Err s => s = .Index ⦄ := by
  have hS' : Setup (bare c) (bare c).ann := QueryDepthW.TS.setup_none hS
  have hd : WorldEnsure.Done W [] = fun _ => False := by
    funext ρ
    simp [WorldEnsure.Done]
  have hg := CleanEntry.entry_round hS hT (O := fun _ _ => False) (E := fun _ _ => False) he
  refine must_core (dp := c.rowDepth) (ps := []) (representable_none hrep) hδ ⟨⟨worldOf c .Accepting, ?_, trivial,
    ?_, fun _ => ⟨_, _, rfl, ?_⟩⟩, hwf⟩ hk hp hg.1 hg.2
  · exact stage_round hS' rfl (Late.table_empty (bare c) c.rowDepth)
  · exact { hW with named := fun h => by rw [hk] at h; cases h }
  · rw [hd]
    exact Late.Settled.start (bare c) c.rowDepth

end Lemma.Link.MustLoop
