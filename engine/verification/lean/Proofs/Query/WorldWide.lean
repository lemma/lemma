module

public import Proofs.Query.WorldRounds

/-! **`World::ensure` and `World::record` in the world of the requests that widen the request**
(`wide`): it reads nothing late, so one round is enough and the world stays the same one. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW

variable {nodes : List ir.program.Node} {c : Ctx}

theorem wide_calm {C : Place → Prop} : Calm c 0 (wide c) C := fun h => h.elim

theorem wide_good {π : Place} (h : GoodP (c.widening c.ann) c.ann π) : Late.GoodP (wide c) c.ann π :=
  Late.goodP_whole.mpr h

/-- **`World::ensure`** of a good place: its id, with its record finished, or a stop for the
indices. -/
theorem ensure_wide_spec (hS : Setup c c.ann) (hrep : c.Fits) (hδ : c.δ = δRust)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c (wide c) W heap ps) (hwf : WfHeap nodes heap)
    {p : eval.outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ)
    (hg : Late.GoodP (wide c) c.ann ρ) :
    eval.query.world.World.ensure W heap p ⦃ r => match r.1 with
      | .Ok id => ∃ ps', WorldRep nodes c (wide c) r.2.1 r.2.2 ps' ∧
          HStep nodes W heap ps r.2.1 r.2.2 ps' ∧ ps'[id.val]? = some ρ ∧
          r.2.1.finished.val[id.val]? = some true
      | .Err s => s = .Index ⦄ := by
  refine spec_mono (ensure_spec (stage_wide hS) hrep hδ hW wide_calm hwf hp hg) ?_
  rintro ⟨r, W1, heap1⟩ hr
  cases r with
  | Err s => exact hr
  | Ok id =>
    obtain ⟨w', ps', -, hN, h1, -, h2, h3, h4⟩ := hr
    obtain rfl := hN.1 _root_.id
    exact ⟨ps', h1, h2, h3, h4⟩

/-- **`World::record`** of a good place: its exact record, whose ways are ways of the world, or a stop
for the indices. -/
theorem record_wide_spec (hS : Setup c c.ann) (hrep : c.Fits) (hδ : c.δ = δRust)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c (wide c) W heap ps) (hwf : WfHeap nodes heap)
    {p : eval.outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ)
    (hg : GoodP (c.widening c.ann) c.ann ρ) :
    eval.query.world.World.record W heap p ⦃ r => match r.1 with
      | .Ok rc => ∃ ps' a, WorldRep nodes c (wide c) r.2.1 r.2.2 ps' ∧
          HStep nodes W heap ps r.2.1 r.2.2 ps' ∧
          Done r.2.1 ps' ρ ∧
          RecordRep nodes r.2.2 ps' r.2.1.ways rc a ∧ ARec.Rep (c.widening c.ann) ρ a ∧
          ∀ j ∈ rc.ways.items.val.map (·.val), j < r.2.1.ways.ways.val.length
      | .Err s => s = .Index ⦄ := by
  refine spec_mono (record_spec (stage_wide hS) hrep hδ hW wide_calm hwf hp (wide_good hg)) ?_
  rintro ⟨r, W1, heap1⟩ hr
  cases r with
  | Err s => exact hr
  | Ok rc =>
    obtain ⟨w', ps', a, -, hN, h1, -, h2, hd, h3, h4, h5⟩ := hr
    obtain rfl := hN.1 _root_.id
    exact ⟨ps', a, h1, h2, hd, h3, (Late.rep_whole (c.widening c.ann)).mp h4, h5⟩

end Lemma.Link.WorldEnsure
