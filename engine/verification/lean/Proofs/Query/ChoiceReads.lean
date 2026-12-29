module
public import Proofs.Query.StoredRecord
public import Proofs.Query.WaySize
public import Proofs.Query.SelectedClosure
public import Proofs.Query.RequiredViable
public import Proofs.Query.WorldCompare

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.CloseLoop

open Lemma.Ir Lemma.Link.QueryTable Lemma.Link.WorldEnsure Lemma.Link.HeapSpec

variable {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
  {heap : eval.heap.Heap} {ps : List Place} {π : Place} {id : Usize}

/-- In a settled choice the stored reads and their shared ways describe
all immediate operands. Only an unbound given can have global reads. -/
theorem choice_reads (hW : WorldRep nodes c (wide c) W heap ps)
    (hi : ps[id.val]? = some π) (done : WorldEnsure.Done W ps π) (choice : OneChoice π) :
    eval.query.world.World.reads_of W id ⦃ reads =>
      ∃ rs, IdSetRep reads rs ∧ (∀ i ∈ rs, i < ps.length) ∧
        ∀ ρ, MayRead' (c.widening c.ann) π ρ ↔ ∃ i, ps[i]? = some ρ ∧ i ∈ rs ⦄ := by
  obtain ⟨i, hp, hf⟩ := done
  obtain rfl := RequiredLoop.idx_uniq hW.table.2.1 hi hp
  unfold eval.query.world.World.reads_of eval.query.world.World.try_reads_of
  simp only [WorldStorage.try_copy_eq,Lemma.Size.try_places_eq,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]
  refine spec_bind (placeTable_record_spec hW.table (List.getElem?_eq_some_iff.mp hi).1) ?_
  intro r hr
  obtain ⟨full,res,a, ⟨-, -, -, ⟨rs, ys, hrs, hys, hrl, hrd⟩, -⟩, hex, hwl, -⟩ :=
    hW.records _ _ _ hi hf hr
  rw [← res.fields.2.1,← res.fields.2.2.1]
  have ha := (Late.rep_whole (c.widening c.ann)).mp hex
  have room := hW.placesRoom
  have hrn := nodup_lt_length hrs.2.1 hrl
  have big := usize_big
  refine spec_bind (idSet_copy_spec hrs (by omega)) ?_
  intro reads hreads
  refine spec_bind (ways_places_spec hW.ways room hW.waysRoom hys
    (fun k hk => hwl k (by rw [hys.1]; exact hk)) hreads hrl) ?_
  rintro zs ⟨xs,hxs,hxl,hxm⟩
  rw [spec_ok]
  refine ⟨xs,hxs,hxl,fun ρ => ?_⟩
  constructor
  · intro read
    rcases (ha.reads ρ).mp read with direct | ⟨global, -⟩
    · obtain ⟨j,hj,h⟩ := (hrd ρ).mp direct
      exact ⟨j,hj,(hxm j).mpr h⟩
    · obtain ⟨_,_,_,_,_,eq,_⟩ := ha.global.mp global
      obtain ⟨_,_,_,_,_,rfl⟩ := choice
      cases eq
  · rintro ⟨j,hj,h⟩
    exact (ha.reads ρ).mpr (.inl ((hrd ρ).mpr ⟨j,hj,(hxm j).mp h⟩))

end Lemma.Link.CloseLoop
