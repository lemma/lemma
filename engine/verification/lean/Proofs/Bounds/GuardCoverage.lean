module
public import Proofs.Bounds.GuardSolution

/-! Every active probe and all the frames it can inspect belong to
the world already counted from the accepting root. This also covers
probes in captured arguments and in member frames. -/

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

open Classical Lemma.Link Lemma.Size Lemma.eval QueryDepthW QueryDepthW.Rank FrameHold

variable {c : Ctx} {es : List Entry} {d : Region c} {π : Place}

def Covered {c : Ctx} (d : Region c) (es : List Entry) (π : Place) : Prop :=
  ∀ y, d.active y → ∀ e ∈ es, e.place ∈ Inspection.Scope y.frame →
    MadeP (c.possible c.ann) c.ann π.frame.start e.place

theorem solved_covered {nodes : List ir.program.Node} {W : query.world.World}
    {h : heap.Heap} {ms : query.machine.Requireds} {ps : List Place}
    (setup : Setup c c.ann) (law : TotalLaw c es)
    (rows : SolvedRows d nodes W h ms ps)
    (finished : FinishedMade nodes c (some c.rowDepth) π.frame.start W h ms) :
    Covered d es π := by
  obtain ⟨w,qs,cut,rep,calm,table,made⟩ := finished
  obtain rfl := places_unique rows.table rep.toWorldCore.table
  obtain ⟨O,E,rfl,T⟩ := calm (cut.mpr rfl)
  have seen := seen_round (TS.setup_none setup) T table
  intro y active e mem inside
  obtain ⟨i,get⟩ := List.getElem?_of_mem (rows.present active)
  have frame := (made y ⟨i,get,(rows.finished get).mp active⟩).2
  apply seen.made
  refine ⟨(CleanEntry.entry_round setup law (O := O) (E := E) mem).1,?_⟩
  rcases inside with within | ⟨j,o,within,eq⟩
  · exact Works.HoldB.within (C := Late.madeCheck _ c.ann π.frame.start) within frame
  · rw [eq]
    have held : HoldI (Late.madeCheck _ c.ann π.frame.start) j :=
      Works.HoldB.within within frame
    exact held.frame o

theorem made_count (setup : Setup c c.ann) (law : TotalLaw c es)
    (start : HasEntry es π) {ys : List Entry} (sub : ys.Sublist es)
    (made : ∀ a ∈ ys, MadeP (c.possible c.ann) c.ann π.frame.start a.place) :
    ys.length ≤ (c.possible c.ann).places c.ann π.frame.start := by
  obtain ⟨e,he,rfl⟩ := start
  have count := countable_possible setup (Works.entries_hold setup law e he)
  have unique := law.1.1.sublist (sub.map Entry.place)
  rw [← List.length_map (f := Entry.place),← List.toFinset_card_of_nodup unique,
    ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ count.places
  intro y hy
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  exact made a ma

theorem active_count (setup : Setup c c.ann) (law : TotalLaw c es)
    (start : HasEntry es π) (cover : Covered d es π) :
    (es.filter fun e => decide (d.active e.place)).length ≤
      (c.possible c.ann).places c.ann π.frame.start := by
  apply made_count setup law start List.filter_sublist
  intro e mem
  obtain ⟨he,act⟩ := List.mem_filter.mp mem
  exact cover e.place (of_decide_eq_true act) e he (.inl .refl)

theorem scope_count (setup : Setup c c.ann) (law : TotalLaw c es)
    (start : HasEntry es π) (cover : Covered d es π) {y : Place} (active : d.active y) (i : Nat) :
    Inspection.cost (Inspection.Scope y.frame) es i ≤
      (c.possible c.ann).places c.ann π.frame.start := by
  apply made_count setup law start (List.filter_sublist.trans (List.take_sublist i es))
  intro e mem
  obtain ⟨he,inside⟩ := List.mem_filter.mp mem
  exact cover y active e (List.mem_of_mem_take he) (of_decide_eq_true inside)

end Lemma.Ir.Execution.Conditions
