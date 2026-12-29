module
public import Proofs.Query.DependencyProjection
public import Proofs.Query.WorldRounds

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.WorldStorage

open eval eval.query.table eval.query.world plan.occurrences.Direct.Insts
open WorldEnsure HeapSpec QueryTable
theorem material_fields {t : World} {r full : Record} (run : material t r = ok full) :
    full.rep = r.rep ∧ full.reads = r.reads ∧ full.ways = r.ways ∧ full.global = r.global := by
  unfold material at run
  split at run
  · obtain ⟨_,_,rest⟩ := (bind_eq_ok ..).mp run
    obtain ⟨_,_,eq⟩ := (bind_eq_ok ..).mp rest
    cases ok_injective eq
    exact ⟨rfl,rfl,rfl,rfl⟩
  · cases ok_injective run
    exact ⟨rfl,rfl,rfl,rfl⟩


/-- A completed full read identifies the exact slot and the two copies that
a closure actually uses. The same ensure call accounts for any index stop. -/
theorem record_fields {w t : World} {h g : heap.Heap} {p : outcome.Place}
    {r : core.result.Result Record storage.Stop} (run : w.record h p = ok (r,t,g)) :
    match r with
    | .Err e => w.ensure h p = ok (.Err e,t,g)
    | .Ok rc => ∃ i src, w.ensure h p = ok (.Ok i,t,g) ∧ t.table.record i = ok src ∧
        src.rep.is_top = rc.rep.is_top ∧
        src.reads.try_copy directIds () = ok (.Ok rc.reads,()) ∧
        src.ways.try_copy directIds () = ok (.Ok rc.ways,()) ∧ src.global = rc.global := by
  rw [record_eq] at run
  obtain ⟨⟨a,u,j⟩,make,rest⟩ := (bind_eq_ok ..).mp run
  cases a with
  | Err reason =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      WorldId.from_err,ok.injEq,Prod.mk.injEq] at rest
    obtain ⟨rfl,rfl,rfl⟩ := rest
    exact make
  | Ok i =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at rest
    obtain ⟨src,read,rest⟩ := (bind_eq_ok ..).mp rest
    obtain ⟨full,view,rest⟩ := (bind_eq_ok ..).mp rest
    obtain ⟨rep,sources,paths,flag⟩ := material_fields view
    obtain ⟨dst,copy,eq⟩ := (bind_eq_ok ..).mp rest
    cases ok_injective eq
    obtain ⟨top,reads,ways,global⟩ := copy_dependencies copy
    rw [rep] at top
    rw [sources] at reads
    rw [paths] at ways
    rw [flag] at global
    exact ⟨i,src,make,read,top,direct_copy_result (call := src.reads.try_copy directIds ()) reads,
      direct_copy_result (call := src.ways.try_copy directIds ()) ways,global⟩

end Lemma.Link.WorldStorage
