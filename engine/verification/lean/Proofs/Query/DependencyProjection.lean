module
public import Proofs.Query.DirectRecords
public import Proofs.Heap.Bind

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryTable

open eval.query.table HeapSpec

theorem copy_top {r t : Rep} (run : r.copy = ok t) : r.is_top = t.is_top := by
  unfold Rep.copy at run
  obtain ⟨⟨a,⟨⟩⟩,call,last⟩ := (bind_eq_ok ..).mp run
  cases a with
  | Err e => simp [plan.types.copied] at last
  | Ok x =>
    cases ok_injective last
    cases r with
    | Single v =>
      cases ok_injective call
      rfl
    | Plain f p | Top p =>
      unfold Rep.try_copy at call
      obtain ⟨⟨b,⟨⟩⟩,_,finish⟩ := (bind_eq_ok ..).mp call
      cases b <;> simp [uncurry, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at finish
      subst_vars; rfl

/-- Only these fields of a finished record can affect the widening traversal. -/
theorem copy_dependencies {r t : Record} (run : r.copy = ok t) :
    r.rep.is_top = t.rep.is_top ∧ r.reads.copy = ok t.reads ∧
    r.ways.copy = ok t.ways ∧ r.global = t.global := by
  rw [copy_record] at run
  obtain ⟨rep,top,h⟩ := (bind_eq_ok ..).mp run
  obtain ⟨_,_,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨_,_,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨_,reads,h⟩ := (bind_eq_ok ..).mp h
  obtain ⟨_,ways,h⟩ := (bind_eq_ok ..).mp h
  cases ok_injective h
  exact ⟨copy_top top,reads,ways,rfl⟩

end Lemma.Link.QueryTable
