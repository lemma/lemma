module
public import Proofs.ListKeys
public import Proofs.Determinism
public import Proofs.Steps.StepLookupBase

/-! The tables that a `lookup` of an answer reads are distinct: the table that a place of `es` has is
the table that the reachable answer `E` has (`determinism`), and the reachable answers have distinct
tables (`listKeys_of_reachable`). -/

@[expose] public section

namespace Lemma.Link.Lists

open Lemma.Ir Classical

theorem kd_ofEntries_exists {es : List Entry} {x : Place} {v : Outcome}
    (h : Memo.ofEntries es x = some v) : ∃ e ∈ es, e.place = x ∧ e.outcome = v := by
  unfold Memo.ofEntries at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨a, List.mem_of_find?_eq_some ha, by simpa using List.find?_some ha, rfl⟩

/-- A table that a place of the reads of a `lookup` of a reachable answer `E` has in the answer `es`
has distinct rows. -/
theorem lookup_tables_distinct {c : Ctx} {es E : List Entry} (hA : IsAnswer c es) (hE : IsAnswer c E)
    (hR : ∀ (i : Nat) (e : Entry), E[i]? = some e →
      Swept c (Memo.ofEntries E) e.place ∨ ReadLater E i)
    {Φ : Frame} {xt : Expr} {xks : List Expr} (hh : HasEntry E ⟨Φ, .lookup xt xks⟩)
    {π' : Place} (hπ' : π' ∈ (⟨Φ, xt⟩ :: xks.map fun e => (⟨Φ, e⟩ : Place)))
    {rows : List (Instance × List Value)} (hm : Memo.ofEntries es π' = some (.val (.keyed rows))) :
    Distinct rows := by
  obtain ⟨e, he, hpe⟩ := hh
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hstep := hE.2 i e hi
  rw [hpe] at hstep
  generalize e.reads = rs at hstep
  generalize e.outcome = oo at hstep
  cases hstep with
  | lookup hgets hstr =>
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp (gets_defd' hgets π' hπ')
    obtain ⟨e2, he2, hp2, ho2⟩ := kd_ofEntries_exists ho
    have he2' : e2 ∈ E := List.mem_of_mem_take he2
    obtain ⟨e1, he1, hp1, ho1⟩ := kd_ofEntries_exists hm
    obtain ⟨hoo, -⟩ := determinism c es E hA hE e1 he1 e2 he2' (by rw [hp1, hp2])
    have hk : o = .val (.keyed rows) := by rw [← ho2, ← hoo, ho1]
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he2'
    have hlk := ListKeysProof.listKeys_of_reachable hE hR j e2 hj
    exact (hlk.1 rows (by rw [ho2, hk])).1

end Lemma.Link.Lists
