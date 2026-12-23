module
public import Proofs.OccurrenceShape
public import Proofs.ListKeys
public import Proofs.Determinism
public import Proofs.Steps.StepLookupBase
public import Proofs.CommonRust

/-! The tables that a `lookup` of an answer reads are distinct: the table that a place of `es` has is
the table that the reachable answer `E` has (`determinism`), and the reachable answers have distinct
tables (`listKeys_of_reachable`). -/

@[expose] public section

namespace Lemma.Link.Lists

open Lemma.Ir Classical

/-- A table that a place of the reads of a `lookup` of a reachable answer `E` has in the answer `es`
has distinct rows. -/
theorem lookup_tables_distinct {c : Ctx} {es E : List Entry} (hA : IsAnswer c es) (hE : IsAnswer c E)
    (hR : ∀ (i : Nat) (e : Entry), E[i]? = some e →
      PlacedIn c E e.place ∨ ReadLater E i)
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
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp (Lemma.Ir.Gets.in_memo hgets π' hπ')
    obtain ⟨e2, he2, hp2, ho2⟩ := kd_ofEntries_exists ho
    have he2' : e2 ∈ E := List.mem_of_mem_take he2
    obtain ⟨e1, he1, hp1, ho1⟩ := kd_ofEntries_exists hm
    obtain ⟨hoo, -⟩ := determinism c es E hA hE e1 he1 e2 he2' (by rw [hp1, hp2])
    have hk : o = .val (.keyed rows) := by rw [← ho2, ← hoo, ho1]
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he2'
    have hlk := ListKeysProof.listKeys_of_reachable hE hR j e2 hj
    exact (hlk.1 rows (by rw [ho2, hk])).1


/-- The table of a typed `lookup` is typed at a table type. -/
theorem typed_lookup_table {P : Program} {Γ : Scope} {x : Expr} {T : Ty} (h : Typed P Γ x T) :
    ∀ t ks, x = .lookup t ks → ∃ s ps, Typed P Γ t (.keyed s ps) := by
  induction h with
  | sub _ _ _ ih => exact ih
  | lookup ht _ _ _ =>
    intro t ks hx
    cases hx
    exact ⟨_, _, ht⟩
  | _ => intro t ks hx; cases hx

/-- All rows of a typed lookup table have its declared key parts. -/
theorem lookup_tables_parts {c : Ctx} {es E : List Entry} (hS : Setup c c.ann)
    (hA : IsAnswer c es) (hE : IsAnswer c E)
    (hR : ∀ (i : Nat) (e : Entry), E[i]? = some e →
      PlacedIn c E e.place ∨ ReadLater E i)
    {Φ : Frame} {xt : Expr} {xks : List Expr} (hh : HasEntry E ⟨Φ, .lookup xt xks⟩)
    {rows : List (Instance × List Value)} (hm : Memo.ofEntries es ⟨Φ, xt⟩ = some (.val (.keyed rows))) :
    Lemma.Link.RowsKeyParts rows := by
  obtain ⟨e, he, hpe⟩ := hh
  have hfr := framed_all' hS hE hR e he
  rw [hpe] at hfr
  rcases hfr with ⟨d, Γ, a, hF, hOcc, T', hT⟩ | ⟨m, u, j, heq, -⟩
  · -- the table is typed at a table type
    obtain ⟨s, ps, ht⟩ := typed_lookup_table hT xt xks rfl
    have hlen := hOcc.arity hS.planned.hshaped
    have hlen' : 0 < a.parts.length := by simp [Expr.parts] at hlen; omega
    have hp : (xt, a.parts[0]) ∈ (Expr.lookup xt xks).parts.zip a.parts := by
      rw [List.mem_iff_getElem]
      exact ⟨0, by simp [Expr.parts]; omega, by simp [Expr.parts]⟩
    have hOcc' := Occ.part hOcc hp (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
    have hsnd : SoundIn c c.ann (Memo.ofEntries es) := by
      have := soundIn_take infra families hS.structural hA es.length
      rwa [List.take_length] at this
    have hty := hsnd ⟨Φ, xt⟩ _ hm d Γ _ _ hF hOcc' ht
    have hv : ValTy c.prog c.ann Φ (.keyed rows) (.keyed s ps) := hty
    cases hv with
    | keyed _ _ _ _ hk =>
      exact ⟨ps, hk⟩
  · cases heq

end Lemma.Link.Lists
