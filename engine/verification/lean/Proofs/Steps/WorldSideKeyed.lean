module
public import Proofs.Steps.WorldSide

/-! Part S3 of proof plan q5 (the fields of `StepSide` for tables), for a memo of typed values
(`MemoTyW`, which the memos of witnesses have, `memoTyW_witnesses`).

- `side_lookupDistinct`: the table of a well-typed `lookup` is typed at a table type, so a table
  that a typed memo holds there has distinct rows (`ValTyW.keyed`); a key place is typed at a type of
  an element, so a typed memo holds no table there. -/

@[expose] public section

namespace Lemma.Ir.QueryDepthW.TS

open Classical Lemma.Link

variable {w : World} {A : Annotations} {L : Limits}

/-- A table is of no type of an element. -/
theorem keyed_not_elem {P : Program} {Φ : Frame} {rows : List (Instance × List Value)} {E : Elem}
    {n : Nat} (h : ValTyW P A Φ (.keyed rows) (.elem E) n) : False := by
  cases h with
  | scalar h => cases E <;> simp [Value.OfElem] at h

/-- **`StepSide.lookupDistinct`** for a typed memo: the tables that the rule of a well-typed
`lookup` reads have distinct rows. -/
theorem side_lookupDistinct (H : Hyp w A L) {M : Memo} (hM : MemoTyW w.ctx.prog A M) {Φ : Frame}
    {xt : Expr} {xks : List Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, .lookup xt xks⟩ d Γ ns a) :
    ∀ π' ∈ (⟨Φ, xt⟩ :: xks.map fun e => (⟨Φ, e⟩ : Place)), ∀ rows,
      M π' = some (.val (.keyed rows)) → Distinct rows := by
  intro π' hπ' rows hm
  obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
  cases hT0 with
  | @lookup _ _ s ps ht hl hk _ =>
  rcases List.mem_cons.mp hπ' with rfl | hπ'
  · obtain ⟨n, hv⟩ := part_valTyW H hM hP rfl (by simp [Expr.IsGiven])
      (by simp [Expr.parts]) hm ht
    cases hv with
    | keyed _ hd => exact hd
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hπ'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hip : i < ps.length := by omega
    have hz : (xks[i], ps[i]) ∈ xks.zip ps := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp; omega, by simp⟩
    obtain ⟨n, hv⟩ := part_valTyW H hM hP rfl (by simp [Expr.IsGiven])
      (by simp [Expr.parts]) hm (hk _ hz)
    exact (keyed_not_elem hv).elim

end Lemma.Ir.QueryDepthW.TS
