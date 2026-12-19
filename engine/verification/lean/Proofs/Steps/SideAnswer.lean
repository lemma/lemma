module
public import Proofs.F1.AnswerScale
public import Proofs.Apply.Rule
public import Proofs.Apply.UnitFacts
public import Proofs.F1.StepPrim
public import Proofs.Steps.ListsBSide
public import Proofs.Steps.StepKeyedFinal
public import Proofs.Steps.StepLookupDistinct

/-! What the rule of a place needs besides `StepEnv` (`StepSide`), for the memo of an answer and a
place that a reachable answer of the plan has an entry for: the rule from the memo agrees with that
entry (`determinism`), and the entry is typed by the plan (`framed_all'`). -/

@[expose] public section

open Lemma.Machine

namespace Lemma.Link

open Lemma.Ir Lemma.Link.Apply Lemma.Link.Lists Classical

/-- The rule of a pending `given` from the memo of an answer gives `present`. -/
theorem pendingOk_of_answer {c : Ctx} {es : List Entry} (hA : IsAnswer c es) :
    PendingGivenOk c (Memo.ofEntries es) := by
  intro Φ l o h hb hr
  obtain ⟨e, he, hpe, hoe⟩ := kd_ofEntries_exists h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hst := hA.2 i e hi
  rw [hpe, hoe] at hst
  generalize e.reads = rs at hst
  cases hst with
  | givenBound hb' hf =>
    rw [hb] at hb'
    simp at hb'
  | givenSupplied hb' hD hm hr' hrs =>
    rw [hr] at hr'
    simp at hr'
  | givenPresent hb' hr' => rfl

open Aeneas.Std

/-- `StepSide` of the memo of an answer, for a place that a reachable answer `E` has an entry for.
The room of the reads and of what the rule gives (`cost`) and of the rows of a keyed list (`raw`)
are premises: the run establishes them by its checks before the step. -/
theorem stepSide_of_answer {c : Ctx} {es E : List Entry} {π : Place}
    (hS : Setup c c.ann) (hR : StepInput c) (hA : IsAnswer c es) (hE : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (sub : ∀ e ∈ es, HasEntry E e.place) (hent : HasEntry E π)
    (cost : ∀ rs o, Step c (Memo.ofEntries es) π rs o →
      rs.dedup.length ≤ Usize.max / 64 ∧ (π.expr.GivesRows → o.listLen ≤ Usize.max / 64))
    (raw : ∀ le, (π.expr = .unique le ∨ π.expr = .index le) → ∀ v ts rs os,
      Memo.ofEntries es ⟨π.frame, le⟩ = some (.val v) → v.asList? = some ts →
      Keys c (Memo.ofEntries es) ts rs os → os.length ≤ Usize.max / 8) :
    StepSide c (Memo.ofEntries es) π := by
  obtain ⟨Φ, x⟩ := π
  refine
    { cost := cost
      positions := ?_
      unitFits := ?_
      unitSizes := ?_
      prim := ?_
      sum := ?_
      product := ?_
      sort := ?_
      keyedTable := ?_
      keyedRaw := raw
      keyedRangeLast := ?_
      lookupDistinct := ?_
      lookupRangeLast := ?_
      pending := fun _ _ _ => ⟨pendingOk_of_answer hA,F1.answer_size_factor hS hA hE hall sub⟩
      unitFactors := fun _ _ => F1.answer_size_factor hS hA hE hall sub }
  · intro f n args hx
    simp only at hx
    subst hx
    obtain ⟨d', Γ', a', hF, hO, -⟩ := framed_place hS hE hall hent (by intro m u h; cases h)
    cases hF with
    | mk hw hi hd hl hb =>
      have h1 := occ_binders_le hO (counted_es hR)
      have : Φ.positions.length = Φ.binders.length := by
        simp [Frame.positions, Frame.binders]
      rw [this, hl]
      exact h1
  · intro fl hx
    simp only at hx
    subst hx
    exact unit_fits64 hS hE hall hent
  · intro fl os hx hg
    simp only at hx hg
    subst hx
    exact unit_size_table hS hA hE hall hent hg
  · intro op xs hx os vals hg hvals
    simp only at hx hg ⊢
    subst hx
    exact f1_prim_side hS hA hE hall hent os vals hg hvals
  · intro l b ty hx
    simp only at hx ⊢
    subst hx
    exact sum_side hS hA hE hall hent
  · intro l b hx
    simp only at hx ⊢
    subst hx
    exact product_side hS hA hE hall hent
  · intro l k dir hx
    simp only at hx ⊢
    subst hx
    exact sort_side hS hA hE hall hent
  · intro le hx rl hm
    simp only at hx hm
    obtain ⟨index, hk⟩ : ∃ index, x = keyedExpr index le := by
      rcases hx with hx | hx
      · exact ⟨false, by simp [keyedExpr, hx]⟩
      · exact ⟨true, by simp [keyedExpr, hx]⟩
    subst hk
    exact keyedTable_proof c es E Φ le index hA hE hall hent rl hm
  · intro le hx v ts rs os xs hm hts hk hxs rl hp
    simp only at hx hm hk
    obtain ⟨index, hk'⟩ : ∃ index, x = keyedExpr index le := by
      rcases hx with hx | hx
      · exact ⟨false, by simp [keyedExpr, hx]⟩
      · exact ⟨true, by simp [keyedExpr, hx]⟩
    subst hk'
    exact keyedRangeLast_proof c es Φ le index v ts rs os xs hS hA ⟨E, hE, hall, hent⟩ hm hts
      ((listScan_done_iff c _ ts rs os).mpr hk) hxs rl hp
  · intro xt xks hx π' hπ' rows hm
    simp only at hx hπ'
    subst hx
    exact lookup_tables_distinct hA hE hall hent hπ' hm
  · intro xt xks hx rows hm
    simp only at hx hm
    subst hx
    exact lookup_tables_rangeLast hS hA hE hall hent hm

end Lemma.Link
