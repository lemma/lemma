module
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
    PendingOk c (Memo.ofEntries es) := by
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

/-- `StepSide` of the memo of an answer, for a place that a reachable answer `E` has an entry for. -/
theorem stepSide_of_answer {c : Ctx} {L : Limits} {es E : List Entry} {π : Place}
    (hS : Setup c c.ann L) (hR : c.Representable) (hA : IsAnswer c es) (hE : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hent : HasEntry E π) : StepSide c (Memo.ofEntries es) π := by
  obtain ⟨Φ, x⟩ := π
  refine
    { cost := fun rs o hst => cost_of_step hS hA hE hall hent hst
      positions := ?_
      unitFits := ?_
      unitSizes := ?_
      prim := ?_
      sum := ?_
      product := ?_
      sort := ?_
      keyedTable := ?_
      keyedRangeLast := ?_
      lookupDistinct := ?_
      lookupRangeLast := ?_
      pending := fun _ _ _ => pendingOk_of_answer hA }
  · intro f n args hx
    simp only at hx
    subst hx
    obtain ⟨d', Γ', a', ns', hF, hO, -⟩ := framed_place hS hE hall hent (by intro m u h; cases h)
    cases hF with
    | mk hw hi hd hl hn hb =>
      have h1 := occ_binders_lt hO (counted_es hR)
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
    exact keyedRangeLast_proof c L es Φ le index v ts rs os xs hS hA ⟨E, hE, hall, hent⟩ hm hts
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
