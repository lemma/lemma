module
public import Proofs.F1.AnswerScale
public import Proofs.Apply.Rule
public import Proofs.Room.RunBounds
public import Proofs.Machine.CostList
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

/-- The keyed value vector occurs in both the program and the request-specific plan. -/
theorem keyedRaw_charge (P : Program) (A : Annotations) (N cells heap : Nat) :
    Room.Lmax P A N * (1 + Room.κ P) * Room.bOutcome ≤ P.queryRoom A N cells heap := by
  unfold Program.queryRoom
  exact Lemma.Bytes.le_foldr_max_of_mem (by simp)

theorem keyedRaw_of_room {P : Program} {A : Annotations} {N cells heap : Nat}
    (h : P.queryRoom A N cells heap ≤ 2 ^ 29) :
    Room.Lmax P A N * (1 + Room.κ P) < Usize.max := by
  have cap := (keyedRaw_charge ..).trans h
  have word : 2 ^ 30 ≤ Usize.max := by scalar_tac
  unfold Room.bOutcome at cap
  omega

theorem keyedRaw_of_wide {c : Ctx} {L : Limits} (hs : Setup c c.ann L)
    (word : 2 ^ 63 ≤ Usize.max) :
    Room.Lmax c.prog c.ann L.rows * (1 + Room.κ c.prog) < Usize.max := by
  have cap := (keyedRaw_charge ..).trans hs.planned.hroom
  unfold Room.bOutcome Room.roomCap at cap
  omega

/-- `StepSide` of the memo of an answer, for a place that a reachable answer `E` has an entry for. -/
theorem stepSide_of_answer {c : Ctx} {L : Limits} {es E : List Entry} {π : Place}
    (hS : Setup c c.ann L) (hR : StepInput c) (hA : IsAnswer c es) (hE : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (sub : ∀ e ∈ es, HasEntry E e.place) (hent : HasEntry E π)
    (raw : Room.Lmax c.prog c.ann L.rows * (1 + Room.κ c.prog) < Usize.max) :
    StepSide c (Memo.ofEntries es) π := by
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
      keyedRaw := ?_
      keyedRangeLast := ?_
      lookupDistinct := ?_
      lookupRangeLast := ?_
      pending := fun _ _ _ => ⟨pendingOk_of_answer hA,F1.answer_size_factor hS hA hE hall sub⟩
      unitFactors := fun _ _ => F1.answer_size_factor hS hA hE hall sub }
  · intro f n args hx
    simp only at hx
    subst hx
    obtain ⟨d', Γ', a', ns', hF, hO, -⟩ := framed_place hS hE hall hent (by intro m u h; cases h)
    cases hF with
    | mk hw hi hd hl hn hb =>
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
  · intro le hx v ts hm hts
    simp only at hx hm
    obtain ⟨index, hk⟩ : ∃ index, x = keyedExpr index le := by
      rcases hx with hx | hx
      · exact ⟨false, by simp [keyedExpr, hx]⟩
      · exact ⟨true, by simp [keyedExpr, hx]⟩
    subst hk
    obtain ⟨e, he, hpe⟩ := hent
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
    have step := hE.2 i e hi
    rw [hpe] at step
    have agree := agree_answers_take hA hE i
    rcases keyed_step_shape step with ⟨_, _, _, _, hl, -, -, -, -⟩ | ⟨o, hl, hn⟩
    · have eq := agree.eq hm hl
      obtain ⟨entry, mem, -, value⟩ := kd_ofEntries_exists hl
      have bound := listLen_le_limit hS hE hall
        (RoomQ.rootListsWithin_Lmax _ _ L.rows hS.planned.haccepted.hshaped)
        entry (List.mem_of_mem_take mem)
      rw [value, ← eq] at bound
      have n : ts.length = (Outcome.val v).listLen := by
        cases v <;> simp [Value.asList?, Outcome.listLen] at hts ⊢ <;> subst ts <;> simp
      rw [n]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ bound) raw
    · exact absurd (agree.eq hm hl).symm (hn _)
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
