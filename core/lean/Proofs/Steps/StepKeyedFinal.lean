module
public import Proofs.Steps.StepKeyedCount
public import Proofs.Steps.StepLookupDistinct
public import Proofs.Steps.KeyedRaiseAllR
public import Proofs.Machine.PairsBound
public import Proofs.Machine.Cost

/-! Package K2: `StepRefines.keyed` without hypotheses. The table that `unique` and `index` read is
the table of the reachable answer `E` (`determinism`), so it has distinct rows with keys of the length
of the key of their definition; the places that the rule reads and the pairs that it makes are
those of the entry of `E` (`costOkDistinct`, `pairsBound_proof`), so its sources have room. -/

@[expose] public section

open Lemma.Machine

namespace Lemma.Link.Lists

open Lemma.Ir Lemma.Proofs Classical

theorem ofEntries_take_le {c : Ctx} {E : List Entry} (hE : IsAnswer c E) {i : Nat} {π : Place}
    {o : Outcome} (h : Memo.ofEntries (E.take i) π = some o) : Memo.ofEntries E π = some o := by
  obtain ⟨k, a, -, hk, hp, ho⟩ := Memo.ofEntries_take h
  have := Memo.ofEntries_of_mem hE.1 (List.mem_of_getElem? hk)
  rw [hp, ho] at this
  exact this

theorem agree_answers {c : Ctx} {es E : List Entry} (hA : IsAnswer c es) (hE : IsAnswer c E) :
    Memo.Agree (Memo.ofEntries es) (Memo.ofEntries E) := by
  intro π o o' h h'
  obtain ⟨e1, he1, hp1, ho1⟩ := kd_ofEntries_exists h
  obtain ⟨e2, he2, hp2, ho2⟩ := kd_ofEntries_exists h'
  obtain ⟨hoo, -⟩ := determinism c es E hA hE e1 he1 e2 he2 (by rw [hp1, hp2])
  rw [← ho1, ← ho2, hoo]

theorem agree_answers_take {c : Ctx} {es E : List Entry} (hA : IsAnswer c es) (hE : IsAnswer c E)
    (i : Nat) : Memo.Agree (Memo.ofEntries es) (Memo.ofEntries (E.take i)) :=
  fun π o o' h h' => agree_answers hA hE π o o' h (ofEntries_take_le hE h')

/-- What a step of `unique` and `index` is. -/
theorem keyed_step_shape {c : Ctx} {M : Memo} {Φ : Frame} {le : Expr} {index : Bool}
    {R : List Place} {O : Outcome} (h : Step c M ⟨Φ, keyedExpr index le⟩ R O) :
    (∃ v ts rs os, M ⟨Φ, le⟩ = some (.val v) ∧ v.asList? = some ts ∧ Keys c M ts rs os ∧
        strict os (keyedOut c Φ index) = some O ∧ R = ⟨Φ, le⟩ :: rs) ∨
    (∃ o, M ⟨Φ, le⟩ = some o ∧ o.NoValue) := by
  cases index
  · simp only [keyedExpr, Bool.false_eq_true, ↓reduceIte] at h
    cases h with
    | unique hl hv hk ho => exact Or.inl ⟨_, _, _, _, hl, hv, hk, ho, rfl⟩
    | uniqueNone hl hn => exact Or.inr ⟨_, hl, hn⟩
  · simp only [keyedExpr, ↓reduceIte] at h
    cases h with
    | index hl hv hk ho => exact Or.inl ⟨_, _, _, _, hl, hv, hk, ho, rfl⟩
    | indexNone hl hn => exact Or.inr ⟨_, hl, hn⟩

theorem keyedTable_proof : KeyedTable := by
  intro c es E Φ le index hA hE hR hH rl hm
  obtain ⟨e, he, hpe⟩ := hH
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hstep := hE.2 i e hi
  rw [hpe] at hstep
  have hagree := agree_answers_take hA hE i
  rcases keyed_step_shape hstep with ⟨v, ts, rs, os, hl, -, -, -, -⟩ | ⟨o, hl, hn⟩
  · have hv := hagree.eq hm hl
    obtain ⟨e2, he2, hp2, ho2⟩ := kd_ofEntries_exists hl
    have he2' : e2 ∈ E := List.mem_of_mem_take he2
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he2'
    have hk : e2.outcome = .val (.keyed rl) := by rw [ho2, ← hv]
    have hlk := ListKeysProof.listKeys_of_reachable hE hR j e2 hj
    exact ⟨(hlk.1 rl hk).1, ListKeysProof.keyLens_of_reachable hE hR j e2 hj rl hk⟩
  · have := hagree.eq hm hl
    exact absurd this.symm (hn _)

theorem keyedRoom_proof : KeyedGrowthRoom := by
  intro ctx heap c L memo es place Φ le index v ts rs os xs hE hpl hEx hm hts hscan hxs
  obtain ⟨E, hE', hR, hH⟩ := hEx
  have hA : IsAnswer c es := hE.2.2.2.2.2.2.1
  have hS : Setup c c.ann L := hE.2.2.2.2.1
  obtain ⟨e, he, hpe⟩ := hH
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hstep := hE'.2 i e hi
  have hagree := agree_answers_take hA hE' i
  have hk : Keys c (Memo.ofEntries es) ts rs os := (listScan_done_iff c _ ts rs os).mp hscan
  rw [hpe] at hstep
  generalize hRE : e.reads = RE at hstep
  generalize hOE : e.outcome = OE at hstep
  rcases keyed_step_shape hstep with ⟨v', ts', rs', os', hl, hva, hk', ho, rfl⟩ | ⟨o, hl, hn⟩
  swap
  · have := hagree.eq hm hl
    exact absurd this.symm (hn _)
  have hv := hagree.eq hm hl
  have hvv : v' = v := (Outcome.val.inj hv).symm
  subst hvv
  have hts' : ts' = ts := Option.some.inj (hva.symm.trans hts)
  subst hts'
  obtain ⟨rfl, rfl⟩ := Keys.det hagree hk hk'
  have hval : strict os (keyedOut c Φ index) = keyedOut c Φ index xs := kk_strict_values hxs _
  rw [hval] at ho
  obtain ⟨rl, hp, ho'⟩ := Option.bind_eq_some_iff.mp ((kd_keyedOut_eq c Φ index xs).symm.trans ho)
  -- the growth of the end of the rule
  have hcount := keyed_count_rows hm hk hxs hp ho'
  -- the cost and the pairs of the entry
  have hcost := costOkDistinct hS (determinism c) hE' hR E hE' (fun e he => ⟨e, he, rfl⟩) e he
  rw [hRE, hOE] at hcost
  have hpairs : pairsSum E ≤ 2 ^ 41 :=
    pairsBound_proof c L hS E hE' hR E hE' (fun e he => ⟨e, he, rfl⟩)
  have hvals : ∀ o' ∈ os, o'.IsVal = true := by
    intro o' ho'
    have := ListKeysProof.mapM_value_eq hxs
    rw [this] at ho'
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ho'
    rfl
  have hrv := keys_reads_val hk hvals
  have hsame : ∀ r ∈ (⟨Φ, le⟩ :: rs : List Place),
      Memo.ofEntries es r = Memo.ofEntries E r := by
    intro r hr
    obtain ⟨y, hy⟩ : ∃ y, Memo.ofEntries es r = some y := by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨_, hm⟩
      · obtain ⟨y, hy⟩ := hrv r hr
        exact ⟨_, hy⟩
    obtain ⟨x, hx⟩ := Step.defd hstep r hr
    have hyx := hagree.eq hy hx
    rw [hy, hyx, ofEntries_take_le hE' hx]
  have hmade : pairsMade (Memo.ofEntries es) (⟨Φ, le⟩ :: rs) ⟨Φ, keyedExpr index le⟩ OE ≤
      pairsSum E := by
    rw [pairsMade_congr hsame]
    have hmem : pairsMade (Memo.ofEntries E) e.reads e.place e.outcome ∈
        E.map fun e => pairsMade (Memo.ofEntries E) e.reads e.place e.outcome :=
      List.mem_map.mpr ⟨e, he, rfl⟩
    have := List.le_sum_of_mem hmem
    rw [hRE, hOE, hpe] at this
    exact this
  have hgrow : Kd2OutGrowth c Φ index xs = Kd2Growth c Φ index rl := by
    unfold Kd2OutGrowth; rw [hp]
  omega

theorem stepRefines_keyed_proof : StepRefines.keyed :=
  stepAt_keyed kdRaiseAllR_proof keyedTable_proof keyedRoom_proof keyedCount_proof

end Lemma.Link.Lists
