module
public import Proofs.Steps.StepKeyedCount
public import Proofs.Steps.StepLookupDistinct
public import Proofs.Steps.KeyedRaiseAllR
public import Proofs.Machine.Cost
public import Proofs.TypeSound.F_Keyed
public import Proofs.ProgressKeyed

/-! Package K2: `StepRefines.keyed` without hypotheses. The table that `unique` and `index` read is
the table of the reachable answer `E` (`determinism`), so it has distinct rows with keys of the length
of the key of their definition; the places that the rule reads are those of the entry of `E`
(`costOkDistinct`), so its sources have room. -/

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
  have hk : Keys c (Memo.ofEntries es) ts rs os := (listScan_done_iff c _ ts rs os).mp hscan
  have hval : strict os (keyedOut c Φ index) = keyedOut c Φ index xs := kk_strict_values hxs _
  cases hpr : c.prog.parseRows xs.length xs with
  | none =>
    have h0 : Kd2OutGrowth c Φ index xs = 0 := by unfold Kd2OutGrowth; rw [hpr]
    rw [h0]
    norm_num
  | some rl0 =>
  obtain ⟨O, hO⟩ := ProgressKeyed.keyedOut_isSome (Φ := Φ) (idx := index) hpr
  have ho : strict os (keyedOut c Φ index) = some O := by rw [hval]; exact hO
  have hstep : Step c (Memo.ofEntries es) ⟨Φ, keyedExpr index le⟩ (⟨Φ, le⟩ :: rs) O := by
    cases index
    · exact Step.unique hm hts hk ho
    · exact Step.index hm hts hk ho
  rw [hval] at ho
  obtain ⟨rl, hp, ho'⟩ := Option.bind_eq_some_iff.mp ((kd_keyedOut_eq c Φ index xs).symm.trans ho)
  -- the growth of the end of the rule
  have hcount := keyed_count_rows (le := le) hk hxs hp ho'
  -- the room of the rule
  have hcost := hEx.cost _ _ hstep
  have hl : longest ≤ 2 ^ 30 - 1 := by unfold longest; norm_num
  have hgrow : Kd2OutGrowth c Φ index xs = Kd2Growth c Φ index rl := by
    unfold Kd2OutGrowth; rw [hp]
  have hmax : max (⟨Φ, le⟩ :: rs).dedup.length O.listLen ≤ longest := max_le hcost.1 hcost.2
  omega

/-- The operand of a typed `unique` or `index` is a list of instances of definitions with key parts
`ps`. -/
theorem typed_keyed_operand {P : Program} {Γ : Scope} {x : Expr} {T : Ty} (h : Typed P Γ x T) :
    ∀ index l, x = keyedExpr index l →
      ∃ E s ps, Typed P Γ l (.list E) ∧ E.instDefs = some s ∧ KeyParts P s ps := by
  induction h with
  | sub _ _ _ ih => exact ih
  | unique hl hs hk =>
    intro index l hx
    cases index <;> simp only [keyedExpr, Bool.false_eq_true, ↓reduceIte] at hx <;> cases hx
    exact ⟨_, _, _, hl, hs, hk⟩
  | index hl hs hk _ =>
    intro index l hx
    cases index <;> simp only [keyedExpr, Bool.false_eq_true, ↓reduceIte] at hx <;> cases hx
    exact ⟨_, _, _, hl, hs, hk⟩
  | _ =>
    intro index l hx
    cases index <;> simp only [keyedExpr, Bool.false_eq_true, ↓reduceIte] at hx <;> cases hx

/-- The keys of the rows that `unique` and `index` make have a range at most at their last place:
the elements are instances of definitions whose key parts are `ps` (`Typed`), the keys have the
types of `ps` (`keys_typed`), and a well formed key has a range at most at its last part
(`Program.KeyOk`). -/
theorem keyedRangeLast_proof : KeyedRangeLast := by
  intro c L es Φ le index v ts rs os xs hS hA hEx hm hts hscan hxs rl hp
  obtain ⟨E, hE', hR, e, he, hpe⟩ := hEx
  have hfr := framed_all' hS hE' hR e he
  rw [hpe] at hfr
  rcases hfr with ⟨d, Γ, a, ns, hF, hOcc, T', hT⟩ | ⟨m, u, j, heq, -⟩
  · obtain ⟨El, s, ps, hl, hs, hkp⟩ := typed_keyed_operand hT index le rfl
    obtain ⟨F, b, hLong⟩ := infra.occLong c c.ann L d Γ ns _ a hS hOcc
    cases hLong with
    | node hlen _ _ =>
    have hlen' : 0 < a.parts.length := by
      cases index <;> simp [keyedExpr, Expr.parts] at hlen <;> omega
    have hpart : (le, a.parts[0]) ∈ (keyedExpr index le).parts.zip a.parts := by
      rw [List.mem_iff_getElem]
      exact ⟨0, by cases index <;> simp [keyedExpr, Expr.parts] <;> omega,
        by cases index <;> simp [keyedExpr, Expr.parts]⟩
    have hOcc' := Occ.part hOcc hpart (by cases index <;> simp [keyedExpr, Expr.bodyOp?])
      (by cases index <;> simp [keyedExpr, Expr.IsGiven])
    have hsnd : SoundIn c c.ann (Memo.ofEntries es) := by
      have := soundIn_take infra families hS hA es.length
      rwa [List.take_length] at this
    have hty := hsnd ⟨Φ, le⟩ _ hm d Γ _ ns _ hF hOcc' hl
    have hv : ValTy c.prog c.ann Φ v (.list El) _ := hty
    obtain ⟨u, hu, -, hth⟩ := hv.asList
    rw [hts] at hu
    cases hu
    have hk : Keys c (Memo.ofEntries es) ts rs os := (listScan_done_iff c _ ts rs os).mp hscan
    obtain ⟨rows, hflat, -, hall⟩ := FKeyed.keys_typed infra hS hsnd hs hkp hth hk xs hxs
    have hp' : c.prog.parseRows xs.length xs = some rows := by
      subst hflat
      exact FKeyed.parseRows_flat c.prog rows _ (FKeyed.length_flat rows)
        (fun r hr => (hall r hr).2.2.2)
    rw [hp] at hp'
    cases hp'
    intro r hr
    obtain ⟨-, hdef, hparts, -⟩ := hall r hr
    obtain ⟨D, hD, hne, hkD⟩ := hkp.2 _ hdef
    have hok : Program.KeyOk D := (hS.planned.haccepted.htyped.2.2 _ D hD).1.2.2.2
    obtain ⟨ps', hps', hlast⟩ := hok.2.2 hne
    rw [hkD] at hps'
    cases hps'
    exact kd_rangeLast_of_parts hparts hlast
  · cases index <;> cases heq

theorem stepRefines_keyed_proof : StepRefines.keyed :=
  stepAt_keyed kdRaiseAllR_proof keyedRoom_proof keyedCount_proof

end Lemma.Link.Lists
