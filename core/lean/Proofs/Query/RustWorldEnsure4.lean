module
public import Proofs.Query.RustWorldEnsure3

/-! Part C9a of goal 5, continued: a turn of `World::ensure` whose `advance` stops with a place.

The places pushed (the places wanted, then the place `q`) are lower than the top (`Pushable`): lower
in `ν`, or the canonical place of the top, decided as itself, while the top is decided as another.
So none of them waits (`push_need` does not panic): the top is not lower than itself, a place
waiting for an `ensure` around this one is higher than the entry, and a place waiting for this one
is higher than the top. The top now waits and is fresh; the place `q`, not finished, is above every
place waiting. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

variable {w : World} {A : Annotations} {L : Limits}

/-- A place that a step of the top `t` (of the place `ρ`) asks for, in the world `Wy` of the places
`psy` and the roots met `Ty` after `advance`: lower than the top, and asked for or the canonical
place of one, decided as itself. -/
def Pushable (w : World) (A : Annotations) (Ask : List Key → Place → Prop)
    (Wy : eval.query.world.World) (psy : List Place) (Ty : List Key) (t : Nat) (ρ σ : Place) :
    Prop :=
  (ν w A σ < ν w A ρ ∨ (ν w A σ = ν w A ρ ∧
    (∃ c : Usize, Wy.canon.val[t]? = some (some c) ∧ c.val ≠ t) ∧
    ∃ j : Usize, psy[j.val]? = some σ ∧ Wy.canon.val[j.val]? = some (some j))) ∧
  (Ask Ty σ ∨ ∃ ρ', Ask Ty ρ' ∧ Done w Ty ρ' σ ∧
    ∃ j : Usize, psy[j.val]? = some σ ∧ Wy.canon.val[j.val]? = some (some j))

theorem pushable_le {Ask : List Key → Place → Prop} {Wy : eval.query.world.World}
    {psy : List Place} {Ty : List Key} {t : Nat} {ρ σ : Place}
    (h : Pushable w A Ask Wy psy Ty t ρ σ) : ν w A σ ≤ ν w A ρ := by
  rcases h.1 with h | ⟨h, -⟩
  · exact le_of_lt h
  · exact le_of_eq h

/-- A place pushed is lower than the top in every later world. -/
theorem pushable_lw {Ask : List Key → Place → Prop} {Wy Wf : eval.query.world.World}
    {psy psf : List Place} {Ty : List Key} {t : Nat} {ρ σ : Place}
    (h : Pushable w A Ask Wy psy Ty t ρ σ) (hρ : psy[t]? = some ρ)
    (hc : ∀ (i : Nat) (j : Usize), Wy.canon.val[i]? = some (some j) →
      Wf.canon.val[i]? = some (some j))
    (hp : psy <+: psf) (hnd : psf.Nodup) {i : Nat} (hi : psf[i]? = some σ) :
    Lw w A Wf psf i t := by
  refine ⟨ρ, σ, getElem?_of_prefix hp hρ, hi, ?_⟩
  rcases h.1 with hlt | ⟨he, ⟨c, hc1, hc2⟩, j, hj, hjc⟩
  · exact Or.inl hlt
  · have hj' := getElem?_of_prefix hp hj
    have e := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1 hnd).mp (hi.trans hj'.symm)
    subst e
    exact Or.inr ⟨he, ⟨c, hc _ _ hc1, hc2⟩, j, hc _ _ hjc, rfl⟩

/-- A place pushed is an entry of the stack in every later world. -/
theorem pushable_entry {Ask : List Key → Place → Prop}
    (hAskP : ∀ T T' σ, T <+: T' → Ask T σ → Ask T' σ) {Wy Wf : eval.query.world.World}
    {psy psf : List Place} {Ty Tf : List Key} {t : Nat} {ρ σ π : Place}
    (h : Pushable w A Ask Wy psy Ty t ρ σ) (hρπ : ν w A ρ ≤ ν w A π)
    (hc : ∀ (i : Nat) (j : Usize), Wy.canon.val[i]? = some (some j) →
      Wf.canon.val[i]? = some (some j))
    (hp : psy <+: psf) (hT : Ty <+: Tf) (hnd : psf.Nodup) {i : Nat} (hi : psf[i]? = some σ) :
    Entry w A Ask Wf psf Tf π i := by
  refine ⟨σ, hi, (pushable_le h).trans hρπ, ?_⟩
  rcases h.2 with ha | ⟨ρ', hρ', hd, j, hj, hjc⟩
  · exact Or.inl (hAskP _ _ _ hT ha)
  · have hj' := getElem?_of_prefix hp hj
    have e := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1 hnd).mp (hi.trans hj'.symm)
    subst e
    exact Or.inr ⟨ρ', hAskP _ _ _ hT hρ', done_prefix hT hd, j, hc _ _ hjc, rfl⟩

/-- The flags after a step that stopped: those of `W` with the top waiting, padded. -/
theorem flags_err {W Wf : eval.query.world.World} {t : Nat} {v0 : alloc.vec.Vec Bool}
    (hv0 : v0.val = W.waiting.val.set t true) (htl : t < W.waiting.val.length) {k : Nat}
    (hk : Wf.waiting.val = v0.val ++ List.replicate k false) :
    (∀ i : Nat, i ≠ t → (Wf.waiting.val[i]? = some true ↔ W.waiting.val[i]? = some true)) ∧
      Wf.waiting.val[t]? = some true := by
  constructor
  · intro i hi
    rw [hk]
    by_cases hil : i < v0.val.length
    · rw [List.getElem?_append_left hil, hv0, waiting_set htl, ite_eq_right hi]
    · rw [List.getElem?_append_right (by omega)]
      have : W.waiting.val[i]? = none := by
        apply List.getElem?_eq_none
        rw [hv0, List.length_set] at hil
        omega
      rw [this]
      simp [List.getElem?_replicate]
  · rw [hk, List.getElem?_append_left (by rw [hv0, List.length_set]; exact htl), hv0,
      waiting_set htl, ite_eq_left rfl]

section Err

variable {nodes : List ir.program.Node} {wid : Bool} {gc : Nat → Nat} {G : List Key → Prop}
  {Ask : List Key → Place → Prop} {D : Finset Place} {π : Place} {W0 : eval.query.world.World}
  {heap1 : eval.heap.Heap} {ps1 : List Place} {T1 : List Key} {a0 Q0 : Nat}

/-- **No place pushed waits** after `advance` (whose flags are those of `W`, the top waiting,
padded). -/
theorem pushable_notWaiting {W : eval.query.world.World} {heap : eval.heap.Heap}
    {st : List Usize} {t : Usize} {ps : List Place} {T : List Key} {aw : Nat → Nat} {e : Nat}
    (I : EInv nodes w A wid G Ask D π gc W0 heap1 ps1 T1 a0 Q0 W heap (st ++ [t]) ps T aw e)
    {Wy : eval.query.world.World} {psy : List Place} {Ty : List Key} {ρ σ : Place}
    (hρ : ps[t.val]? = some ρ)
    (hflags : ∀ i : Nat, i ≠ t.val → Wy.waiting.val[i]? = some true →
      W.waiting.val[i]? = some true)
    (hc : ∀ (i : Nat) (j : Usize), W.canon.val[i]? = some (some j) →
      Wy.canon.val[i]? = some (some j))
    (hp : ps <+: psy) (hnd : psy.Nodup) (h : Pushable w A Ask Wy psy Ty t.val ρ σ) :
    ∀ i : Nat, psy[i]? = some σ → Wy.waiting.val[i]? ≠ some true := by
  intro i hi hw
  have hlw : Lw w A Wy psy i t.val :=
    pushable_lw h (getElem?_of_prefix hp hρ) (fun _ _ h => h) (List.prefix_refl _) hnd hi
  by_cases hit : i = t.val
  · subst hit; exact lw_irrefl hlw
  have hwW := hflags i hit hw
  by_cases ho : W0.waiting.val[i]? = some true
  · have h1 := outerHigh_mono I.w0len hp I.outerHigh i σ ho hi
    have hρπ : ν w A ρ ≤ ν w A π := by
      obtain ⟨σ', h', hle, -⟩ := I.entries t (by simp)
      rw [hρ] at h'
      cases h'
      exact hle
    have h2 : ν w A σ ≤ ν w A π := (lw_le hlw (getElem?_of_prefix hp hρ) hi).trans hρπ
    exact absurd h1 (not_lt.mpr h2)
  · obtain ⟨p, hp', hpi, -, hti, -⟩ := ours_below I.ord ⟨hwW, ho⟩ hit
    exact lw_irrefl (lw_trans hlw (lw_mono hc hp hti))

/-- **A top that is not finished leaves room for one more turn**: the top is a place of `D` not
finished and not fresh, so the turns so far are at most `ensN |D| - 1`. -/
theorem top_room (hD : ∀ T σ, G T → OnStack w Ask T σ → σ ∈ D)
    {W : eval.query.world.World} {heap : eval.heap.Heap}
    {st : List Usize} {t : Usize} {ps : List Place} {T : List Key} {aw : Nat → Nat} {e : Nat}
    (I : EInv nodes w A wid G Ask D π gc W0 heap1 ps1 T1 a0 Q0 W heap (st ++ [t]) ps T aw e)
    (hnf : W.finished.val[t.val]? = some false) : e + 1 ≤ ensN D.card := by
  obtain ⟨ρ, hρ, hρD⟩ := entry_mem hD I.good (I.entries t (by simp))
  have hnd := I.rep.table.2.1
  have hnot : ¬ IsFin W ps ρ := by
    rintro ⟨i, hi, hfi⟩
    have e' := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1 hnd).mp
      (hi.trans hρ.symm)
    rw [e', hnf] at hfi
    cases hfi
  have hc1 : 1 ≤ unfinCount D W ps :=
    Finset.card_pos.mpr ⟨ρ, Finset.mem_filter.mpr ⟨hρD, hnot⟩⟩
  have hfr : (fresh W0 W ps aw (unfinCount D W ps)).card ≤ (D.erase ρ).card := by
    refine fresh_card_le hnd fun i hi => ?_
    have hi' := (Finset.mem_filter.mp hi).2
    obtain ⟨p, hp, hpi, -⟩ := I.ord i hi'.1
    obtain ⟨σ, hσ, hσD⟩ := entry_mem hD I.good (I.entries _ (List.getElem_mem hp))
    rw [hpi] at hσ
    refine ⟨σ, hσ, Finset.mem_erase.mpr ⟨fun he => ?_, hσD⟩⟩
    subst he
    have e' := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hσ).1 hnd).mp
      (hσ.trans hρ.symm)
    subst e'
    have := ours_top I.ord hi'.1
    omega
  rw [Finset.card_erase_of_mem hρD] at hfr
  have hE := I.eLe
  have hc := I.cntLe
  have ha := I.a0Le
  have h1 : (D.card + 1) * (a0 - unfinCount D W ps) ≤ (D.card + 1) * (D.card - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold ensN
  have h2 : (D.card + 1) * (D.card - 1) + D.card ≤ (D.card + 1) * D.card := by
    rcases Nat.eq_zero_or_pos D.card with h0 | hpos
    · simp [h0]
    · have : (D.card + 1) * D.card = (D.card + 1) * (D.card - 1) + (D.card + 1) := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
  omega

end Err

end Lemma.Link.QueryWorld
