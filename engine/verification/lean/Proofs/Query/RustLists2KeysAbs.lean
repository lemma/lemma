module

public import Proofs.Query.RustLists2OneRow
public import Proofs.Query.RustAStepSpec

/-! Part C8 of goal 5, run 8: **the abstract facts of `keys_of_list`** over the places it looked
up, in a query world, with the records of the places not given hidden (`R ρ` empty off `gv`).

- `keysLooked_upto`, `keyLookP_gv`: what `element_keys` looked up (`ElemLooked`) holds every place
  `KeyLookP`, so these are given and their records exact (`keyLookP_rep`).
- `elemInsts_len_le_one`, `values_len_le_one'`: with no `Top` element place, at most one instance
  per element; at most one value per key place.
- `onePick_of`: an element with one choice whose key places all may be values (`spans` full)
  makes `OnePick`. -/

@[expose] public section

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.QueryAStep

variable {w : World}

theorem keysUpto_take {B : Place → ARep} :
    ∀ {ps : List Place} {d : Nat} {σ : Place}, ps[d]? = some σ → (B σ).isEmptyB = true →
      ∀ p ∈ keysUpto B ps, p ∈ ps.take (d + 1)
  | [], _, _, h, _, _, _ => by simp at h
  | q :: ps, d, σ, hd, he, p, hp => by
    simp only [keysUpto, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · cases hq : (B q).isEmptyB with
      | true => simp [hq] at hp
      | false =>
        rw [hq] at hp
        simp only [Bool.false_eq_true, ↓reduceIte] at hp
        cases d with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hd
          subst hd
          rw [hq] at he
          cases he
        | succ d =>
          simp only [List.getElem?_cons_succ] at hd
          have := keysUpto_take hd he p hp
          simp only [List.take_succ_cons, List.mem_cons]
          exact Or.inr this

/-- The key places `choice_of` looked up hold the places `keysUpto`. -/
theorem keysLooked_upto {gv : List Place} {R : Place → ARec} {ps : List Place}
    (h : KeysLooked gv R ps) : ∀ p ∈ keysUpto (repOf R) ps, p ∈ gv := by
  rcases h with h | ⟨d, σ, hd, he, ht⟩
  · exact fun p hp => h p (keysUpto_sub hp)
  · exact fun p hp => ht p (keysUpto_take hd he p hp)

/-- An instance an element may be is a value of it (`elemVals`), when its place is given. -/
theorem inst_elemVals {gv : List Place} {R : Place → ARec} (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ))
    {t : Thunk} (hrd : ∀ ρ ∈ t.reads, ρ ∈ gv) {j : Instance} (hf : ForceOut w t (.val (.inst j))) :
    Value.inst j ∈ elemVals (repOf R) t := by
  cases t with
  | ready u =>
    rw [forceOut_ready_iff] at hf
    cases hf
    simp [elemVals]
  | pending e Ψ =>
    rw [forceOut_pending_iff] at hf
    have hA := hEx ⟨Ψ, e⟩ (hrd ⟨Ψ, e⟩ (by simp [Thunk.reads]))
    simp only [elemVals, List.mem_map, Value.inst.injEq, exists_eq_right]
    exact (hA.insts j).mp hf

/-- **What `element_keys` looked up is given.** -/
theorem keyLookP_gv {gv : List Place} {R : Place → ARec} (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ))
    {t : Thunk} (hlk : ElemLooked gv R w.ctx.prog t) : ∀ r, KeyLookP w R t r → r ∈ gv := by
  rintro r (hr | ⟨j, ps, hf, hp, hr⟩)
  · exact hlk.1 r hr
  · exact keysLooked_upto (hlk.2 _ (inst_elemVals hEx hlk.1 hf) j ps rfl hp) r hr

theorem keyLookP_rep {gv : List Place} {R : Place → ARec} (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ))
    {ts : List Thunk} (hlk : ∀ t ∈ ts, ElemLooked gv R w.ctx.prog t) :
    ∀ t ∈ ts, ∀ r, KeyLookP w R t r → ARec.Rep w r (R r) :=
  fun t ht r hr => hEx r (keyLookP_gv hEx (hlk t ht) r hr)

/-! ## At most one of each, with no `Top` place -/

section Pinned

variable {A : Annotations} {gv : List Place} {R : Place → ARec}
  (hW : QWorld w A) (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ)) (hgd : ∀ ρ ∈ gv, GoodP w A ρ)
  (hnd : ∀ ρ ∈ gv, (R ρ).rep.parts.lists.Nodup ∧ (R ρ).rep.parts.insts.Nodup ∧
    (R ρ).rep.parts.other.Nodup)
  (hhid : ∀ ρ, ρ ∉ gv → (R ρ).rep = ARep.empty)
include hW hEx hgd hnd hhid

omit hnd hhid in
/-- A place given that is not `Top` has at most one outcome. -/
theorem pinned_of_notTop {ρ : Place} (hρ : ρ ∈ gv) (hnt : (R ρ).rep.isTop = false) :
    ∀ o o', MayOut w ρ o → MayOut w ρ o' → o = o' := by
  have hnp : ¬ MayBePresent w ρ := fun hm => by
    rw [(rep_isTop (hEx ρ hρ)).mpr hm] at hnt
    cases hnt
  exact fun o o' h h' => qWorld_pinned hW (hgd ρ hρ) hnp h h'

/-- **At most one value per key place** (any place: given and not `Top`, or with no value). -/
theorem values_len_le_one' (p : Place) : (R p).rep.values.length ≤ 1 := by
  by_cases hp : p ∈ gv
  · cases ht : (R p).rep.isTop with
    | true =>
      cases hr : (R p).rep with
      | top q => simp [ARep.values]
      | single r => rw [hr] at ht; cases ht
      | plain f q => rw [hr] at ht; cases ht
    | false =>
      rw [values_length]
      exact valuesR_len_le_one (hEx p hp) (hnd p hp) (pinned_of_notTop hW hEx hgd hp ht)
  · rw [hhid p hp]
    simp [ARep.values, ARep.empty, AParts.empty]

/-- **At most one instance per element** whose place is not `Top`. -/
theorem elemInsts_len_le_one {t : Thunk} (hT : elemTop (repOf R) t = false) :
    (elemInsts (repOf R) t).length ≤ 1 := by
  cases t with
  | ready u => cases u <;> simp [elemInsts]
  | pending e Ψ =>
    simp only [elemInsts]
    by_cases hp : (⟨Ψ, e⟩ : Place) ∈ gv
    · exact insts_len_le_one (hEx _ hp) (hnd _ hp).2.1 (pinned_of_notTop hW hEx hgd hp hT)
    · show ((R ⟨Ψ, e⟩).rep).parts.insts.length ≤ 1
      rw [hhid _ hp]
      simp [ARep.parts, ARep.empty, AParts.empty]

/-- **At most one value per element** (`elemVals`) whose place is not `Top`. -/
theorem elemVals_len_le_one' {t : Thunk} (hT : elemTop (repOf R) t = false) :
    (elemVals (repOf R) t).length ≤ 1 := by
  cases t with
  | ready u => simp [elemVals]
  | pending e Ψ =>
    have := elemInsts_len_le_one hW hEx hgd hnd hhid (t := .pending e Ψ) hT
    simpa [elemVals, elemInsts] using this

/-- A choice whose key places all may be values (`values`) has one value per key place. -/
theorem onePick_key {e : Instance × List Place × Bool}
    (he : (e.2.1.map (repOf R)).all ARep.hasValues = true) :
    ∀ q ∈ e.2.1, (repOf R q).valuesR.length = 1 := by
  intro q hq
  have hv : (R q).rep.hasValues = true := by
    simp only [List.all_map, List.all_eq_true, Function.comp_apply] at he
    exact he q hq
  have hg : q ∈ gv := by
    by_contra hn
    rw [hhid q hn] at hv
    simp [ARep.hasValues, ARep.empty, AParts.empty, AParts.isEmpty] at hv
  have hnt : (R q).rep.isTop = false := by
    cases hr : (R q).rep with
    | top => rw [hr] at hv; simp [ARep.hasValues] at hv
    | single => rfl
    | plain => rfl
  exact valuesR_len_one (hEx q hg) (hnd q hg) (pinned_of_notTop hW hEx hgd hg hnt) hv

end Pinned

/-- An element with one choice that may give values (the entry of its span) makes `OnePick`. -/
theorem onePick_of {A : Annotations} {gv : List Place} {R : Place → ARec}
    (hW : QWorld w A) (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ)) (hgd : ∀ ρ ∈ gv, GoodP w A ρ)
    (hnd : ∀ ρ ∈ gv, (R ρ).rep.parts.lists.Nodup ∧ (R ρ).rep.parts.insts.Nodup ∧
      (R ρ).rep.parts.other.Nodup)
    (hhid : ∀ ρ, ρ ∉ gv → (R ρ).rep = ARep.empty) {P : Program} {ts : List Thunk}
    (h : ∀ t ∈ ts, ∃ e, elemEs P (repOf R) t = [e] ∧ e.2.2 = true) : OnePick P (repOf R) ts := by
  intro t ht
  obtain ⟨e, he, hv⟩ := h t ht
  refine ⟨e, he, onePick_key hW hEx hgd hnd hhid ?_⟩
  have hm : e ∈ elemEs P (repOf R) t := by rw [he]; simp
  obtain ⟨-, -, -, h4⟩ := mem_filterMap_choiceE.mp hm
  rw [← h4]; exact hv

end Lemma.Link.QueryLists
