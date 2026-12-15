module

public import Proofs.Query.RustLists2Model
public import Proofs.Query.RustSearchMember
public import Proofs.Query.RustLists2Spans

/-! Part C8 of goal 5, run 7: **one pick** of `keyed_values`. In a query world a place that may not
be `present` has at most one outcome (`qWorld_pinned`), and the Rust holds each id of a set once
(`repRep_parts_nodup`, from `valueRep_inj`). So, when no set read is `Top`, the instance values of
an element and the values of a key place are at most one each.

- `length_le_one_of_eq`: a list without repeats whose entries are all equal.
- `insts_len_le_one`: the instances of an exact record of a pinned place.
- `valuesR_len_le_one`: the values of an exact record of a pinned place.
- `elemVals_len_le_one`, `elemEs_len_le_one`: per element, at most one choice. -/

@[expose] public section

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir

theorem length_le_one_of_eq {α : Type} : ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, a = b) →
    l.length ≤ 1
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: l, hnd, h => by
    have hab : a ≠ b := by
      intro e
      rw [List.nodup_cons] at hnd
      exact hnd.1 (by simp [e])
    exact absurd (h a (by simp) b (by simp)) hab

/-- The instances of an exact record of a place with at most one outcome: at most one. -/
theorem insts_len_le_one {w : World} {ρ : Place} {a : ARec} (hA : ARec.Rep w ρ a)
    (hnd : a.rep.parts.insts.Nodup)
    (hpin : ∀ o o', MayOut w ρ o → MayOut w ρ o' → o = o') : a.rep.parts.insts.length ≤ 1 :=
  length_le_one_of_eq hnd fun x hx y hy => by
    have := hpin _ _ ((hA.insts x).mpr hx) ((hA.insts y).mpr hy)
    simpa using this

/-- The values of an exact record of a place with at most one outcome: at most one. -/
theorem valuesR_len_le_one {w : World} {ρ : Place} {a : ARec} (hA : ARec.Rep w ρ a)
    (hnd : a.rep.parts.lists.Nodup ∧ a.rep.parts.insts.Nodup ∧ a.rep.parts.other.Nodup)
    (hpin : ∀ o o', MayOut w ρ o → MayOut w ρ o' → o = o') : a.rep.valuesR.length ≤ 1 := by
  rcases hr : a.rep with p | r | ⟨f, p⟩
  · simp [ARep.valuesR]
  · simp [ARep.valuesR]
  · rw [hr] at hnd
    simp only [ARep.parts] at hnd
    obtain ⟨hl, hi, ho⟩ := hnd
    have hinst : ∀ j, ¬ (Value.inst j).IsListLike := by
      rintro j ⟨ts, h⟩
      simp [Value.asList?] at h
    have hlk : ∀ v ∈ p.lists, v.IsListLike := by
      intro v hv; exact hA.listsLike v (by rw [hr]; exact hv)
    have hok : ∀ v ∈ p.other, ¬ v.Rigid ∧ ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j := by
      intro v hv; exact hA.otherKind v (by rw [hr]; exact hv)
    have hmay : ∀ u ∈ (ARep.plain f p).valuesR, MayOut w ρ (.val u) := by
      intro u hu
      simp only [ARep.valuesR, List.mem_append, List.mem_map] at hu
      rcases hu with (⟨j, hj, rfl⟩ | hu) | hu
      · exact (hA.insts j).mpr (by rw [hr]; exact hj)
      · exact (hA.lists u (hlk u hu)).mpr (by rw [hr]; exact hu)
      · obtain ⟨h1, h2, h3⟩ := hok u hu
        exact (hA.other u h1 h2 h3).mpr (by rw [hr]; exact hu)
    apply length_le_one_of_eq
    · simp only [ARep.valuesR]
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨(List.nodup_map_iff fun _ _ h => by simpa using h).mpr hi, hl, ?_⟩, ho, ?_⟩
      · intro x hx y hy e
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
        exact hinst j (e ▸ hlk y hy)
      · intro x hx y hy e
        subst e
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
          exact (hok _ hy).2.2 j rfl
        · exact (hok _ hy).2.1 (hlk _ hx)
    · intro x hx y hy
      have := hpin _ _ (hmay x hx) (hmay y hy)
      simpa using this

/-- The instance values of an element whose place (if pending) has an exact record of a place with
at most one outcome, the ids of its set each once: at most one. -/
theorem elemVals_len_le_one {w : World} {R : Place → ARec} {t : Thunk}
    (h : ∀ ρ ∈ t.reads, ARec.Rep w ρ (R ρ) ∧ (R ρ).rep.parts.insts.Nodup ∧
      ∀ o o', MayOut w ρ o → MayOut w ρ o' → o = o') :
    (elemVals (fun p => (R p).rep) t).length ≤ 1 := by
  cases t with
  | ready u => simp [elemVals]
  | pending e Ψ =>
    obtain ⟨hA, hnd, hpin⟩ := h ⟨Ψ, e⟩ (by simp [Thunk.reads])
    simp only [elemVals, List.length_map]
    exact insts_len_le_one hA hnd hpin

/-- The choices of an element are at most its instance values. -/
theorem elemEs_len_le (P : Program) (R : Place → ARep) (t : Thunk) :
    (elemEs P R t).length ≤ (elemVals R t).length := by
  unfold elemEs
  exact List.length_filterMap_le _ _

/-- The starts of the elements after the last push (`keys_of_list`, line 632): per element the
choices before it, then all of them. -/
def startsAll {α : Type} (E : Thunk → List α) (ts : List Thunk) : List Nat :=
  (List.range ts.length).map (fun k => ((ts.take k).flatMap E).length) ++ [(ts.flatMap E).length]

theorem startsAll_getD {α : Type} (E : Thunk → List α) (ts : List Thunk) {k : Nat}
    (hk : k ≤ ts.length) : (startsAll E ts).getD k 0 = ((ts.take k).flatMap E).length := by
  unfold startsAll
  rcases Nat.lt_or_ge k ts.length with h | h
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp
  · have hk' : k = ts.length := by omega
    subst hk'
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
    simp

/-- **A span is at most the choices of its element** (the spans of `keys_of_list_loop2` over the
starts and the pool of `elems_fields`). -/
theorem spanOf_len_le {α : Type} (E : Thunk → List α) (ts : List Thunk)
    (P : List eval.query.astep.lists.Choice) {k : Nat} {t : Thunk} (hk : ts[k]? = some t) :
    (spanOf (startsAll E ts) P k).length ≤ (E t).length := by
  have hlt : k < ts.length := by
    rcases Nat.lt_or_ge k ts.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hk; cases hk
  unfold spanOf
  rw [startsAll_getD E ts (by omega), startsAll_getD E ts (by omega)]
  refine le_trans (spanFrom_length_le _ _ _) ?_
  rw [List.take_add_one, hk]
  simp

/-- A set that may be a value has a value (`hasValues` and `valuesR`). -/
theorem valuesR_ne_nil {A : ARep} (h : A.hasValues = true) : A.valuesR ≠ [] := by
  rcases A with p | r | ⟨f, ⟨ls, is, os⟩⟩
  · simp [ARep.hasValues] at h
  · simp [ARep.valuesR]
  · intro he
    simp only [ARep.valuesR, List.append_eq_nil_iff, List.map_eq_nil_iff] at he
    obtain ⟨⟨hi, hl⟩, ho⟩ := he
    simp [ARep.hasValues, AParts.isEmpty, hi, hl, ho] at h

/-- **One value per key place** (`hKV1` of `keyed_values_one_spec`): the values of a key place
that is given with an exact record, may be a value, has at most one outcome and holds each id of
its set once, are one. -/
theorem valuesR_len_one {w : World} {ρ : Place} {a : ARec} (hA : ARec.Rep w ρ a)
    (hnd : a.rep.parts.lists.Nodup ∧ a.rep.parts.insts.Nodup ∧ a.rep.parts.other.Nodup)
    (hpin : ∀ o o', MayOut w ρ o → MayOut w ρ o' → o = o') (hv : a.rep.hasValues = true) :
    a.rep.valuesR.length = 1 := by
  have h1 := valuesR_len_le_one hA hnd hpin
  have h2 := valuesR_ne_nil hv
  have : 0 < a.rep.valuesR.length := List.length_pos_iff.mpr h2
  omega

end Lemma.Link.QueryLists
