module
public import Proofs.Machine.CostReads

/-! The entries of an answer at a set of indices, in the order of the
answer, are the explanation of a place (`ExplainLaw`) when the set holds the place, every place
that its entries read and only places reached from the place. This is what `explain_place` gives:
the entries that its walk reaches, ordered by their indices in the memo. -/

@[expose] public section

namespace Lemma.Machine

open Lemma.Ir Classical

/-- The entries of an answer at indices that are its own. -/
noncomputable def entriesAt (es : List Entry) (is : List Nat) : List Entry :=
  is.filterMap fun k => es[k]?

theorem mem_entriesAt {es : List Entry} {is : List Nat} {e : Entry} :
    e ∈ entriesAt es is ↔ ∃ k ∈ is, es[k]? = some e := by
  unfold entriesAt
  simp [List.mem_filterMap]

/-- The places of an answer at distinct indices are distinct. -/
theorem entriesAt_nodup {es : List Entry} (hn : (es.map (·.place)).Nodup) {is : List Nat}
    (hi : is.Nodup) : ((entriesAt es is).map (·.place)).Nodup := by
  induction is with
  | nil => simp [entriesAt]
  | cons k ks ih =>
    rw [List.nodup_cons] at hi
    unfold entriesAt at ih ⊢
    rw [List.filterMap_cons]
    cases hk : es[k]? with
    | none => exact ih hi.2
    | some e =>
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hi.2⟩
      intro hm
      obtain ⟨x, hx, hxp⟩ := List.mem_map.mp hm
      obtain ⟨j, hj, hjx⟩ := mem_entriesAt.mp hx
      have hkl : k < es.length := (List.getElem?_eq_some_iff.mp hk).1
      have hjl : j < es.length := (List.getElem?_eq_some_iff.mp hjx).1
      have h1 : (es.map (·.place))[k]? = some e.place := by simp [hk]
      have h2 : (es.map (·.place))[j]? = some e.place := by simp [hjx, hxp]
      have := List.Nodup.eq_of_getElem?_eq hn (by simpa using hkl) (h1.trans h2.symm)
      subst this
      exact hi.1 hj

/-- The entries of an answer at increasing indices, cut before position `t`, are those at the
indices before the index at `t`. -/
theorem entriesAt_take_mem {es : List Entry} {is : List Nat} (hs : is.Pairwise (· < ·))
    {t k j : Nat} (ht : is[t]? = some k) (hj : j ∈ is) (hjk : j < k) {e : Entry}
    (he : es[j]? = some e) : e ∈ entriesAt es (is.take t) := by
  refine mem_entriesAt.mpr ⟨j, ?_, he⟩
  obtain ⟨u, hu⟩ := List.mem_iff_getElem?.mp hj
  have hut : u < t := by
    by_contra hge
    push Not at hge
    rcases Nat.lt_or_eq_of_le hge with hlt | rfl
    · obtain ⟨htl, htk⟩ := List.getElem?_eq_some_iff.mp ht
      obtain ⟨hul, huj⟩ := List.getElem?_eq_some_iff.mp hu
      have := List.pairwise_iff_getElem.mp hs t u htl hul hlt
      rw [htk, huj] at this
      omega
    · rw [ht] at hu; cases hu; omega
  have h : (is.take t)[u]? = some j := by simp [hut, hu]
  exact List.mem_of_getElem? h

/-- The entries at indices of the answer: one for each index, in order. -/
theorem entriesAt_getElem? {es : List Entry} {is : List Nat} (hl : ∀ k ∈ is, k < es.length)
    (t : Nat) : (entriesAt es is)[t]? = is[t]?.bind fun k => es[k]? := by
  induction is generalizing t with
  | nil => simp [entriesAt]
  | cons k ks ih =>
    have hk : k < es.length := hl k List.mem_cons_self
    have ih' := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    unfold entriesAt at ih' ⊢
    rw [List.filterMap_cons, List.getElem?_eq_getElem hk]
    cases t with
    | zero => simp
    | succ t => simp only [List.getElem?_cons_succ]; exact ih' t

theorem entriesAt_take {es : List Entry} {is : List Nat} (hl : ∀ k ∈ is, k < es.length)
    (t : Nat) : entriesAt es (is.take t) = (entriesAt es is).take t := by
  induction is generalizing t with
  | nil => simp [entriesAt]
  | cons k ks ih =>
    have hk : k < es.length := hl k List.mem_cons_self
    have ih' := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    unfold entriesAt at ih' ⊢
    cases t with
    | zero => simp
    | succ t =>
      rw [List.take_succ_cons, List.filterMap_cons, List.filterMap_cons,
        List.getElem?_eq_getElem hk]
      simp only [List.take_succ_cons]
      rw [ih' t]

/-- Two entries of an answer with one place are one entry. -/
theorem entry_eq_of_place {es : List Entry} (hn : (es.map (·.place)).Nodup) {x y : Entry}
    (hx : x ∈ es) (hy : y ∈ es) (h : x.place = y.place) : x = y :=
  List.inj_on_of_nodup_map hn hx hy h

/-- Two indices of an answer with one place are one index. -/
theorem index_eq_of_place {es : List Entry} (hn : (es.map (·.place)).Nodup) {i j : Nat}
    {x y : Entry} (hx : es[i]? = some x) (hy : es[j]? = some y) (h : x.place = y.place) :
    i = j := by
  have h1 : (es.map (·.place))[i]? = some x.place := by simp [hx]
  have h2 : (es.map (·.place))[j]? = some x.place := by simp [hy, h]
  exact List.Nodup.eq_of_getElem?_eq hn (by simpa using (List.getElem?_eq_some_iff.mp hx).1)
    (h1.trans h2.symm)

/-- A place reached from the place has an entry at one of the indices, when they hold the place
and every place that their entries read. -/
theorem reached_in {es : List Entry} {π : Place} (hn : (es.map (·.place)).Nodup) {is : List Nat}
    (hroot : ∃ k ∈ is, ∃ e, es[k]? = some e ∧ e.place = π)
    (hclosed : ∀ k ∈ is, ∀ e, es[k]? = some e → ∀ r ∈ e.reads,
      ∃ j ∈ is, ∃ e', es[j]? = some e' ∧ e'.place = r)
    {b : Place} (h : Reached es π b) : ∃ k ∈ is, ∃ e, es[k]? = some e ∧ e.place = b := by
  induction h with
  | here => exact hroot
  | read _ he hb ih =>
    obtain ⟨k, hk, e, hke, hep⟩ := ih
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp he
    simp only [Prod.mk.injEq] at hxe
    obtain ⟨hxp, -, hxr⟩ := hxe
    have := entry_eq_of_place hn hx (List.mem_of_getElem? hke) (hxp.trans hep.symm)
    subst this
    exact hclosed k hk x hke _ (hxr ▸ hb)

/-- A place reached from the place in the answer is reached in the entries at the indices. -/
theorem reached_sub {es : List Entry} {π : Place} (hn : (es.map (·.place)).Nodup) {is : List Nat}
    (hroot : ∃ k ∈ is, ∃ e, es[k]? = some e ∧ e.place = π)
    (hclosed : ∀ k ∈ is, ∀ e, es[k]? = some e → ∀ r ∈ e.reads,
      ∃ j ∈ is, ∃ e', es[j]? = some e' ∧ e'.place = r)
    {b : Place} (h : Reached es π b) : Reached (entriesAt es is) π b := by
  induction h with
  | here => exact Reached.here
  | read ha he hb ih =>
    obtain ⟨k, hk, e, hke, hep⟩ := reached_in hn hroot hclosed ha
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp he
    have := entry_eq_of_place hn hx (List.mem_of_getElem? hke)
      (by simp only [Prod.mk.injEq] at hxe; exact hxe.1.trans hep.symm)
    subst this
    exact Reached.read ih (List.mem_map.mpr ⟨x, mem_entriesAt.mpr ⟨k, hk, hke⟩, hxe⟩) hb

/-- The entries of an answer at increasing indices that hold the place, every place that their
entries read and only places reached from the place, are its explanation. -/
theorem explainLaw_of_indices {c : Ctx} {es : List Entry} {π : Place} (hA : IsAnswer c es)
    {is : List Nat} (hl : ∀ k ∈ is, k < es.length) (hs : is.Pairwise (· < ·))
    (hroot : ∃ k ∈ is, ∃ e, es[k]? = some e ∧ e.place = π)
    (hclosed : ∀ k ∈ is, ∀ e, es[k]? = some e → ∀ r ∈ e.reads,
      ∃ j ∈ is, ∃ e', es[j]? = some e' ∧ e'.place = r)
    (hreach : ∀ k ∈ is, ∀ e, es[k]? = some e → Reached es π e.place) :
    ExplainLaw c π (entriesAt es is) := by
  have hn := hA.1
  have hnd : is.Nodup := hs.imp (fun h => Nat.ne_of_lt h)
  refine ⟨⟨entriesAt_nodup hn hnd, ?_⟩, ?_, ?_⟩
  · intro t e' ht
    rw [entriesAt_getElem? hl] at ht
    obtain ⟨k, hk, hke⟩ := Option.bind_eq_some_iff.mp ht
    have hkm : k ∈ is := List.mem_of_getElem? hk
    refine Step.congr (hA.2 k e' hke) ?_
    intro r hr
    obtain ⟨e0, he0, he0p⟩ := reads_have_entries hA hke r hr
    obtain ⟨j, hj, e1, hje, he1p⟩ := hclosed k hkm e' hke r hr
    obtain ⟨u, hu⟩ := List.mem_iff_getElem?.mp he0
    have hut : u < k := by
      by_contra hge
      simp [hge] at hu
    have hu' : es[u]? = some e0 := by simpa [List.getElem?_take, hut] using hu
    have huj := index_eq_of_place hn hu' hje (he0p.trans he1p.symm)
    subst huj
    rw [hu'] at hje
    cases hje
    have htk : (es.take k).map (·.place) |>.Nodup :=
      hn.sublist ((List.take_sublist k es).map _)
    rw [← he0p, Memo.ofEntries_of_mem htk he0, ← entriesAt_take hl,
      Memo.ofEntries_of_mem (entriesAt_nodup hn (hnd.sublist (List.take_sublist t is)))
        (entriesAt_take_mem hs hk hj hut hu')]
  · obtain ⟨k, hk, e, hke, hep⟩ := hroot
    exact ⟨e, mem_entriesAt.mpr ⟨k, hk, hke⟩, hep⟩
  · intro e he
    obtain ⟨k, hk, hke⟩ := mem_entriesAt.mp he
    exact reached_sub hn hroot hclosed (hreach k hk e hke)

/-- The entries at increasing indices that are all from `a` on are in the order of the answer
from `a` on. -/
theorem entriesAt_sublist_drop {es : List Entry} :
    ∀ {is : List Nat} (a : Nat), is.Pairwise (· < ·) → (∀ k ∈ is, a ≤ k) →
      (entriesAt es is).Sublist (es.drop a)
  | [], _, _, _ => by simp [entriesAt]
  | k :: rest, a, hs, ha => by
    rw [List.pairwise_cons] at hs
    have ih := entriesAt_sublist_drop (es := es) (is := rest) (k + 1) hs.2
      (fun j hj => hs.1 j hj)
    have hak : a ≤ k := ha k List.mem_cons_self
    unfold entriesAt at ih ⊢
    rw [List.filterMap_cons]
    cases hk : es[k]? with
    | none => exact ih.trans (List.drop_sublist_drop_left es (by omega))
    | some e =>
      obtain ⟨hkl, hke⟩ := List.getElem?_eq_some_iff.mp hk
      refine List.Sublist.trans ?_ (List.drop_sublist_drop_left es hak)
      rw [List.drop_eq_getElem_cons hkl, hke]
      exact ih.cons_cons _

/-- The entries at increasing indices are in the order of the answer. -/
theorem entriesAt_sublist {es : List Entry} {is : List Nat} (hs : is.Pairwise (· < ·)) :
    (entriesAt es is).Sublist es := by
  simpa using entriesAt_sublist_drop (es := es) 0 hs (fun _ _ => Nat.zero_le _)

end Lemma.Machine
