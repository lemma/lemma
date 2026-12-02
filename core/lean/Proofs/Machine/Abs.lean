module
public import Proofs.Machine.Order

/-! Package M (the machine): the two steps of the stack machine, as the Lean says them. A place on
top of the stack whose rule is done leaves the stack and has an entry; a place whose rule needs
another place has it pushed on top of itself. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem OnRef.mem {E : List Entry} {ps : List Place} {is : List Nat} (h : OnRef E ps is)
    {a : Place} (ha : a ∈ ps) : ∃ i ∈ is, ∃ e, E[i]? = some e ∧ e.place = a := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨i, hi, e⟩ := ih ha
      exact ⟨i, List.mem_cons_of_mem _ hi, e⟩

theorem OnRef.head {E : List Entry} {p : Place} {ps : List Place} {i : Nat} {is : List Nat}
    (h : OnRef E (p :: ps) (i :: is)) : ∃ e, E[i]? = some e ∧ e.place = p :=
  (List.forall₂_cons.mp h).1

theorem OnRef.tail {E : List Entry} {p : Place} {ps : List Place} {i : Nat} {is : List Nat}
    (h : OnRef E (p :: ps) (i :: is)) : OnRef E ps is :=
  (List.forall₂_cons.mp h).2

theorem Abs.length_lt {c : Ctx} {E es0 es : List Entry} {π0 p : Place} {ps : List Place}
    {is : List Nat} (h : Abs c E es0 es π0 (p :: ps) is) : es.length < E.length := by
  have hnd : (es.map (·.place) ++ [p]).Nodup := by
    rw [List.nodup_append]
    refine ⟨h.ans.1, List.nodup_singleton p, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact ofEntries_none h.ans.1 (h.nostack _ List.mem_cons_self) e he
  have hsub : (es.map (·.place) ++ [p]).toFinset ⊆ (E.map (·.place)).toFinset := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_append, List.mem_map, List.mem_singleton] at hx ⊢
    rcases hx with ⟨e, he, rfl⟩ | rfl
    · obtain ⟨e', he', hp⟩ := h.sub e he
      exact ⟨e', he', hp⟩
    · obtain ⟨i, -, e, he, hp⟩ := OnRef.mem h.onref (List.mem_cons_self : x ∈ x :: ps)
      exact ⟨e, List.mem_of_getElem? he, hp⟩
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at h1
  have h2 := List.toFinset_card_le (E.map (·.place))
  simp only [List.length_append, List.length_map, List.length_singleton] at h1 h2
  omega

theorem Abs.height {c : Ctx} {E es0 es : List Entry} {π0 : Place} {ps : List Place}
    {is : List Nat} (h : Abs c E es0 es π0 ps is) : ps.length ≤ E.length :=
  h.onref.length_le h.inc

theorem Abs.fresh {c : Ctx} {E es0 es : List Entry} {π0 p : Place} {ps : List Place}
    {i0 : Nat} {is : List Nat} (hE : IsAnswer c E) (h : Abs c E es0 es π0 (p :: ps) (i0 :: is)) :
    ∀ a ∈ ps, a ≠ p := by
  intro a ha hap
  obtain ⟨i, hi, e, he, hep⟩ := OnRef.mem h.onref.tail ha
  obtain ⟨e0, he0, hp0⟩ := h.onref.head
  have hlt : i0 < i := (List.pairwise_cons.mp h.inc).1 i hi
  exact places_ne hE.1 he he0 (by omega) (hep.trans (hap.trans hp0.symm))

theorem ReadLater.append {es : List Entry} {i : Nat} (h : ReadLater es i) (new : List Entry) :
    ReadLater (es ++ new) i := by
  obtain ⟨j, e, e', hij, he, he', hr⟩ := h
  refine ⟨j, e, e', hij, ?_, ?_, hr⟩
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1]; exact he
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he').1]; exact he'

/-- The rule of the place on top of the stack is done: it has its entry, and leaves the stack. -/
theorem Abs.done {c : Ctx} {E es0 es : List Entry} {π0 p : Place} {ps : List Place}
    {i0 : Nat} {is : List Nat} {rs : List Place} {o : Outcome} (hE : IsAnswer c E)
    (h : Abs c E es0 es π0 (p :: ps) (i0 :: is)) (hs : Step c (Memo.ofEntries es) p rs o) :
    Abs c E es0 (es ++ [⟨p, o, rs⟩]) π0 ps is := by
  have hpn : ∀ x ∈ es, x.place ≠ p := ofEntries_none h.ans.1 (h.nostack p List.mem_cons_self)
  have hfresh := h.fresh hE
  have hle := ofEntries_le_append es [Entry.mk p o rs]
  have hlen : (es ++ [Entry.mk p o rs]).length = es.length + 1 := by simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_, h.onref.tail, (List.pairwise_cons.mp h.inc).2,
    ?_, ?_, ?_, ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨h.ans.1, List.nodup_singleton p, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact hpn e he
  · intro k e' hk
    by_cases hkl : k < es.length
    · rw [List.getElem?_append_left hkl] at hk
      rw [List.take_append_of_le_length hkl.le]
      exact h.ans.2 k e' hk
    · have hk' : k = es.length := by
        by_contra hne
        have : es.length < k := by omega
        rw [List.getElem?_eq_none (by simp; omega)] at hk
        exact absurd hk (by simp)
      subst hk'
      rw [List.getElem?_append_right (le_refl _)] at hk
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      rw [List.take_left]
      exact hs
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact h.sub e he
    · simp only [List.mem_singleton] at he
      subst he
      obtain ⟨e0, he0, hp0⟩ := h.onref.head
      exact ⟨e0, List.mem_of_getElem? he0, hp0⟩
  · obtain ⟨new, hnew⟩ := h.ext
    exact ⟨new ++ [⟨p, o, rs⟩], by rw [hnew, List.append_assoc]⟩
  · intro a ha
    apply ofEntries_none_of
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ofEntries_none h.ans.1 (h.nostack a (List.mem_cons_of_mem _ ha)) x hx
    · simp only [List.mem_singleton] at hx
      subst hx
      exact fun hh => hfresh a ha hh.symm
  · have ht := h.chain.tail
    simp only [List.tail_cons] at ht
    exact ht.imp (fun a b hab => hab.mono hle)
  · intro k e' hk hge
    by_cases hkl : k < es.length
    · rw [List.getElem?_append_left hkl] at hk
      rcases h.claimed k e' hk hge with h1 | h1 | ⟨a, ha, hf⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl (h1.append _))
      · rcases List.mem_cons.mp ha with rfl | ha'
        · right; left
          have hin := hf _ (fun x v hx => hx) rs o hs
          refine ⟨es.length, e', Entry.mk a o rs, hkl, ?_, by simp, hin⟩
          rw [List.getElem?_append_left hkl]; exact hk
        · exact Or.inr (Or.inr ⟨a, ha', hf.mono hle⟩)
    · have hk' : k = es.length := by
        by_contra hne
        rw [List.getElem?_eq_none (by simp; omega)] at hk
        exact absurd hk (by simp)
      subst hk'
      rw [List.getElem?_append_right (le_refl _)] at hk
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      cases ps with
      | nil =>
        left
        rcases h.root with ⟨-, hl⟩ | ⟨hnil, -⟩
        · simpa using hl
        · exact absurd hnil (List.cons_ne_nil _ _)
      | cons a ps' =>
        right; right
        cases h.chain with
        | cons_cons hr _ => exact ⟨a, List.mem_cons_self, hr.mono hle⟩
  · rcases h.root with ⟨hne, hl⟩ | ⟨hnil, -⟩
    · cases ps with
      | nil =>
        right
        refine ⟨rfl, Entry.mk p o rs, by simp, ?_⟩
        simpa using hl
      | cons a ps' =>
        left
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        rw [List.getLast?_cons_cons] at hl
        exact hl
    · exact absurd hnil (List.cons_ne_nil _ _)

/-- The rule of the place on top of the stack needs a place: it is pushed on top of it. -/
theorem Abs.need {c : Ctx} {E es0 es : List Entry} {π0 p q : Place} {ps : List Place}
    {i0 : Nat} {is : List Nat} (hdet : Determinism c) (hE : IsAnswer c E)
    (h : Abs c E es0 es π0 (p :: ps) (i0 :: is))
    (hq : Memo.ofEntries es q = none)
    (hneed : ∃ (M' : Memo) (rs : List Place) (o : Outcome), (Memo.ofEntries es).Le M' ∧
      Step c M' p rs o ∧ ∃ pre post, rs = pre ++ q :: post ∧ ∀ r ∈ pre, Memo.ofEntries es r ≠ none) :
    ∃ j, j < i0 ∧ Abs c E es0 es π0 (q :: p :: ps) (j :: i0 :: is) := by
  have hf := forced_of_need hneed
  obtain ⟨ep, hep, hpp⟩ := h.onref.head
  have hle := ofEntries_le_ref hdet h.ans hE h.sub
  have hstep := step_of_answer hE hep
  rw [hpp] at hstep
  have hin := hf _ hle _ _ hstep
  obtain ⟨j, eq, hj, hjq, hqq⟩ := read_earlier hE hep hin
  refine ⟨j, hj, h.ans, h.sub, h.ext, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.Forall₂.cons ⟨eq, hjq, hqq⟩ h.onref
  · exact List.pairwise_cons.mpr ⟨fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hj
      · exact hj.trans ((List.pairwise_cons.mp h.inc).1 x hx), h.inc⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hq
    · exact h.nostack a ha
  · exact List.IsChain.cons_cons hf h.chain
  · intro k e' hk hge
    rcases h.claimed k e' hk hge with h1 | h1 | ⟨a, ha, hfa⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨a, List.mem_cons_of_mem _ ha, hfa⟩)
  · rcases h.root with ⟨-, hl⟩ | ⟨hnil, -⟩
    · left
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      rw [List.getLast?_cons_cons]
      exact hl
    · exact absurd hnil (List.cons_ne_nil _ _)

end Lemma.Ir
