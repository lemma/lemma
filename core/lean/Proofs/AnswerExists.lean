module
public import Proofs.TypeSound.Main4
public import Proofs.Explains
public import Mathlib.SetTheory.Ordinal.Rank

/-! Theorem 2, the answer exists (`CORE.md` 12): the assembly.

An answer is built from a **closed assignment** `G` of outcomes to places: a finite set of places, each
given by its rule from the outcomes of places that are lower in a well-founded order, the set closed
under sweeping, and every place in it swept or read by another. The places of `G` are laid out by the
rank of the order, and that layout is an answer (`IsAnswer`) in which every entry is swept or read by a
later one, and which holds every swept place. What is left of theorem 2, the construction of `G` from a
planned program and an accepted request, is the lemmas listed in the final report. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- A closed assignment of outcomes to places, for the order `Lower` of what a rule reads. -/
structure ClosedAssignment (c : Ctx) (Lower : Place → Place → Prop) (G : Memo) : Prop where
  wf : WellFounded Lower
  fin : {π | G π ≠ none}.Finite
  coh : ∀ π o, G π = some o →
    ∃ rs, Step c G π rs o ∧ ∀ π' ∈ rs, Lower π' π ∧ G π' ≠ none
  swept : ∀ π, Swept c G π → G π ≠ none
  tight : ∀ π, G π ≠ none → Swept c G π ∨
    ∃ π'' rs'' o'', G π'' = some o'' ∧ Step c G π'' rs'' o'' ∧ π ∈ rs''

theorem exists_entry (c : Ctx) (Lower : Place → Place → Prop) (G : Memo)
    (h : ClosedAssignment c Lower G) :
    ∃ E : Place → Entry, ∀ π, G π ≠ none →
      (E π).place = π ∧ G π = some (E π).outcome ∧ Step c G π (E π).reads (E π).outcome ∧
        ∀ π' ∈ (E π).reads, Lower π' π ∧ G π' ≠ none := by
  have key : ∀ π, ∃ e : Entry, G π ≠ none →
      e.place = π ∧ G π = some e.outcome ∧ Step c G π e.reads e.outcome ∧
        ∀ π' ∈ e.reads, Lower π' π ∧ G π' ≠ none := by
    intro π
    by_cases hπ : G π = none
    · exact ⟨⟨π, .val (.bool true), []⟩, fun hh => absurd hπ hh⟩
    · obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp hπ
      obtain ⟨rs, hs, hl⟩ := h.coh π o ho
      exact ⟨⟨π, o, rs⟩, fun _ => ⟨rfl, ho, hs, hl⟩⟩
  choose E hE using key
  exact ⟨E, hE⟩

/-- The places of a list sorted by the rank of a well-founded order. -/
theorem exists_layout (Lower : Place → Place → Prop) (hwf : WellFounded Lower) (S : Finset Place) :
    ∃ l : List Place, l.Nodup ∧ (∀ π, π ∈ l ↔ π ∈ S) ∧
      ∀ (i j : Nat) (a b : Place), l[i]? = some a → l[j]? = some b → Lower a b → i < j := by
  let rk : Place → Ordinal := hwf.rank
  let r : Place → Place → Prop := fun a b => rk a ≤ rk b
  have : Std.Total r := ⟨fun a b => le_total (rk a) (rk b)⟩
  have : IsTrans Place r := ⟨fun a b c h1 h2 => (le_trans h1 h2 : rk a ≤ rk c)⟩
  let l := List.insertionSort r S.toList
  have hp : l.Perm S.toList := List.perm_insertionSort r S.toList
  have hs : l.Pairwise r := List.pairwise_insertionSort r S.toList
  refine ⟨l, hp.nodup_iff.mpr S.nodup_toList, fun π => ?_, ?_⟩
  · rw [hp.mem_iff]; simp
  · intro i j a b ha hb hab
    have hlt : rk a < rk b := hwf.rank_lt_of_rel hab
    rcases lt_trichotomy i j with h | h | h
    · exact h
    · subst h
      rw [ha] at hb
      cases hb
      exact absurd hab (hwf.irrefl.irrefl a)
    · exfalso
      obtain ⟨hi, ea⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨hj, eb⟩ := List.getElem?_eq_some_iff.mp hb
      have := List.pairwise_iff_getElem.mp hs j i hj hi h
      simp only [r, ea, eb] at this
      exact absurd hlt (not_lt.mpr this)

/-- A closed assignment is an answer in which every swept place has an entry and every entry is swept
or read by a later one. -/
theorem answer_of_closed {c : Ctx} {Lower : Place → Place → Prop} {G : Memo}
    (h : ClosedAssignment c Lower G) :
    ∃ es, IsAnswer c es ∧ (∀ π, Swept c (Memo.ofEntries es) π → HasEntry es π) ∧
      ∀ i e, es[i]? = some e → Swept c (Memo.ofEntries es) e.place ∨ ReadLater es i := by
  obtain ⟨E, hE⟩ := exists_entry c Lower G h
  obtain ⟨l, hnd, hmem, hord⟩ := exists_layout Lower h.wf h.fin.toFinset
  have hmem' : ∀ π, π ∈ l ↔ G π ≠ none := fun π => by simp [hmem]
  let es := l.map E
  have hpl : es.map (·.place) = l := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l]
    apply List.map_congr_left
    intro π hπ
    exact (hE π ((hmem' π).mp hπ)).1
  have hnd' : (es.map (·.place)).Nodup := hpl ▸ hnd
  have hlen : es.length = l.length := by simp [es]
  have hget : ∀ (i : Nat) (e : Entry), es[i]? = some e → ∃ π, l[i]? = some π ∧ e = E π := by
    intro i e he
    simp only [es, List.getElem?_map] at he
    cases hl : l[i]? with
    | none => rw [hl] at he; simp at he
    | some π => rw [hl] at he; exact ⟨π, rfl, (Option.some.inj he).symm⟩
  have hidx : ∀ π, π ∈ l → ∃ i : Nat, l[i]? = some π := fun π hπ =>
    List.mem_iff_getElem?.mp hπ
  -- the memo of the entries is the assignment
  have hM : Memo.ofEntries es = G := by
    funext π
    by_cases hπ : G π = none
    · rw [hπ]
      unfold Memo.ofEntries
      rw [Option.map_eq_none_iff, List.find?_eq_none]
      intro e he
      obtain ⟨π', hπ', rfl⟩ := List.mem_map.mp he
      have := (hE π' ((hmem' π').mp hπ')).1
      simp only [decide_eq_true_eq]
      rw [this]
      rintro rfl
      exact absurd hπ ((hmem' _).mp hπ')
    · have hin : π ∈ l := (hmem' π).mpr hπ
      have := Memo.ofEntries_of_mem hnd' (e := E π) (List.mem_map_of_mem hin)
      rw [(hE π hπ).1] at this
      rw [this, ← (hE π hπ).2.1]
  have htake : ∀ i, ((es.take i).map (·.place)).Nodup := fun i =>
    (hnd'.sublist (List.Sublist.map _ (List.take_sublist i es)))
  refine ⟨es, ⟨hnd', ?_⟩, ?_, ?_⟩
  · intro i e he
    obtain ⟨π, hπ, rfl⟩ := hget i e he
    have hGπ : G π ≠ none := (hmem' π).mp (List.mem_of_getElem? hπ)
    obtain ⟨hpl1, hG1, hS, hlow⟩ := hE π hGπ
    rw [hpl1]
    refine Step.congr hS ?_
    intro r hr
    obtain ⟨hlr, hGr⟩ := hlow r hr
    have hrl : r ∈ l := (hmem' r).mpr hGr
    obtain ⟨k, hk⟩ := hidx r hrl
    have hki : k < i := hord k i r π hk hπ hlr
    have hkes : es[k]? = some (E r) := by simp [es, hk]
    have hmk : Memo.ofEntries (es.take i) r = some (E r).outcome := by
      have hkt : (es.take i)[k]? = some (E r) := by
        rw [List.getElem?_take_of_lt hki]; exact hkes
      have hmem2 : E r ∈ es.take i := List.mem_of_getElem? hkt
      have := Memo.ofEntries_of_mem (htake i) hmem2
      rwa [(hE r hGr).1] at this
    rw [hmk, (hE r hGr).2.1]
  · intro π hπ
    rw [hM] at hπ
    have hGπ := h.swept π hπ
    exact ⟨E π, List.mem_map_of_mem ((hmem' π).mpr hGπ), (hE π hGπ).1⟩
  · intro i e he
    obtain ⟨π, hπ, rfl⟩ := hget i e he
    have hGπ : G π ≠ none := (hmem' π).mp (List.mem_of_getElem? hπ)
    rw [hM, (hE π hGπ).1]
    rcases h.tight π hGπ with hs | ⟨π'', rs'', o'', hG'', hS'', hmem''⟩
    · exact Or.inl hs
    · right
      have hG''n : G π'' ≠ none := by rw [hG'']; simp
      obtain ⟨hp1, hg1, hs1, hl1⟩ := hE π'' hG''n
      have hdet := Step.det (fun _ _ _ a b => by rw [a] at b; cases b; rfl) hS'' hs1
      have hread : π ∈ (E π'').reads := hdet.1 ▸ hmem''
      obtain ⟨hlow, -⟩ := hl1 π hread
      obtain ⟨j, hj⟩ := hidx π'' ((hmem' π'').mpr hG''n)
      have hij : i < j := hord i j π π'' hπ hj hlow
      refine ⟨j, E π, E π'', hij, he, ?_, ?_⟩
      · simp [es, hj]
      · rw [(hE π hGπ).1]; exact hread

end Lemma.Ir
