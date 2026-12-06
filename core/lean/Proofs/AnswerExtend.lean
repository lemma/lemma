module
public import Proofs.AnswerExists
public import Proofs.Bound

/-! Theorem 2, the answer exists: the extension argument.

What remains of theorem 2 after the bound is the evaluation itself: an outcome for every place that
a sweep reaches, each given by its rule from outcomes of places that are lower in a well-founded
order. This file proves that such an assignment gives the answer, without asking that the set of
its places is finite: a good answer that leaves a swept place without an entry is extended by the
places that the rule of that place reaches and that have no entry, and the length of an answer in
which every entry is swept or read by a later one is at most the bound (`answerWithinBound`), so a
longest good answer leaves no swept place without an entry. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- An assignment of outcomes to places, for the order `Lower` of what a rule reads: every place with an
outcome has it by its rule from places that are lower and have one, and every swept place has one. -/
structure WeakAssignment (c : Ctx) (Lower : Place → Place → Prop) (G : Memo) : Prop where
  wf : WellFounded Lower
  coh : ∀ π o, G π = some o →
    ∃ rs, Step c G π rs o ∧ ∀ π' ∈ rs, Lower π' π ∧ G π' ≠ none
  swept : ∀ π, Swept c G π → G π ≠ none

mutual

theorem Swept.mono {c : Ctx} {M M' : Memo} (hM : ∀ π o, M π = some o → M' π = some o)
    {π : Place} (h : Swept c M π) : Swept c M' π :=
  match h with
  | .root h => .root h
  | .list hπ hv ht he => .list (Swept.mono hM hπ) (hM _ _ hv) ht he
  | .inst hπ hv hj hD hm => .inst (Swept.mono hM hπ) (SweptValue.mono hM hv) hj hD hm

theorem SweptValue.mono {c : Ctx} {M M' : Memo} (hM : ∀ π o, M π = some o → M' π = some o)
    {v : Value} (h : SweptValue c M v) : SweptValue c M' v :=
  match h with
  | .place hπ hv => .place (Swept.mono hM hπ) (hM _ _ hv)
  | .ready h ht hr => .ready (SweptValue.mono hM h) ht hr
  | .row h hr => .row (SweptValue.mono hM h) hr

end

/-! ## Good answers -/

/-- An answer that is an assignment `G` read in order: every entry is of the kind `R` (of the answer)
or read by a later one, and the outcome of every entry is that of `G`. -/
def GoodAnsR (c : Ctx) (R : List Entry → Place → Prop) (G : Memo) (es : List Entry) : Prop :=
  IsAnswer c es ∧
  (∀ i e, es[i]? = some e → R es e.place ∨ ReadLater es i) ∧
  ∀ e ∈ es, G e.place = some e.outcome

/-- An answer that is an assignment `G` read in order: every entry is swept or read by a later one, and
the outcome of every entry is that of `G`. -/
def GoodAns (c : Ctx) (G : Memo) (es : List Entry) : Prop :=
  GoodAnsR c (fun es π => Swept c (Memo.ofEntries es) π) G es

theorem mem_of_ofEntries {es : List Entry} {π : Place} {o : Outcome}
    (h : Memo.ofEntries es π = some o) : π ∈ es.map (·.place) := by
  unfold Memo.ofEntries at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨a, ha, -⟩ := h
  have h1 := List.find?_some ha
  have h2 := List.mem_of_find?_eq_some ha
  simp only [decide_eq_true_eq] at h1
  exact h1 ▸ List.mem_map_of_mem h2

theorem ofEntries_G {G : Memo} {es : List Entry} (hn : (es.map (·.place)).Nodup)
    (hg : ∀ e ∈ es, G e.place = some e.outcome) {π : Place}
    (hπ : π ∈ es.map (·.place)) : Memo.ofEntries es π = G π := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hπ
  rw [Memo.ofEntries_of_mem hn he]
  exact (hg e he).symm

theorem G_ofEntries {G : Memo} {es : List Entry} (hn : (es.map (·.place)).Nodup)
    (hg : ∀ e ∈ es, G e.place = some e.outcome) {π : Place} {o : Outcome}
    (h : Memo.ofEntries es π = some o) : G π = some o := by
  rw [← ofEntries_G hn hg (mem_of_ofEntries h)]
  exact h

/-! ## The places that a rule reaches and that have no entry -/

/-- The places reached from a place by the reads `rd`, through places that `P` does not hold. -/
inductive NR (rd : Place → List Place) (P : Place → Prop) : Place → Place → Prop where
  | here {π : Place} : NR rd P π π
  | step {π y x : Place} (hy : y ∈ rd π) (hP : ¬ P y) (h : NR rd P y x) : NR rd P π x

theorem NR.snoc {rd : Place → List Place} {P : Place → Prop} {π x z : Place}
    (h : NR rd P π x) (hz : z ∈ rd x) (hP : ¬ P z) : NR rd P π z := by
  induction h with
  | here => exact .step hz hP .here
  | step hy hP' _ ih => exact .step hy hP' (ih hz)

theorem NR.last {rd : Place → List Place} {P : Place → Prop} {π x : Place}
    (h : NR rd P π x) (hx : x ≠ π) : ∃ y, NR rd P π y ∧ x ∈ rd y ∧ ¬ P x := by
  induction h with
  | here => exact absurd rfl hx
  | @step π y x hy hP h ih =>
    by_cases hxy : x = y
    · subst hxy
      exact ⟨π, .here, hy, hP⟩
    · obtain ⟨y', h1, h2, h3⟩ := ih hxy
      exact ⟨y', .step hy hP h1, h2, h3⟩

theorem NR.notP {rd : Place → List Place} {P : Place → Prop} {π x : Place}
    (h : NR rd P π x) (hπ : ¬ P π) : ¬ P x := by
  induction h with
  | here => exact hπ
  | step _ hP _ ih => exact ih hP

theorem NR.defined {G : Memo} {Lower : Place → Place → Prop} {rd : Place → List Place}
    {P : Place → Prop} (hrd : ∀ π, G π ≠ none → ∀ r ∈ rd π, Lower r π ∧ G r ≠ none)
    {π x : Place} (h : NR rd P π x) (hπ : G π ≠ none) : G x ≠ none := by
  induction h with
  | here => exact hπ
  | step hy _ _ ih => exact ih (hrd _ hπ _ hy).2

theorem NR.finite {G : Memo} {Lower : Place → Place → Prop} (hwf : WellFounded Lower)
    {rd : Place → List Place} {P : Place → Prop}
    (hrd : ∀ π, G π ≠ none → ∀ r ∈ rd π, Lower r π ∧ G r ≠ none) :
    ∀ π, G π ≠ none → {x | NR rd P π x}.Finite := by
  intro π
  induction π using hwf.induction with
  | _ π ih =>
    intro hπ
    have hsub : {x | NR rd P π x} ⊆
        {π} ∪ ⋃ y ∈ {y | y ∈ rd π ∧ ¬ P y}, {x | NR rd P y x} := by
      intro x hx
      cases hx with
      | here => exact Or.inl rfl
      | step hy hP h => exact Or.inr (Set.mem_biUnion (x := _) ⟨hy, hP⟩ h)
    refine Set.Finite.subset (Set.Finite.union (Set.finite_singleton π) ?_) hsub
    have hfi : {y | y ∈ rd π ∧ ¬ P y}.Finite :=
      (List.finite_toSet (rd π)).subset fun y (hy : y ∈ rd π ∧ ¬ P y) => hy.1
    refine Set.Finite.biUnion hfi ?_
    intro y hy
    obtain ⟨hl, hg⟩ := hrd π hπ y hy.1
    exact ih y hl hg

/-! ## The extension -/

/-- A good answer for the kind `R`, kept when entries are added, that leaves a place of the kind with
an outcome in `G` without an entry, is extended by the places that the rule of that place reaches and
that have no entry. -/
theorem extend_goodR {c : Ctx} {Lower : Place → Place → Prop} {G : Memo}
    {R : List Entry → Place → Prop} (hR : ∀ es new π, R es π → R (es ++ new) π)
    (h : WeakAssignment c Lower G) {es : List Entry} (hg : GoodAnsR c R G es) {π : Place}
    (hsw : R es π) (hGπ : G π ≠ none) (hno : ¬ HasEntry es π) :
    ∃ es', GoodAnsR c R G es' ∧ es.length < es'.length := by
  obtain ⟨hA, hall, hG⟩ := hg
  have hnd : (es.map (·.place)).Nodup := hA.1
  let out : Place → Outcome := fun x => (G x).getD (.val (.bool true))
  have hout : ∀ x o, G x = some o → out x = o := by
    intro x o hx; simp [out, hx]
  have key : ∀ x, ∃ rs, G x ≠ none →
      Step c G x rs (out x) ∧ ∀ r ∈ rs, Lower r x ∧ G r ≠ none := by
    intro x
    by_cases hx : G x = none
    · exact ⟨[], fun h' => absurd hx h'⟩
    · obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp hx
      obtain ⟨rs, hs, hl⟩ := h.coh x o ho
      exact ⟨rs, fun _ => ⟨by rw [hout x o ho]; exact hs, hl⟩⟩
  choose rd hrd using key
  have hrd1 : ∀ x, G x ≠ none → ∀ r ∈ rd x, Lower r x ∧ G r ≠ none := fun x hx => (hrd x hx).2
  let P : Place → Prop := HasEntry es
  have hmemP : ∀ x, P x ↔ x ∈ es.map (·.place) := by
    intro x
    constructor
    · rintro ⟨e, he, rfl⟩; exact List.mem_map_of_mem he
    · intro hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact ⟨e, he, rfl⟩
  have hmono : ∀ π' o, Memo.ofEntries es π' = some o → G π' = some o :=
    fun π' o ho => G_ofEntries hnd hG ho
  have hfin : {x | NR rd P π x}.Finite := NR.finite h.wf hrd1 π hGπ
  obtain ⟨l, hlnd, hlmem, hlord⟩ := exists_layout Lower h.wf hfin.toFinset
  have hl : ∀ x, x ∈ l ↔ NR rd P π x := fun x => by simp [hlmem]
  have hNP : ∀ x, NR rd P π x → ¬ P x := fun x hx => hx.notP hno
  have hNG : ∀ x, NR rd P π x → G x ≠ none := fun x hx => hx.defined hrd1 hGπ
  let mk : Place → Entry := fun x => ⟨x, out x, rd x⟩
  let new : List Entry := l.map mk
  let es' : List Entry := es ++ new
  have hnewpl : new.map (·.place) = l := by
    simp only [new, List.map_map]
    exact List.map_id' l
  have hpl : es'.map (·.place) = es.map (·.place) ++ l := by
    simp only [es', List.map_append, hnewpl]
  have hnd' : (es'.map (·.place)).Nodup := by
    rw [hpl, List.nodup_append]
    refine ⟨hnd, hlnd, ?_⟩
    intro a ha b hb hab
    subst hab
    exact hNP a ((hl a).mp hb) ((hmemP a).mpr ha)
  have hG' : ∀ e ∈ es', G e.place = some e.outcome := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hG e he
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      have hx' := (hl x).mp hx
      obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp (hNG x hx')
      simp only [mk]
      rw [ho, hout x o ho]
  have hpre : ∀ i r, r ∈ (es'.take i).map (·.place) → Memo.ofEntries (es'.take i) r = G r := by
    intro i r hr
    refine ofEntries_G ?_ ?_ hr
    · exact hnd'.sublist (List.Sublist.map _ (List.take_sublist i es'))
    · intro e he; exact hG' e (List.mem_of_mem_take he)
  have hmono' : ∀ π' o, Memo.ofEntries es π' = some o → Memo.ofEntries es' π' = some o := by
    intro π' o ho
    have h1 := mem_of_ofEntries ho
    have h2 : π' ∈ es'.map (·.place) := by rw [hpl]; exact List.mem_append_left _ h1
    have := ofEntries_G hnd' hG' h2
    rw [this]
    exact hmono π' o ho
  have hidx : ∀ x, x ∈ l → ∃ k, l[k]? = some x := fun x hx => List.mem_iff_getElem?.mp hx
  have hnew_get : ∀ k x, l[k]? = some x → es'[es.length + k]? = some (mk x) := by
    intro k x hk
    rw [List.getElem?_append_right (by omega)]
    simp [new, hk]
  have hes_get : ∀ (i : Nat) (e : Entry), es[i]? = some e → es'[i]? = some e := by
    intro i e he
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1]
    exact he
  refine ⟨es', ⟨⟨hnd', ?_⟩, ?_, hG'⟩, ?_⟩
  · intro i e he
    by_cases hi : i < es.length
    · rw [List.getElem?_append_left hi] at he
      have := hA.2 i e he
      rwa [show es'.take i = es.take i from List.take_append_of_le_length (le_of_lt hi)]
    · have hge : es.length ≤ i := not_lt.mp hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [List.getElem?_append_right hge] at he
      simp only [new, Nat.add_sub_cancel_left, List.getElem?_map] at he
      cases hlk : l[k]? with
      | none => rw [hlk] at he; simp at he
      | some x =>
        rw [hlk] at he
        have he' : mk x = e := Option.some.inj he
        subst he'
        have hx : NR rd P π x := (hl x).mp (List.mem_of_getElem? hlk)
        obtain ⟨hstep, hlow⟩ := hrd x (hNG x hx)
        refine Step.congr hstep ?_
        intro r hr
        obtain ⟨hlr, hGr⟩ := hlow r hr
        have htake : es'.take (es.length + k) = es ++ (l.take k).map mk := by
          rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
            ← List.map_take]
        rw [hpre _ r ?_]
        by_cases hPr : P r
        · rw [htake]
          simp only [List.map_append, List.mem_append]
          exact Or.inl ((hmemP r).mp hPr)
        · have hr' : NR rd P π r := hx.snoc hr hPr
          obtain ⟨k', hk'⟩ := hidx r ((hl r).mpr hr')
          have hk'k : k' < k := hlord k' k r x hk' hlk hlr
          rw [htake]
          simp only [List.map_append, List.mem_append]
          refine Or.inr ?_
          have : r ∈ l.take k := by
            refine List.mem_iff_getElem?.mpr ⟨k', ?_⟩
            rw [List.getElem?_take_of_lt hk'k]; exact hk'
          simp only [List.map_map]
          exact List.mem_map.mpr ⟨r, this, rfl⟩
  · intro i e he
    by_cases hi : i < es.length
    · rw [List.getElem?_append_left hi] at he
      rcases hall i e he with hs | ⟨j, e1, e2, hij, h1, h2, h3⟩
      · exact Or.inl (hR es new _ hs)
      · exact Or.inr ⟨j, e1, e2, hij, hes_get i e1 h1, hes_get j e2 h2, h3⟩
    · have hge : es.length ≤ i := not_lt.mp hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [List.getElem?_append_right hge] at he
      simp only [new, Nat.add_sub_cancel_left, List.getElem?_map] at he
      cases hlk : l[k]? with
      | none => rw [hlk] at he; simp at he
      | some x =>
        rw [hlk] at he
        have he' : mk x = e := Option.some.inj he
        subst he'
        have hx : NR rd P π x := (hl x).mp (List.mem_of_getElem? hlk)
        by_cases hxπ : x = π
        · left
          show R es' x
          rw [hxπ]
          exact hR es new π hsw
        · right
          obtain ⟨y, hy, hxy, -⟩ := hx.last hxπ
          obtain ⟨k', hk'⟩ := hidx y ((hl y).mpr hy)
          have hlow := (hrd1 y (hNG y hy) x hxy).1
          have hkk : k < k' := hlord k k' x y hlk hk' hlow
          exact ⟨es.length + k', mk x, mk y, by omega, hnew_get k x hlk, hnew_get k' y hk', hxy⟩
  · have hπl : π ∈ l := (hl π).mpr .here
    have : 0 < l.length := List.length_pos_of_mem hπl
    simp only [es', new, List.length_append, List.length_map]
    omega

/-- The memo of a list of entries is part of the memo of a longer one. -/
theorem ofEntries_append_some {es new : List Entry} {π : Place} {o : Outcome}
    (h : Memo.ofEntries es π = some o) : Memo.ofEntries (es ++ new) π = some o := by
  unfold Memo.ofEntries at h ⊢
  rw [List.find?_append]
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  simp [hx]

theorem extend_good {c : Ctx} {Lower : Place → Place → Prop} {G : Memo}
    (h : WeakAssignment c Lower G) {es : List Entry} (hg : GoodAns c G es) {π : Place}
    (hsw : Swept c (Memo.ofEntries es) π) (hno : ¬ HasEntry es π) :
    ∃ es', GoodAns c G es' ∧ es.length < es'.length :=
  extend_goodR (R := fun es π => Swept c (Memo.ofEntries es) π)
    (fun _ _ _ hs => Swept.mono (fun _ _ h' => ofEntries_append_some h') hs) h hg hsw
    (h.swept π (Swept.mono (fun _ _ ho => G_ofEntries hg.1.1 hg.2.2 ho) hsw)) hno

/-- Theorem 2, the answer exists, from an assignment of outcomes to places. -/
theorem answer_of_weak {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    {Lower : Place → Place → Prop} {G : Memo} (h : WeakAssignment c Lower G) :
    ∃ es, SweepLaw c (c.prog.bound A L.rows) es := by
  have main : ∀ k, ∀ es, GoodAns c G es → c.prog.bound A L.rows ≤ es.length + k →
      ∃ es', GoodAns c G es' ∧ ∀ π, Swept c (Memo.ofEntries es') π → HasEntry es' π := by
    intro k
    induction k with
    | zero =>
      intro es hg hk
      by_contra hcon
      have hn : ¬ ∀ π, Swept c (Memo.ofEntries es) π → HasEntry es π :=
        fun hh => hcon ⟨es, hg, hh⟩
      push Not at hn
      obtain ⟨π, hsw, hno⟩ := hn
      obtain ⟨es', hg', hlt⟩ := extend_good h hg hsw hno
      have := answerWithinBound c A L hS es' hg'.1
        (fun i e he => (hg'.2.1 i e he).imp_left swept_placedIn)
      omega
    | succ k ih =>
      intro es hg hk
      by_cases hc : ∀ π, Swept c (Memo.ofEntries es) π → HasEntry es π
      · exact ⟨es, hg, hc⟩
      · push Not at hc
        obtain ⟨π, hsw, hno⟩ := hc
        obtain ⟨es', hg', hlt⟩ := extend_good h hg hsw hno
        exact ih es' hg' (by omega)
  obtain ⟨es, hg, hc⟩ := main (c.prog.bound A L.rows) []
    ⟨⟨by simp, fun (i : Nat) e he => by simp at he⟩, fun (i : Nat) e he => by simp at he,
      fun e he => by simp at he⟩ (by simp)
  exact ⟨es, hg.1, hc, answerWithinBound c A L hS es hg.1
    (fun i e he => (hg.2.1 i e he).imp_left swept_placedIn), hg.2.1⟩

end Lemma.Ir
