module

public import Proofs.Query.RustRecord
public import Proofs.QueryRecordElems

/-! **Records that are the same but for the order and repeats of their lists** (`ARec.Same`).
`compute` builds the record of a place by joins in the order of its rules; the model record
(`aCompute`) gathers the same sets in another order. A record that is the same as an exact record is
exact (`ARec.Rep.of_same`), and the rules of the rep keep reps that are the same. -/

@[expose] public section

open Classical

namespace Lemma.Ir

/-- Two reps that are the same have parts with the same values. -/
theorem ARep.Same.parts : ∀ {a b : ARep}, ARep.Same a b → AParts.Same a.parts b.parts
  | .top _, .top _, h => h
  | .single _, .single _, _ => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | .plain _ _, .plain _ _, h => h.2
  | .top _, .single _, h | .top _, .plain _ _, h | .single _, .top _, h
  | .single _, .plain _ _, h | .plain _ _, .top _, h | .plain _ _, .single _, h => h.elim

theorem ARep.Same.symm' : ∀ {a b : ARep}, ARep.Same a b → ARep.Same b a
  | .top _, .top _, h => ⟨fun v => (h.1 v).symm, fun j => (h.2.1 j).symm, fun v => (h.2.2 v).symm⟩
  | .single _, .single _, h => h.symm
  | .plain _ _, .plain _ _, h =>
    ⟨h.1.symm, fun v => (h.2.1 v).symm, fun j => (h.2.2.1 j).symm, fun v => (h.2.2.2 v).symm⟩
  | .top _, .single _, h | .top _, .plain _ _, h | .single _, .top _, h
  | .single _, .plain _ _, h | .plain _ _, .top _, h | .plain _ _, .single _, h => h.elim

theorem ARep.Same.top_iff : ∀ {a b : ARep}, ARep.Same a b →
    ((∃ p, a = .top p) ↔ (∃ p, b = .top p))
  | .top _, .top _, _ => ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  | .single _, .single _, _ => by simp
  | .plain _ _, .plain _ _, _ => by simp
  | .top _, .single _, h | .top _, .plain _ _, h | .single _, .top _, h
  | .single _, .plain _ _, h | .plain _ _, .top _, h | .plain _ _, .single _, h => h.elim

theorem ARep.Same.lists_iff {w : Late.World} {π : Place} : ∀ {a b : ARep}, ARep.Same a b →
    ∀ v, (Late.ARep.Lists w π a v ↔ Late.ARep.Lists w π b v)
  | .top _, .top _, _, _ => Iff.rfl
  | .single _, .single _, _, _ => Iff.rfl
  | .plain _ _, .plain _ _, h, v => h.2.1 v
  | .top _, .single _, h, _ | .top _, .plain _ _, h, _ | .single _, .top _, h, _
  | .single _, .plain _ _, h, _ | .plain _ _, .top _, h, _ | .plain _ _, .single _, h, _ => h.elim

theorem ARep.Same.single_eq {r : Value} : ∀ {b : ARep}, ARep.Same (.single r) b → b = .single r
  | .single _, h => by rw [show _ = _ from h]
  | .top _, h | .plain _ _, h => h.elim

theorem ARep.Same.plain_eq {f : Bool} {p : AParts} : ∀ {b : ARep}, ARep.Same (.plain f p) b →
    ∃ q, b = .plain f q ∧ AParts.Same p q
  | .plain _ _, h => by obtain ⟨rfl, hq⟩ := h; exact ⟨_, rfl, hq⟩
  | .top _, h | .single _, h => h.elim

theorem ARep.Same.top_eq {p : AParts} : ∀ {b : ARep}, ARep.Same (.top p) b →
    ∃ q, b = .top q ∧ AParts.Same p q
  | .top _, h => ⟨_, rfl, h⟩
  | .plain _ _, h | .single _, h => h.elim

/-- **A record that is the same as an exact record is exact.** -/
theorem ARec.Rep.of_same {w : Late.World} {π : Place} {a b : ARec} (hS : ARec.Same a b)
    (h : Late.ARec.Rep w π b) : Late.ARec.Rep w π a := by
  obtain ⟨hr, he, hf, hrd, hg⟩ := hS
  have hp := hr.parts
  refine ⟨(hr.top_iff).trans h.top, fun r ha => ?_, fun f p ha => ?_, fun v hv => ?_,
    fun v hv => h.listsLike v ((hp.1 v).mp hv), fun p ha => ?_, fun j => ?_, fun v h1 h2 h3 => ?_,
    fun v hv => h.otherKind v ((hp.2.2 v).mp hv), fun t => ?_, fun hc σ hσ => h.families hc σ
      ((hf σ).mp hσ), fun ρ => ?_, ?_, fun ρ hρ => h.readsOwn ρ ((hrd ρ).mp hρ), fun hc x hx => ?_,
    fun hc σ hσ => h.familiesRead hc σ ((hf σ).mp hσ)⟩
  · rw [ha] at hr
    have hb := hr.single_eq
    exact h.single r hb
  · rw [ha] at hr
    obtain ⟨q, hb, -⟩ := hr.plain_eq
    exact h.plain f q hb
  · rw [h.lists v hv]
    exact (hr.lists_iff v).symm
  · rw [ha] at hr
    obtain ⟨q, hb, hpq⟩ := hr.top_eq
    have hq := h.topLists q hb
    cases hl : p.lists with
    | nil => rfl
    | cons v _ =>
      have := (hpq.1 v).mp (by rw [hl]; exact List.mem_cons_self ..)
      simp only [hq] at this
      cases this
  · rw [h.insts j]
    exact (hp.2.1 j).symm
  · rw [h.other v h1 h2 h3]
    exact (hp.2.2 v).symm
  · rw [h.elems t]
    constructor
    · rintro (ht | ⟨hc, σ, hσ, hr'⟩)
      · exact Or.inl ((he t).mpr ht)
      · exact Or.inr ⟨hc, σ, (hf σ).mpr hσ, hr'⟩
    · rintro (ht | ⟨hc, σ, hσ, hr'⟩)
      · exact Or.inl ((he t).mp ht)
      · exact Or.inr ⟨hc, σ, (hf σ).mp hσ, hr'⟩
  · rw [h.reads ρ, hg]
    exact or_congr_left (hrd ρ).symm
  · rw [hg]
    exact h.global
  · rcases h.readyCovered hc x hx with hx | ⟨t, ht, hf'⟩
    · exact Or.inl hx
    · exact Or.inr ⟨t, (he t).mpr ht, hf'⟩

theorem AParts.Same.symm' {p q : AParts} (h : AParts.Same p q) : AParts.Same q p :=
  ⟨fun v => (h.1 v).symm, fun j => (h.2.1 j).symm, fun v => (h.2.2 v).symm⟩

theorem AParts.Same.trans' {p q r : AParts} (h : AParts.Same p q) (h' : AParts.Same q r) :
    AParts.Same p r :=
  ⟨fun v => (h.1 v).trans (h'.1 v), fun j => (h.2.1 j).trans (h'.2.1 j),
    fun v => (h.2.2 v).trans (h'.2.2 v)⟩

theorem AParts.Same.join' {p p' q q' : AParts} (h1 : AParts.Same p p') (h2 : AParts.Same q q') :
    AParts.Same (p.join q) (p'.join q') :=
  ⟨fun v => by simp only [AParts.join, List.mem_append, h1.1 v, h2.1 v],
    fun j => by simp only [AParts.join, List.mem_append, h1.2.1 j, h2.2.1 j],
    fun v => by simp only [AParts.join, List.mem_append, h1.2.2 v, h2.2.2 v]⟩

theorem ARep.Same.trans' : ∀ {A B C : ARep}, ARep.Same A B → ARep.Same B C → ARep.Same A C
  | .top _, .top _, .top _, h, h' => AParts.Same.trans' h h'
  | .single _, .single _, .single _, h, h' => h.trans h'
  | .plain _ _, .plain _ _, .plain _ _, h, h' => ⟨h.1.trans h'.1, AParts.Same.trans' h.2 h'.2⟩

/-- The join keeps reps that are the same. -/
theorem ARep.Same.join' (eqv : Value → Value → Bool) :
    ∀ {A A' B B' : ARep}, ARep.Same A A' → ARep.Same B B' →
      ARep.Same (ARep.join eqv A B) (ARep.join eqv A' B')
  | .top _, .top _, .top _, .top _, h1, h2 => (AParts.Same.join' h1 h2).atTop
  | .top _, .top _, .single _, .single _, h1, _ => h1.atTop
  | .single _, .single _, .top _, .top _, _, h2 => h2.atTop
  | .top _, .top _, .plain _ _, .plain _ _, h1, h2 => (AParts.Same.join' h1 h2.2).atTop
  | .plain _ _, .plain _ _, .top _, .top _, h1, h2 => (AParts.Same.join' h1.2 h2).atTop
  | .single r, .single r', .single s, .single s', h1, h2 => by
    cases h1; cases h2
    exact ARep.Same.refl _
  | .single r, .single r', .plain f q, .plain f' q', h1, h2 => by
    cases h1; obtain ⟨rfl, hq⟩ := h2
    simp only [ARep.join, hq.isEmpty]
    split
    · exact rfl
    · exact hq.atTop
  | .plain f p, .plain f' p', .single s, .single s', h1, h2 => by
    cases h2; obtain ⟨rfl, hp⟩ := h1
    simp only [ARep.join, hp.isEmpty]
    split
    · exact rfl
    · exact hp.atTop
  | .plain f p, .plain f' p', .plain g q, .plain g' q', h1, h2 => by
    obtain ⟨rfl, hp⟩ := h1
    obtain ⟨rfl, hq⟩ := h2
    exact ⟨rfl, AParts.Same.join' hp hq⟩

end Lemma.Ir

namespace Lemma.Link.QueryTable

open Lemma.Ir Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {w : Late.World}

/-! ## What forcing the elements gives -/


theorem joinForced_snoc (R : Place → ARec) (ts : List Thunk) (t : Thunk) (A : ARep) :
    joinForced R (ts ++ [t]) A = ARep.join eqvV (joinForced R ts A) (forceRep R t) := by
  simp [joinForced, List.foldl_append]

theorem pendingPlaces_snoc (ts : List Thunk) (t : Thunk) :
    pendingPlaces (ts ++ [t]) = pendingPlaces ts ++ (pendingPlace t).toList := by
  cases t <;> simp [pendingPlaces, pendingPlace]

theorem joinForced_same (R : Place → ARec) (ts : List Thunk) {A B : ARep} (h : ARep.Same A B) :
    ARep.Same (joinForced R ts A) (joinForced R ts B) := by
  induction ts generalizing A B with
  | nil => exact h
  | cons t ts ih => exact ih (ARep.Same.join' _ h (ARep.Same.refl _))

/-! ## The rep of a rule by its argument -/

theorem givenRep_same {π : Place} {A B : ARep} (h : ARep.Same A B) :
    ARep.Same (givenRep w π A) (givenRep w π B) := by
  unfold givenRep
  split
  · exact ARep.Same.join' _ h (ARep.Same.refl _)
  · exact h

theorem elementRep_same (R E : Place → ARec) (π : Place) {A B : ARep} (h : ARep.Same A B) :
    ARep.Same (elementRep R E π A) (elementRep R E π B) := by
  have h1 : ARep.Same (if π.IsElement then ARep.join eqvV A topR else A)
      (if π.IsElement then ARep.join eqvV B topR else B) := by
    split
    · exact ARep.Same.join' _ h (ARep.Same.refl _)
    · exact h
  unfold elementRep
  split
  · exact joinForced_same E _ h1
  · exact h1

theorem pickRep_same (R E : Place → ARec) (π : Place) {A B : ARep} (h : ARep.Same A B) :
    ARep.Same (pickRep R E π A) (pickRep R E π B) := by
  unfold pickRep
  split
  · split
    · exact joinForced_same E _ (ARep.Same.join' _ h (ARep.Same.refl _))
    · exact h
  · exact h

theorem bodyRep_same (R : Place → ARec) (π : Place) {A B : ARep} (h : ARep.Same A B) :
    ARep.Same (bodyRep R π A) (bodyRep R π B) := by
  unfold bodyRep
  split
  · split
    · refine ARep.Same.join' _ ?_ (ARep.Same.refl _)
      split
      · exact ARep.Same.join' _ h (ARep.Same.refl _)
      · exact h
    · exact h
  · exact h

theorem listsOf_same : ∀ {A B : ARep}, ARep.Same A B → ∀ v, v ∈ listsOf A ↔ v ∈ listsOf B
  | .top _, .top _, _, _ => by simp [listsOf]
  | .single _, .single _, _, _ => by simp [listsOf]
  | .plain _ _, .plain _ _, h, v => h.2.1 v
  | .top _, .single _, h, _ | .top _, .plain _ _, h, _ | .single _, .top _, h, _
  | .single _, .plain _ _, h, _ | .plain _ _, .top _, h, _ | .plain _ _, .single _, h, _ => h.elim

theorem elemsOfVals_same {A B : ARep} (h : ARep.Same A B) (t : Thunk) :
    t ∈ elemsOfVals (listsOf A) ↔ t ∈ elemsOfVals (listsOf B) := by
  simp only [mem_elemsOfVals, listsOf_same h]

theorem isTop_eq_true_iff {A : ARep} : A.isTop = true ↔ ∃ P, A = .top P := by
  cases A <;> simp [ARep.isTop]

end Lemma.Link.QueryTable
