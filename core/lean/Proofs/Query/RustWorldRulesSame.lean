module

public import Proofs.Query.RustRep

/-! Part C9b of goal 5, run 11: **the transfer of exactness between records that are the same but
for the order and repeats of their lists** (`ARec.Same`). `compute` builds the record of a place by
joins in the order of its rules; the model record (`aCompute`) gathers the same sets in another
order. A record that is the same as an exact record is exact. -/

@[expose] public section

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

theorem ARep.Same.lists_iff {w : World} {π : Place} : ∀ {a b : ARep}, ARep.Same a b →
    ∀ v, (a.Lists w π v ↔ b.Lists w π v)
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
theorem ARec.Rep.of_same {w : World} {π : Place} {a b : ARec} (hS : ARec.Same a b)
    (h : ARec.Rep w π b) : ARec.Rep w π a := by
  obtain ⟨hr, he, hf, hrd, hg⟩ := hS
  have hp := hr.parts
  refine ⟨(hr.top_iff).trans h.top, fun r ha => ?_, fun f p ha => ?_, fun v hv => ?_,
    fun v hv => h.listsLike v ((hp.1 v).mp hv), fun p ha => ?_, fun j => ?_, fun v h1 h2 h3 => ?_,
    fun v hv => h.otherKind v ((hp.2.2 v).mp hv), fun t => ?_, fun σ hσ => h.families σ
      ((hf σ).mp hσ), fun ρ => ?_, ?_, fun ρ hρ => h.readsOwn ρ ((hrd ρ).mp hρ), fun x hx => ?_,
    fun σ hσ => h.familiesRead σ ((hf σ).mp hσ)⟩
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
    · rintro (ht | ⟨σ, hσ, hr'⟩)
      · exact Or.inl ((he t).mpr ht)
      · exact Or.inr ⟨σ, (hf σ).mpr hσ, hr'⟩
    · rintro (ht | ⟨σ, hσ, hr'⟩)
      · exact Or.inl ((he t).mp ht)
      · exact Or.inr ⟨σ, (hf σ).mp hσ, hr'⟩
  · rw [h.reads ρ, hg]
    exact or_congr_left (hrd ρ).symm
  · rw [hg]
    exact h.global
  · rcases h.readyCovered x hx with hx | ⟨t, ht, hf'⟩
    · exact Or.inl hx
    · exact Or.inr ⟨t, (he t).mpr ht, hf'⟩

end Lemma.Ir
