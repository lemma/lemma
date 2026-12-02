module
public import Specification.Link.ReasonsLengths
public import Proofs.Reasons.LengthsPush

/-! The reports that `lengths_reports` appends stand for exactly the reports of `Reports` of the
kind `lengths` at the spot. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir

namespace Lemma.Link

open Classical

theorem lr_forall₂_mem_right {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) : ∀ b ∈ l2, ∃ a ∈ l1, R a b := by
  induction h with
  | nil => intro b hb; simp at hb
  | cons hr _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, hra⟩ := ih b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hra⟩

theorem lr_forall₂_mem_left {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) : ∀ a ∈ l1, ∃ b ∈ l2, R a b := by
  induction h with
  | nil => intro a ha; simp at ha
  | cons hr _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, hrb⟩ := ih a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hrb⟩

theorem pairwise_of_forall₂ {α β : Type} {R : α → β → Prop} {S : β → β → Prop} {T : α → α → Prop}
    (hST : ∀ a b a' b', R a a' → R b b' → S a' b' → T a b) {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) (hp : l2.Pairwise S) : l1.Pairwise T := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons hr hrest ih =>
    rename_i a a' l1' l2'
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨fun b hb => ?_, ih hp.2⟩
    obtain ⟨b', hb', hrb⟩ := lr_forall₂_mem_left hrest b hb
    exact hST a b a' b' hr hrb (hp.1 b' hb')

/-- The report of the total of a member at the spot. -/
def totalReport (spot : plan.reports.Spot) : plan.reports.Report :=
  { spot, rejection := .Lengths, reason := .Total, secondary := false }

theorem reasonRep_length {v : alloc.vec.Vec Usize} {c : Reason}
    (h : ReasonRep (.Length v) c) : ∃ ns, c = .length ns ∧ IndexPathRep v ns := by
  cases c <;> simp only [ReasonRep] at h
  exact ⟨_, rfl, h⟩

theorem reasonRep_total {c : Reason} (h : ReasonRep .Total c) : c = .total := by
  cases c <;> simp only [ReasonRep] at h
  rfl

theorem lengths_assemble (P : Program) (A : Annotations) (L : Limits) (spot : plan.reports.Spot)
    (x : Spot) (hS : SpotRep spot x) (Fcond Scond : List Nat → Prop) (tcond : Prop)
    (hQ : ∀ y : Report, (y ∈ Reports P A L ∧ y.kind = .lengths ∧ y.spot = x) ↔
      (y.kind = .lengths ∧ y.spot = x ∧
        ((∃ ns, y.reason = .length ns ∧ Fcond ns ∧ (y.secondary = true ↔ Scond ns)) ∨
          (y.reason = .total ∧ tcond ∧ y.secondary = false))))
    (Fs : List (List Nat × Bool)) (hnd : (Fs.map (·.1)).Nodup)
    (hF : ∀ ns, (∃ b, (ns, b) ∈ Fs) ↔ Fcond ns)
    (hT : ∀ ns, (ns, true) ∈ Fs ↔ Fcond ns ∧ Scond ns)
    (newF : List plan.reports.Report) (hnewF : List.Forall₂ (LenReport spot) newF Fs)
    (tot : Bool) (htot : tot = true ↔ tcond) :
    (∀ r ∈ newF ++ (if tot = true then [totalReport spot] else []),
        ∃ y ∈ Reports P A L, y.kind = .lengths ∧ y.spot = x ∧ ReportRep r y) ∧
      (∀ y ∈ Reports P A L, y.kind = .lengths → y.spot = x →
        ∃ r ∈ newF ++ (if tot = true then [totalReport spot] else []), ReportRep r y) ∧
      (newF ++ (if tot = true then [totalReport spot] else [])).Pairwise
        (fun r r' => ∀ y, ReportRep r y → ¬ ReportRep r' y) := by
  have hbool : ∀ ns b, (ns, b) ∈ Fs → (b = true ↔ Scond ns) := by
    intro ns b hb
    have hFc : Fcond ns := (hF ns).mp ⟨b, hb⟩
    constructor
    · rintro rfl; exact ((hT ns).mp hb).2
    · intro hs
      have h2 : (ns, true) ∈ Fs := (hT ns).mpr ⟨hFc, hs⟩
      have := List.inj_on_of_nodup_map (f := fun p : List Nat × Bool => p.1) hnd hb h2 rfl
      exact (Prod.mk.inj this).2
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨f, hf, hrel⟩ := lr_forall₂_mem_left hnewF r hr
      obtain ⟨hr1, hr2, ⟨v, hv, hip⟩, hr4⟩ := hrel
      have hmem : (⟨x, .lengths, .length f.1, f.2⟩ : Report) ∈ Reports P A L ∧
          (⟨x, .lengths, .length f.1, f.2⟩ : Report).kind = .lengths ∧
          (⟨x, .lengths, .length f.1, f.2⟩ : Report).spot = x :=
        (hQ _).mpr ⟨rfl, rfl, Or.inl ⟨f.1, rfl, (hF f.1).mp ⟨f.2, hf⟩, hbool f.1 f.2 hf⟩⟩
      refine ⟨_, hmem.1, rfl, rfl, ?_, ?_, ?_, hr4⟩
      · rw [hr1]; exact hS
      · rw [hr2]; rfl
      · show ReasonRep r.reason (.length f.1)
        rw [hv]; exact hip
    · by_cases ht : tot = true
      · simp only [ht, ↓reduceIte, List.mem_singleton] at hr
        subst hr
        have hmem : (⟨x, .lengths, .total, false⟩ : Report) ∈ Reports P A L ∧
            (⟨x, .lengths, .total, false⟩ : Report).kind = .lengths ∧
            (⟨x, .lengths, .total, false⟩ : Report).spot = x :=
          (hQ _).mpr ⟨rfl, rfl, Or.inr ⟨rfl, htot.mp ht, rfl⟩⟩
        exact ⟨_, hmem.1, rfl, rfl, hS, rfl, trivial, rfl⟩
      · simp [ht] at hr
  · intro y hy hk hs
    obtain ⟨-, -, h | h⟩ := (hQ y).mp ⟨hy, hk, hs⟩
    · obtain ⟨ns, hr, hFc, hsec⟩ := h
      obtain ⟨b, hb⟩ := (hF ns).mpr hFc
      obtain ⟨r, hrm, hrel⟩ := lr_forall₂_mem_right hnewF (ns, b) hb
      obtain ⟨hr1, hr2, ⟨v, hv, hip⟩, hr4⟩ := hrel
      refine ⟨r, List.mem_append_left _ hrm, ?_, ?_, ?_, ?_⟩
      · rw [hr1, hs]; exact hS
      · rw [hr2, hk]; rfl
      · rw [hv, hr]; exact hip
      · rw [hr4]
        exact Bool.eq_iff_iff.mpr ((hbool ns b hb).trans hsec.symm)
    · obtain ⟨hr, htc, hsec⟩ := h
      have ht : tot = true := htot.mpr htc
      refine ⟨totalReport spot, List.mem_append_right _ (by simp [ht]), ?_, ?_, ?_, ?_⟩
      · rw [hs]; exact hS
      · rw [hk]; rfl
      · rw [hr]; trivial
      · rw [hsec]; rfl
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · refine pairwise_of_forall₂ (R := LenReport spot) (S := fun f g : List Nat × Bool => f.1 ≠ g.1)
        ?_ hnewF (List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hnd) |>.imp fun h => h)
      intro a b f g ha hb hfg y hya hyb
      obtain ⟨-, -, ⟨va, hva, hipa⟩, -⟩ := ha
      obtain ⟨-, -, ⟨vb, hvb, hipb⟩, -⟩ := hb
      obtain ⟨na, hna, hia⟩ := reasonRep_length (hva ▸ hya.2.2.1)
      obtain ⟨nb, hnb, hib⟩ := reasonRep_length (hvb ▸ hyb.2.2.1)
      rw [hna] at hnb
      have h1 := IndexPathRep.unique hia hipa
      have h2 := IndexPathRep.unique hib hipb
      have : na = nb := by injection hnb
      exact hfg (by rw [← h1, ← h2, this])
    · by_cases ht : tot = true
      · simp [ht]
      · simp [ht]
    · intro a ha b hb y hya hyb
      by_cases ht : tot = true
      · simp only [ht, ↓reduceIte, List.mem_singleton] at hb
        subst hb
        obtain ⟨f, hf, ⟨-, -, ⟨va, hva, hipa⟩, -⟩⟩ := lr_forall₂_mem_left hnewF a ha
        obtain ⟨na, hna, -⟩ := reasonRep_length (hva ▸ hya.2.2.1)
        have := reasonRep_total hyb.2.2.1
        rw [hna] at this
        exact absurd this (by simp)
      · simp [ht] at hb

end Lemma.Link
