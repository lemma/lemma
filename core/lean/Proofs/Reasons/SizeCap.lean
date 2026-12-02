module
public import Proofs.Reasons.SizeAre

/-! The room of the vector of reports: a report is pushed only where the vector has room for it, and
the vector has room for every report of the kind at the spot (`Reports.count`). -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Lemma.Link

open Lemma.Ir

/-- Of a vector of `base` reports, no list of distinct reasons of `Q` is longer than what it has
room for. -/
def Cap (base : Nat) (Q : Reason → Prop) : Prop :=
  ∀ cs : List Reason, cs.Nodup → (∀ c ∈ cs, Q c) → base + cs.length ≤ Usize.max

theorem Cap.mono {base : Nat} {Q Q' : Reason → Prop} (h : Cap base Q) (hs : ∀ c, Q' c → Q c) :
    Cap base Q' := fun cs hn hq => h cs hn (fun c hc => hs c (hq c hc))

theorem Cap.lt {base : Nat} {Q : Reason → Prop} (h : Cap base Q) {c : Reason} (hc : Q c) :
    base < Usize.max := by
  have := h [c] (List.nodup_singleton c) (by simpa using hc)
  simp at this
  omega

/-- The reasons that a list of reports stands for, one report for each. -/
theorem ReasonsAre.toList {kr : plan.reports.Rejection} {new : List plan.reports.Report}
    {Q : Reason → Prop} (h : ReasonsAre kr new Q) :
    ∃ cs : List Reason, cs.Nodup ∧ (∀ c ∈ cs, Q c) ∧ cs.length = new.length := by
  classical
  obtain ⟨h1, -, h3⟩ := h
  let g : plan.reports.Report → Reason := fun r =>
    if hr : ∃ c, Q c ∧ ReasonRep r.reason c then hr.choose else .cycle
  have hg : ∀ r ∈ new, Q (g r) ∧ ReasonRep r.reason (g r) := by
    intro r hr
    have hex : ∃ c, Q c ∧ ReasonRep r.reason c := by
      obtain ⟨-, -, -, c, hc, hrep⟩ := h1 r hr
      exact ⟨c, hc, hrep⟩
    simp only [g, hex, ↓reduceDIte]
    exact hex.choose_spec
  refine ⟨new.map g, ?_, ?_, by simp⟩
  · have hpw : new.Pairwise (fun r r' => g r ≠ g r') :=
      List.Pairwise.imp_of_mem (fun {r r'} hr hr' hrr' heq =>
        hrr' (g r) (hg r hr).2 (heq ▸ (hg r' hr').2)) h3
    exact List.Pairwise.map g (fun a b h => h) hpw
  · intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    exact (hg r hr).1

/-- After some reports are pushed, the vector has room for the other reasons of `Q`. -/
theorem Cap.after {base : Nat} {Q Q₁ : Reason → Prop} {kr : plan.reports.Rejection}
    {new : List plan.reports.Report} (h : Cap base Q) (hn : ReasonsAre kr new Q₁)
    (hs : ∀ c, Q₁ c → Q c) : Cap (base + new.length) (fun c => Q c ∧ ¬ Q₁ c) := by
  obtain ⟨cs₁, hnd, hq, hlen⟩ := hn.toList
  intro cs hcs hqs
  have hdisj : ∀ c ∈ cs₁, c ∉ cs := fun c hc hc' => (hqs c hc').2 (hq c hc)
  have := h (cs₁ ++ cs) (List.nodup_append.mpr ⟨hnd, hcs, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩)
    (fun c hc => by
      rcases List.mem_append.mp hc with h | h
      · exact hs c (hq c h)
      · exact (hqs c h).1)
  simp only [List.length_append] at this
  omega

/-- A report is pushed where the vector has room for it. -/
theorem Cap.push_lt {base : Nat} {Q Q₁ : Reason → Prop} {kr : plan.reports.Rejection}
    {new : List plan.reports.Report} (h : Cap base Q) (hn : ReasonsAre kr new Q₁)
    (hs : ∀ c, Q₁ c → Q c) {c : Reason} (hc : Q c) (hnot : ¬ Q₁ c) :
    base + new.length < Usize.max :=
  (h.after hn hs).lt ⟨hc, hnot⟩

end Lemma.Link
