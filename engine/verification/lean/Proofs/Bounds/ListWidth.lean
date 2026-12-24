module
public import Proofs.Bounds.ListGrowth

/-! A bound on list lengths without any hypothesis about the memo.
Read order decreases the number of available append levels strictly on
the edges which can double the length. -/

@[expose] public section

namespace Lemma.Machine

open Lemma.Ir Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank

variable {c : Ctx} {A : Annotations} {es : List Entry}

noncomputable def listLimit (c : Ctx) (A : Annotations) : Nat :=
  baseRows c * 2 ^ (appendLevels c A).card

private theorem scale {x b m n : Nat} (h : x ≤ b * 2 ^ m) (hm : m ≤ n) :
    x ≤ b * 2 ^ n :=
  h.trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by decide : 2 > 0) hm))

private theorem double {x b m n : Nat} (h : x ≤ b * 2 ^ m) (hm : m < n) :
    2 * x ≤ b * 2 ^ n := by
  apply scale (m := m + 1) _ hm
  rw [pow_succ,← Nat.mul_assoc,Nat.mul_comm 2 x]
  exact Nat.mul_le_mul_right _ h

theorem entry_list_bound (setup : Setup c A) (law : TotalLaw c es)
    (i : Nat) (e : Entry) (he : es[i]? = some e) :
    e.outcome.listLen ≤ baseRows c * 2 ^ (levelsTo c A e.place).card := by
  induction i using Nat.strong_induction_on generalizing e with
  | ind i ih =>
    have good := RKA.answer_good_w0 setup law (stepHyp setup) e (List.mem_of_getElem? he)
    have out := RKA.entries_mayOut setup law i e he
    have step := law.1.2 i e he
    cases ho : e.outcome with
    | violation => exact Nat.zero_le _
    | val v =>
      rw [listLen_val]
      cases hv : v.asList? with
      | none => exact Nat.zero_le _
      | some ts =>
        rw [ho] at out step
        have read : ∀ {ρ u xs}, ρ ∈ e.reads → Memo.ofEntries (es.take i) ρ = some (.val u) →
            u.asList? = some xs → xs.length ≤ baseRows c * 2 ^ (levelsTo c A ρ).card := by
          intro ρ u xs _ got hu
          obtain ⟨k,a,lt,ha,eqp,eqo⟩ := Memo.ofEntries_take got
          have cap := ih k lt a ha
          rw [eqp,eqo,listLen_val,hu] at cap
          exact cap
        refine step_list_limit setup good out step hv (Nat.le_mul_of_pos_right _ (by positivity)) ?_ ?_
        · intro ρ u xs hr got hu
          exact scale (read hr got hu) (Finset.card_le_card
            (levels_below (entry_read_below setup law he hr)))
        · intro a b ρ u xs happ hr got hu
          apply double (read hr got hu)
          have lt := entry_read_below setup law he hr
          generalize e.place = π at happ good lt ⊢
          obtain ⟨Φ,x⟩ := π
          cases happ
          exact append_below good lt

theorem widths (setup : Setup c A) (law : TotalLaw c es) :
    Widths es (listLimit c A) (readLimit c (listLimit c A)) := by
  apply Widths.of_lists setup law
  intro e he
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp he
  exact scale (entry_list_bound setup law i e hi) (Finset.card_le_card (Finset.filter_subset _ _))

end Lemma.Machine
