module
public import Specification.Ir.Query
public import Proofs.Stability
public import Proofs.Explains
public import Proofs.QueryStepFacts
public import Proofs.Common

/-! Facts of the query: the requests that widen a request, the world of what
a place may yet be growing with the keys it may supply, keys with unknown positions, and the
answer of a request being a derivation in its own world. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Widening -/

theorem Ctx.evidence_eq {c c' : Ctx} (hprog : c'.prog = c.prog) (hann : c'.ann = c.ann) :
    c'.evidence = c.evidence := by
  unfold Ctx.evidence
  rw [hprog, hann]

/-- An accepted extension widens the request it extends. -/
theorem Widens.of_extends {c c' : Ctx} {A : Annotations} (hS' : Setup c' A)
    (hE : Extends c c') : Widens c c' :=
  ⟨hE, hS'.intake.legal⟩

/-- Widening is transitive. -/
theorem Widens.trans {c c' c'' : Ctx} (h : Widens c c') (h' : Widens c' c'') : Widens c c'' := by
  obtain ⟨⟨hp, hδ, ha, hreq, hnew⟩, -⟩ := h
  obtain ⟨⟨hp', hδ', ha', hreq', hnew'⟩, hk''⟩ := h'
  refine ⟨⟨hp'.trans hp, hδ'.trans hδ, ha'.trans ha, fun k v hv => hreq' k v (hreq k v hv), ?_⟩, hk''⟩
  intro k hk hk''
  by_cases hk' : c'.req k = none
  · have := hnew' k hk' hk''
    rw [Ctx.evidence_eq hp ha, hp] at this
    exact this
  · exact hnew k hk hk'

/-! ## Keys with unknown positions -/

theorem Frame.keyOf_no_zero {Φ : Frame} {l : Nat} (h : Segment.position 0 ∉ Φ.instance.path) :
    Segment.position 0 ∉ Φ.keyOf l := by
  unfold Frame.keyOf
  simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false]
  exact h

/-! ## Instances at paths -/

/-- The instance that `AInstanceAt` reaches is at its key. -/
theorem AInstanceAt.path_eq {w : World} {p : Key} {i : Instance} {rs : List Place}
    (h : AInstanceAt w p i rs) : i.path = p := by
  cases h with
  | root => rfl
  | app _ _ _ hp => exact hp
  | row _ _ _ _ _ _ hp => exact hp

/-! ## Pending -/

/-- The place a pending chain starts from may have a `present` source. -/
theorem Pending.head {w : World} {π ρ : Place} (h : Pending w π ρ) : MayBePresent w π := by
  induction h with
  | here h => exact h
  | read _ _ _ ih => exact ih

/-- A pending chain from a place that the rule of `π` may read is one from `π`, when `π` may have a
`present` source. -/
theorem Pending.cons {w : World} {π ρ τ : Place} (hπ : MayBePresent w π)
    (hr : MayRead' w π ρ) (h : Pending w ρ τ) : Pending w π τ := by
  induction h with
  | here h => exact .read (.here hπ) hr h
  | read _ hr' hp ih => exact .read ih hr' hp

/-- A pending chain is a chain of reads. -/
theorem Pending.reaches {w : World} {π ρ : Place} (h : Pending w π ρ) : Reaches w π ρ := by
  induction h with
  | here => exact .here
  | read _ hr _ ih => exact .read ih hr

/-! ## `present` and final sources -/

theorem Outcome.hasPresent_iff_not_allFinal (o : Outcome) : o.HasPresent ↔ ¬ o.AllFinal := by
  unfold Outcome.HasPresent Outcome.AllFinal
  constructor
  · rintro ⟨s, hs, hp⟩ hA
    have := hA s hs
    simp [Source.IsFinal, hp] at this
  · intro h
    push Not at h
    obtain ⟨s, hs, hf⟩ := h
    refine ⟨s, hs, ?_⟩
    by_contra hne
    exact hf (Source.isFinal_of_ne hne)

theorem Outcome.allFinal_of_not_hasPresent {o : Outcome} (h : ¬ o.HasPresent) : o.AllFinal := by
  by_contra hA
  exact h ((Outcome.hasPresent_iff_not_allFinal o).mpr hA)

/-! ## The answer is a derivation in its world (L1) -/

/-- The world in which the answer of `c` is a derivation: the requests that widen `c`, with no place
that may change. -/
noncomputable def Ctx.answerWorld (c : Ctx) : World :=
  c.wideningCh (fun _ => False)

/-- In an answer of `c` in which no place is the unknown element, every entry's outcome is one that
its place may have in a world of `c` in which no place changes, and every place it reads is one
that its rule may read. -/
theorem answer_mayOut {c : Ctx} {w : World} {es : List Entry} (hA : IsAnswer c es)
    (hc : w.ctx = c) (hch : ∀ ρ, ¬ w.Changes ρ)
    (hel : ∀ e ∈ es, ¬ e.place.IsElement) : ∀ (i : Nat) (e : Entry), es[i]? = some e →
      MayOut w e.place e.outcome ∧ ∀ ρ ∈ e.reads, MayRead' w e.place ρ := by
  subst hc
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e he
    have hmem := List.mem_of_getElem? he
    have hs : AStep w (Memo.ofEntries (es.take i)) e.place e.reads e.outcome :=
      .step (hA.2 i e he) (hel e hmem) (fun _ _ _ => hch _)
    have hr : ∀ r ∈ e.reads, ∀ o', Memo.ofEntries (es.take i) r = some o' →
        MayOut w r o' := by
      intro r _ o' hm
      obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take hm
      have := (ih k hk a hka).1
      rw [hap, hao] at this
      exact this
    exact ⟨.step hs hr, fun ρ hρ => .step hs hr hρ⟩

end Lemma.Ir
