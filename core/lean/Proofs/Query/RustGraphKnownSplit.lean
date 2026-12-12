module
public import Specification.Link.QueryReps
public import Proofs.KeyGraphChain
public import Proofs.QueryFinitePatternBase
public import Proofs.QueryStepFacts

/-! Part C6b of goal 5: what a builder has been given (`Built`), split into parts. The known graph
of `known_graph` (and the reach graph of `reach_graph`) is one builder that is given the chains of
the closure, the chains of the row keys and of the request from the start, and the site walks, all
from the start `0` and all to one end node. The nodes of the closure and of each walk are apart, so
the keys spelled from the start are those that one of the parts spells (`built_split`). -/

@[expose] public section

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir Lemma.Link

/-- A run of what a builder has been given. -/
abbrev BRun := Nat × List SegPat × Nat

/-- **What a builder has been given, split into parts** `B i`: each node but the start is of one
part (`reg`) or of none; a node of no part but the start is where runs end and none begins; every
run of a part begins at the start or at a node of the part and ends at a node of the part or of
none, never at the start; every run is of a part, and every run from a node of a part is of that
part. All have the ends of the whole, and the start is no end. -/
structure Split {ι : Type} (A : Built) (B : ι → Built) (reg : Nat → Option ι) : Prop where
  zero : reg 0 = none
  zero_end : 0 ∉ A.ends
  ends : ∀ i, (B i).ends = A.ends
  sub : ∀ i, ∀ r ∈ (B i).runs, r ∈ A.runs
  cover : ∀ r ∈ A.runs, ∃ i, r ∈ (B i).runs
  own : ∀ r ∈ A.runs, ∀ i, reg r.1 = some i → r ∈ (B i).runs
  src : ∀ i, ∀ r ∈ (B i).runs, r.1 = 0 ∨ reg r.1 = some i
  dst : ∀ i, ∀ r ∈ (B i).runs, r.2.2 ≠ 0 ∧ (reg r.2.2 = none ∨ reg r.2.2 = some i)

section Split

variable {ι : Type} {A : Built} {B : ι → Built} {reg : Nat → Option ι}

/-- What a part spells from a node, the whole spells. -/
theorem from_mono {A' : Built} (hr : ∀ r ∈ A'.runs, r ∈ A.runs) (he : ∀ n ∈ A'.ends, n ∈ A.ends)
    {n : Nat} {k : Key} (h : A'.From n k) : A.From n k := by
  induction h with
  | stop hn => exact .stop (he _ hn)
  | run hr' ha _ ih => exact .run (hr _ hr') ha ih

/-- No run begins at a node of no part but the start. -/
theorem no_run (h : Split A B reg) {n : Nat} (hn : reg n = none) (h0 : n ≠ 0) :
    ∀ r ∈ A.runs, r.1 ≠ n := by
  intro r hr hrn
  obtain ⟨i, hi⟩ := h.cover r hr
  rcases h.src i r hi with h1 | h1
  · exact h0 (hrn ▸ h1)
  · rw [hrn, hn] at h1; cases h1

/-- From a node of no part but the start, the whole spells only the empty key, at an end. -/
theorem from_none (h : Split A B reg) {n : Nat} (hn : reg n = none) (h0 : n ≠ 0) {k : Key}
    (hk : A.From n k) : k = [] ∧ n ∈ A.ends := by
  cases hk with
  | stop he => exact ⟨rfl, he⟩
  | run hr _ _ => exact absurd rfl (no_run h hn h0 _ hr)

/-- From a node of a part, the whole spells what the part spells. -/
theorem from_part (h : Split A B reg) {i : ι} {n : Nat} {k : Key} (hk : A.From n k) :
    reg n = some i → (B i).From n k := by
  induction hk with
  | stop he => intro _; exact .stop (by rw [h.ends]; exact he)
  | @run n m ps a k hr ha hk ih =>
    intro hn
    have hb := h.own _ hr i hn
    obtain ⟨hm0, hm⟩ := h.dst i _ hb
    refine .run hb ha ?_
    rcases hm with hm | hm
    · obtain ⟨rfl, he⟩ := from_none h hm hm0 hk
      exact .stop (by rw [h.ends]; exact he)
    · exact ih hm

/-- **The whole spells what one of its parts spells.** -/
theorem built_split (h : Split A B reg) (k : Key) : A.Spells k ↔ ∃ i, (B i).Spells k := by
  constructor
  · intro hk
    cases hk with
    | stop he => exact absurd he h.zero_end
    | @run _ m ps a k' hr ha hk' =>
      obtain ⟨i, hi⟩ := h.cover _ hr
      obtain ⟨hm0, hm⟩ := h.dst i _ hi
      refine ⟨i, .run hi ha ?_⟩
      rcases hm with hm | hm
      · obtain ⟨rfl, he⟩ := from_none h hm hm0 hk'
        exact .stop (by rw [h.ends]; exact he)
      · exact from_part h hk' hm
  · rintro ⟨i, hi⟩
    exact from_mono (h.sub i) (fun n hn => by rw [← h.ends i]; exact hn) hi

end Split

/-! ## Runs from the start to an end -/

/-- A run of the parts of a key of the world spells the keys it matches. -/
theorem forall₂_ofSegment {κ a : Key} :
    List.Forall₂ SegPat.Spells (κ.map SegPat.ofSegment) a ↔ Key.Matches κ a := by
  induction κ generalizing a with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; exact .nil
  | cons s κ ih =>
    constructor
    · intro h
      cases h with
      | cons hp ht => exact .cons ((SegPat.ofSegment_spells _ _).mp hp) (ih.mp ht)
    · intro h
      cases h with
      | cons hp ht => exact .cons ((SegPat.ofSegment_spells _ _).mpr hp) (ih.mpr ht)

/-- A run of the parts of a key with no position `0` spells exactly that key. -/
theorem spells_ofSegment {κ a : Key} (hκ : Segment.position 0 ∉ κ) :
    List.Forall₂ SegPat.Spells (κ.map SegPat.ofSegment) a ↔ a = κ := by
  rw [forall₂_ofSegment]
  constructor
  · exact Key.eq_of_matches hκ
  · rintro rfl; exact Lemma.Ir.QueryFinitePattern.finP_matches_self hκ

/-- What is given only runs from the start to nodes where nothing begins spells the parts of those
runs: from the start, a run and then nothing. -/
theorem direct_spells {A : Built} (hs : ∀ r ∈ A.runs, r.1 = 0 ∧ r.2.2 ≠ 0 ∧ r.2.2 ∈ A.ends ∧
      ∀ r' ∈ A.runs, r'.1 ≠ r.2.2) (h0 : 0 ∉ A.ends) (k : Key) :
    A.Spells k ↔ ∃ r ∈ A.runs, List.Forall₂ SegPat.Spells r.2.1 k := by
  constructor
  · intro hk
    cases hk with
    | stop he => exact absurd he h0
    | @run _ m ps a k' hr ha hk' =>
      obtain ⟨-, -, -, hno⟩ := hs _ hr
      cases hk' with
      | stop _ => exact ⟨_, hr, by simpa using ha⟩
      | run hr' _ _ => exact absurd rfl (hno _ hr')
  · rintro ⟨⟨r1, ps, m⟩, hr, ha⟩
    obtain ⟨h1, -, he, -⟩ := hs _ hr
    dsimp only at h1 he ha
    subst h1
    have := Built.From.run (A := A) hr ha (.stop he)
    rwa [List.append_nil] at this

end Lemma.Link.QueryGraphKnown
