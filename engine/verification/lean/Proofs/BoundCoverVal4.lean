module
public import Proofs.Math.UnitProductType
public import Proofs.BoundCoverVal3
public import Proofs.SizeOut

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

variable {cov : Place → Prop} {mad : Instance → Prop}

/-- The key values of the rows that `parseRows` reads are among the values it reads. -/
theorem parseRows_key {P : Program} : ∀ (fuel : Nat) (vs : List Value)
    {rows : List (Instance × List Value)}, P.parseRows fuel vs = some rows →
    ∀ r ∈ rows, ∀ x ∈ r.2, x ∈ vs
  | 0, vs, rows, h, r, hr, x, hx => by
    cases vs with
    | nil => simp [Program.parseRows] at h; subst h; simp at hr
    | cons v vs => simp [Program.parseRows] at h
  | fuel + 1, vs, rows, h, r, hr, x, hx => by
    cases vs with
    | nil => simp [Program.parseRows] at h; subst h; simp at hr
    | cons v vs =>
      cases v <;> simp only [Program.parseRows] at h <;> try simp at h
      rename_i j
      obtain ⟨n, -, hn⟩ := Option.bind_eq_some_iff.mp h
      have hn' : ¬ vs.length < n := fun hlt => by simp [hlt] at hn
      simp only [hn', ↓reduceIte] at hn
      obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp hn
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_cons_of_mem _ (List.mem_of_mem_take hx)
      · exact List.mem_cons_of_mem _ (List.mem_of_mem_drop (parseRows_key fuel _ hrest r hr x hx))

theorem keyedOut_oc {c : Ctx} {Φ : Frame} {index : Bool} {vs : List Value} {o : Outcome}
    (hv : ∀ v ∈ vs, VC cov mad v) (h : keyedOut c Φ index vs = some o) : OC cov mad o := by
  unfold keyedOut at h
  obtain ⟨rows, hrows, h⟩ := Option.bind_eq_some_iff.mp h
  have hr : ∀ r ∈ rows, IC cov mad r.1 := by
    intro r hr
    have := hv _ (parseRows_inst _ _ hrows r hr)
    cases this with
    | inst h => exact h
  split at h
  · exact OC.violationOf h
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      split
      · exact VC.keyed hr fun r hr' x hx => hv _ (parseRows_key _ _ hrows r hr' x hx)
      · exact VC.bool _
    · simp only [Option.some.injEq] at h; subst h; exact VC.bool _

theorem lookupOut_oc {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (hv : ∀ v ∈ vs, VC cov mad v) (h : lookupOut c Φ vs = some o) : OC cov mad o := by
  unfold lookupOut at h
  split at h
  · rename_i rows vs'
    obtain ⟨ks, hks, h⟩ := Option.map_eq_some_iff.mp h
    split at h
    · rename_i hex
      subst h
      obtain ⟨key, hk, -⟩ := hex.choose_spec
      have := hv (.keyed rows) (by simp)
      cases this with
      | keyed hr _ => exact VC.inst (hr _ hk)
    · subst h; exact OC.raise _ _ _
  · simp at h

theorem sizeOut_oc {c : Ctx} {Φ : Frame} {m u : Nat} {oe o : Outcome}
    (h : sizeOut c Φ m u oe = some o) : OC cov mad o := by
  rcases sizeOut_cases h with rfl | ⟨r, rfl⟩
  · cases o with
    | violation => trivial
    | val v =>
      obtain ⟨q, hq, -⟩ := sizeOut_val h
      cases v <;> simp [Value.magnitude, Value.countMagnitude] at hq <;> constructor
  · exact OC.raise _ _ _

theorem unitOut_oc {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {exps : List Int}
    {dim : Dimension} {vs : List Value} {o : Outcome}
    (h : unitOut c Φ names exps dim vs = some o) : OC cov mad o := by
  unfold unitOut at h
  split at h
  · split at h
    · exact symbolicAmount_elim h (fun _ _ => OC.violation) VC.amt VC.radical
    · contradiction
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; exact VC.amt _ _
    · simp only [Option.some.injEq] at h; subst h; exact OC.raise _ _ _
  · simp at h

theorem suppliedOut_oc {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {n : ℚ} {exps : List Int}
    {dim : Dimension} {vs : List Value} {o : Outcome}
    (h : suppliedOut c Φ names n exps dim vs = some o) : OC cov mad o := by
  unfold suppliedOut at h
  split at h
  · split at h
    · exact symbolicAmount_elim h (fun _ _ => OC.violation) VC.amt VC.radical
    · contradiction
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; exact VC.amt _ _
    · simp only [Option.some.injEq] at h; subst h; exact OC.raise _ _ _
  · simp at h

end BoundProof

end Lemma.Ir
