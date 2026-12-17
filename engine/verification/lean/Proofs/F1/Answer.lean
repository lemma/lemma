module
public import Proofs.TypeSound.Main5
public import Proofs.BoundCoverMain
public import Proofs.Determinism
public import Specification.Link.Steps

/-! What an answer of a planned program says of the places that a rule reads: the
values of an answer have dimensions within the bound (type soundness), and the outcome of a place
that two answers share is the same (determinism). `Proofs.Machine.TypedFacts` has the first fact
(`dimBounded_answer`); it is proven there with the machine, which these rules do not import. -/

@[expose] public section

namespace Lemma.F1

open Lemma.Ir Lemma.Link

open Classical

/-- Every value of an answer has a type of a well-formed type, whose definition is any. -/
theorem f1_entry_valty {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {es : List Entry}
    (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    ∀ (i : Nat) (e : Entry), es[i]? = some e → ∀ w, e.outcome = .val w →
      ∃ (Φ : Frame) (D : Nat) (T : Ty) (n : Nat), ValTy c.prog A Φ w T n ∧ T.WF c.prog D := by
  have hsnd : SoundIn c A (Memo.ofEntries es) := by
    have := soundIn_take infra families hS hA es.length
    rwa [List.take_length] at this
  have hfr := framed_all' hS hA hall
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro e he w hw
  have hmem : e ∈ es := List.mem_of_getElem? he
  rcases hfr e hmem with ⟨d, Γ, a, ns, hF, hocc, T, hT⟩ | ⟨m, u, j, hp, hj, -⟩
  · have hv := hsnd _ _ (Memo.ofEntries_of_mem hA.1 hmem) d Γ a ns T hF hocc hT
    rw [hw] at hv
    refine ⟨e.place.frame, Γ.definition, T, a.length, hv, ?_⟩
    refine infra.typedWF c A L Γ _ T hS ?_ hT
    cases hF with
    | mk hw' => exact hw'
  · have hstep := hA.2 i e he
    rw [hp] at hstep
    generalize e.reads = rs at hstep
    generalize hoe : e.outcome = o at hstep
    rw [hoe] at hw
    subst hw
    cases hstep with
    | sizeOf hΦ hD hsz h ho =>
      rename_i oe
      obtain ⟨k, hk, e', hk', hpl, hout⟩ := BoundProof.ofEntries_take h
      obtain ⟨_, _, _, eq⟩ := sizeOut_val ho
      exact ih k hk e' hk' _ (hout.trans eq)

theorem dimBounded_of_elem {P : Program} {D : Nat} {T : Elem} {w : Value}
    (ho : w.OfElem T) (hw : T.WF P D) : w.DimBounded := by
  have bound {d : Dimension} (wf : Meas.WF P (.dimension d)) :
      ∀ k, (d k).natAbs ≤ 2 ^ 40 := by
    intro k
    by_cases hk : k ∈ d.support
    · have h1 := (wf.2 k hk).2.1
      have h2 := (wf.2 k hk).2.2
      omega
    · have : d k = 0 := by simpa using hk
      simp [this]
  cases w with
  | amt q m =>
    cases m with
    | ratio => trivial
    | dimension d =>
      cases T <;> simp only [Value.OfElem] at ho
      obtain ⟨rfl,-⟩ := ho
      exact bound hw
  | radical x d =>
    cases T <;> try contradiction
    case number =>
      obtain ⟨rfl,-⟩ := ho
      simp [Value.DimBounded]
    case measure m =>
      cases m with
      | ratio => contradiction
      | dimension e =>
        obtain ⟨rfl,-⟩ := ho
        exact bound hw
  | _ => trivial

theorem f1_dimBounded_of_valty {P : Program} {A : Annotations} {Φ : Frame} {w : Value} {D : Nat}
    {T : Ty} {n : Nat} (h : ValTy P A Φ w T n) (hw : T.WF P D) : w.DimBounded := by
  cases h with
  | scalar ho => exact dimBounded_of_elem (P := P) (D := D) ho hw
  | _ => trivial

/-- `hDB` for an answer of a planned program: the amounts of its values have dimensions within
the bound. -/
theorem f1_dimBounded_answer {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    {es : List Entry} (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    ∀ e ∈ es, e.outcome.DimBounded := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  cases ho : es[i].outcome with
  | violation S h => trivial
  | val w =>
    obtain ⟨Φ, D, T, n, hv, hw⟩ := f1_entry_valty hS hA hall i es[i] (List.getElem?_eq_getElem hi) w ho
    exact f1_dimBounded_of_valty hv hw


theorem ofEntries_mem {es : List Entry} {r : Place} {o : Outcome}
    (h : Memo.ofEntries es r = some o) : ∃ e ∈ es, e.place = r ∧ e.outcome = o := by
  unfold Memo.ofEntries at h
  cases hf : es.find? (fun e => decide (e.place = r)) with
  | none => simp [hf] at h
  | some e =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    exact ⟨e, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, h⟩

/-- Two answers give a place that both have the same outcome. -/
theorem outcome_agree {c : Ctx} (hdet : Determinism c) {es es' : List Entry} (hA : IsAnswer c es)
    (hA' : IsAnswer c es') {r : Place} {o o' : Outcome} (h : Memo.ofEntries es r = some o)
    (h' : Memo.ofEntries es' r = some o') : o = o' := by
  obtain ⟨e, he, hp, rfl⟩ := ofEntries_mem h
  obtain ⟨e', he', hp', rfl⟩ := ofEntries_mem h'
  exact (hdet es es' hA hA' e he e' he' (hp.trans hp'.symm)).1

/-- What an answer and the first `i` entries of another read from places they share is the same. -/
theorem gets_agree {c : Ctx} (hdet : Determinism c) {es E : List Entry} {i : Nat}
    (hA : IsAnswer c es) (hE : IsAnswer c E) :
    ∀ {ps : List Place} {os os' : List Outcome}, Gets (Memo.ofEntries es) ps os' →
      Gets (Memo.ofEntries (E.take i)) ps os → os' = os
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h1 r1, .cons h2 r2 => by
    obtain ⟨e1, he1, hp1, rfl⟩ := ofEntries_mem h1
    obtain ⟨e2, he2, hp2, rfl⟩ := ofEntries_mem h2
    have := (hdet es E hA hE e1 he1 e2 (List.mem_of_mem_take he2) (hp1.trans hp2.symm)).1
    rw [this, gets_agree hdet hA hE r1 r2]

/-- What the first `i` entries of an answer whose entries are bounded read is bounded. -/
theorem gets_bounded {E : List Entry} {i : Nat} (hb : ∀ e ∈ E, e.outcome.DimBounded) :
    ∀ {ps : List Place} {os : List Outcome}, Gets (Memo.ofEntries (E.take i)) ps os →
      ∀ o ∈ os, o.DimBounded
  | _, _, .nil => by simp
  | _, _, .cons h r => by
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · obtain ⟨e, he, _, rfl⟩ := ofEntries_mem h
      exact hb e (List.mem_of_mem_take he)
    · exact gets_bounded hb r o ho

end Lemma.F1
