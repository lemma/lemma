module
public import Proofs.Fails
public import Proofs.QueryPinned
public import Proofs.ProvenanceTheorem

/-! Helpers of Done (`needed` is empty exactly when the answer has no `present`
source). The theorem itself follows the answer into the world of the requests that widen the
request through the simulation, after `QuerySim`.

A `present` source of an entry is raised at a `given` with no fallback that nothing supplies and no
argument binds, or is held by a place that the entry reads (theorem 4, `provenance`): the places
from the entry to that `given` all hold it, and the answer is a derivation in the world of the
requests that widen the request (`answer_mayOut`), so the `given` is pending from the entry; its key
has no position `0` and matches itself. A place whose outcome has no `present` source is pinned
(`not_mayBePresent_total`), so nothing is pending from it. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem Cause.requirement_ne_present (op : Op) (vs : List Value) (cause : Cause) :
    cause.requirement op vs ≠ .present := by
  cases cause <;> simp [Cause.requirement]

/-- A supplied value fails no `present`. -/
theorem SuppliedFails.ne_present {c : Ctx} {M : Memo} {Φ : Frame} {d l : Nat} {Tm T : Ty}
    {rv : ReqVal} {r : Requirement} (h : SuppliedFails c M Φ d l Tm T rv r) : r ≠ .present := by
  induction h with
  | wrong => simp
  | path => simp
  | amount => exact Cause.requirement_ne_present _ _ _
  | ratio => exact Cause.requirement_ne_present _ _ _
  | rangeLo _ _ ih => exact ih
  | rangeHi _ _ ih => exact ih
  | list _ _ _ ih => exact ih

/-- A `present` source fails only at a `given` with no fallback, no argument and no supplied value. -/
theorem Fails.present {c : Ctx} {M : Memo} {e : Entry} {s : Source} (h : Fails c M e s)
    (hp : s.requirement = .present) : ∃ Φ l, e.place = ⟨Φ, .given l none⟩ ∧
      Φ.instance.argument l = none ∧ c.req (Φ.keyOf l) = none ∧ s.subject = c.subject Φ := by
  obtain ⟨hsub, hcan, hfails⟩ := h
  rcases hpl : e.place with ⟨Φ, ex⟩
  rw [hpl] at hsub hcan hfails
  rw [hp] at hcan hfails
  cases ex with
  | given l fb =>
    unfold Requirement.FailsOn at hfails
    rcases hfails with ⟨hfb, -, harg, hreq⟩ | ⟨-, rv, D, m, -, -, -, hsf⟩
    · subst hfb
      exact ⟨Φ, l, rfl, harg, hreq, hsub⟩
    · exact absurd rfl hsf.ne_present
  | prim =>
    obtain ⟨cause, op, vs, h⟩ := hcan
    exact absurd h.symm (Cause.requirement_ne_present _ _ _)
  | sum =>
    obtain ⟨cause, op, vs, h⟩ := hcan
    exact absurd h.symm (Cause.requirement_ne_present _ _ _)
  | product =>
    rcases hcan with ⟨cause, op, vs, h⟩ | h
    · exact absurd h.symm (Cause.requirement_ne_present _ _ _)
    · cases h
  | unit =>
    obtain ⟨cause, op, vs, h⟩ := hcan
    exact absurd h.symm (Cause.requirement_ne_present _ _ _)
  | sizeOf =>
    obtain ⟨v,hv⟩ := hcan
    exact absurd rfl (scaleFault_ne_present hv)
  | _ => simp [Expr.CanRaise] at hcan

/-- A `present` source of an entry of an answer of `c` in which no place is the unknown element comes
from a `given` of the answer with no fallback, no argument and no supplied value, pending from the
entry in a world of `c` in which no place changes and whose depth limit bounds the outcomes of the
answer (`answer_mayOut`), whose subject it is. -/
theorem present_pending {c : Ctx} {w : World} {es : List Entry} (hA : IsAnswer c es)
    (hc : w.ctx = c) (hch : ∀ ρ, ¬ w.Changes ρ) (hd : ∀ e ∈ es, e.outcome.DepthLE w.depthLimit)
    (hel : ∀ e ∈ es, ¬ e.place.IsElement) : ∀ (i : Nat) (e : Entry), es[i]? = some e →
      ∀ s ∈ e.outcome.sources, s.requirement = .present →
      ∃ e' ∈ es, ∃ Φ l, e'.place = ⟨Φ, .given l none⟩ ∧ Pending w e.place e'.place ∧
        Φ.instance.argument l = none ∧ c.req (Φ.keyOf l) = none ∧ s.subject = c.subject Φ := by
  have hP := provenance c es hA
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e he s hs hreq
    have hsound := answer_mayOut hA hc hch hd hel i e he
    have hmay : MayBePresent w e.place := ⟨e.outcome, hsound.1, s, hs, hreq⟩
    rcases (hP i e he).1 s hs with ⟨r, hr, o, hM, hso⟩ | hf
    · obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take hM
      subst hao
      obtain ⟨e', he', Φ, l, hpl, hpend, harg, hk', hsub⟩ := ih k hk a hka s hso hreq
      rw [hap] at hpend
      exact ⟨e', he', Φ, l, hpl, hpend.cons hmay (hsound.2 r hr), harg, hk', hsub⟩
    · obtain ⟨Φ, l, hpl, harg, hk, hsub⟩ := hf.present hreq
      exact ⟨e, List.mem_of_getElem? he, Φ, l, hpl, .here hmay, harg, hk, hsub⟩

end Lemma.Ir
