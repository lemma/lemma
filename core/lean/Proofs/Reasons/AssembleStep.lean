module
public import Specification.Link.Plan

/-! The assembly of `plan::reports` from the reasons of the kinds: what the reports found so far are
(`Found`), what a kind step at a spot gives (`KindStep`), and that a kind step keeps `Found`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

/-- The reports found so far stand for a list without repeats, which is exactly the reports of
`Reports P A L` that `Done` holds of. -/
def Found (P : Program) (A : Annotations) (L : Limits) (Done : Report → Prop)
    (out : alloc.vec.Vec plan.reports.Report) : Prop :=
  ∃ xs : List Report, List.Forall₂ ReportRep out.val xs ∧ xs.Nodup ∧
    ∀ x, x ∈ xs ↔ x ∈ Reports P A L ∧ Done x

/-- A function of a kind ended and appended exactly the reports of `Reports P A L` of the kind at the
spot, each once. -/
def KindStep (P : Program) (A : Annotations) (L : Limits) (s : Spot) (k : Rejection)
    (out : alloc.vec.Vec plan.reports.Report)
    (f : Result (alloc.vec.Vec plan.reports.Report)) : Prop :=
  ∃ out' new, f = ok out' ∧ out'.val = out.val ++ new ∧
    (∀ r ∈ new, ∃ x ∈ Reports P A L, x.spot = s ∧ x.kind = k ∧ ReportRep r x) ∧
    (∀ x ∈ Reports P A L, x.spot = s → x.kind = k → ∃ r ∈ new, ReportRep r x) ∧
    new.Pairwise (fun r r' => ∀ x, ReportRep r x → ¬ ReportRep r' x)

theorem found_congr {P : Program} {A : Annotations} {L : Limits} {D D' : Report → Prop}
    {out : alloc.vec.Vec plan.reports.Report} (h : ∀ x, D x ↔ D' x) (hF : Found P A L D out) :
    Found P A L D' out := by
  obtain ⟨xs, h1, h2, h3⟩ := hF
  exact ⟨xs, h1, h2, fun x => by rw [h3 x, h x]⟩

/-- A step of a kind keeps what is found, and adds the reports of the kind at the spot. -/
theorem found_step {P : Program} {A : Annotations} {L : Limits} {Done : Report → Prop}
    {out : alloc.vec.Vec plan.reports.Report} {s : Spot} {k : Rejection}
    {f : Result (alloc.vec.Vec plan.reports.Report)} (hF : Found P A L Done out)
    (hK : KindStep P A L s k out f) (hnew : ∀ x : Report, x.spot = s → x.kind = k → ¬ Done x) :
    ∃ out', f = ok out' ∧ Found P A L (fun x => Done x ∨ (x.spot = s ∧ x.kind = k)) out' := by
  obtain ⟨xs, hxs, hnd, hmem⟩ := hF
  obtain ⟨out', new, hf, hval, h1, h2, h3⟩ := hK
  refine ⟨out', hf, ?_⟩
  obtain ⟨xs', hxs'⟩ := forall₂_choose new (fun r hr => by
    obtain ⟨x, -, -, -, hx⟩ := h1 r hr
    exact ⟨x, hx⟩)
  have hnd' : xs'.Nodup := forall₂_nodup hxs' h3
  have hmem' : ∀ x, x ∈ xs' ↔ x ∈ Reports P A L ∧ x.spot = s ∧ x.kind = k := by
    intro x
    constructor
    · intro hx
      obtain ⟨r, hr, hrx⟩ := forall₂_mem_right hxs' hx
      obtain ⟨x', hx', hs, hk, hrx'⟩ := h1 r hr
      rw [ReportRep.unique hrx hrx']
      exact ⟨hx', hs, hk⟩
    · rintro ⟨hx, hs, hk⟩
      obtain ⟨r, hr, hrx⟩ := h2 x hx hs hk
      obtain ⟨y, hy, hry⟩ := forall₂_mem_left hxs' hr
      rw [ReportRep.unique hrx hry]
      exact hy
  refine ⟨xs ++ xs', ?_, ?_, ?_⟩
  · rw [hval]
    exact List.rel_append hxs hxs'
  · refine List.nodup_append.mpr ⟨hnd, hnd', fun a ha b hb hab => ?_⟩
    subst hab
    have h4 := (hmem a).mp ha
    have h5 := (hmem' a).mp hb
    exact hnew a h5.2.1 h5.2.2 h4.2
  · intro x
    rw [List.mem_append, hmem x, hmem' x]
    constructor
    · rintro (⟨h, hd⟩ | ⟨h, hs, hk⟩)
      · exact ⟨h, Or.inl hd⟩
      · exact ⟨h, Or.inr ⟨hs, hk⟩⟩
    · rintro ⟨h, hd | ⟨hs, hk⟩⟩
      · exact Or.inl ⟨h, hd⟩
      · exact Or.inr ⟨h, hs, hk⟩

/-- What is found is no more than the capacity of the reports. -/
theorem found_length {P : Program} {A : Annotations} {L : Limits} {Done : Report → Prop}
    {out : alloc.vec.Vec plan.reports.Report} (hF : Found P A L Done out)
    (hcap : ∀ ys : List Report, ys.Nodup → (∀ y ∈ ys, y ∈ Reports P A L) → ys.length < 2 ^ 40) :
    out.val.length < 2 ^ 40 := by
  obtain ⟨xs, hxs, hnd, hmem⟩ := hF
  rw [hxs.length_eq]
  exact hcap xs hnd (fun y hy => ((hmem y).mp hy).1)

end Lemma.Link
