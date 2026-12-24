module
public import Specification.Link.Plan

/-! The assembly of `plan::reports` from the reasons of the kinds: what the reports found so far are
(`Found`), what a kind step at a spot gives (`KindStep`), and that a kind step keeps `Found`, the
order of the reports included. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

/-- The reports found so far stand for a list without repeats, which is exactly the reports of
`Reports P A` that `Done` holds of, in the order of the reports (`Report.Before`). -/
def Found (P : Program) (A : Annotations) (Done : Report → Prop)
    (out : alloc.vec.Vec plan.reports.Report) : Prop :=
  ∃ xs : List Report, List.Forall₂ ReportRep out.val xs ∧ xs.Nodup ∧
    (∀ x, x ∈ xs ↔ x ∈ Reports P A ∧ Done x) ∧ xs.Pairwise (Report.Before P A)

/-- A function of a kind ended and appended exactly the reports of `Reports P A` of the kind at the
spot, each once, in the order of the reports. -/
def KindStep (P : Program) (A : Annotations) (s : Spot) (k : Rejection)
    (out : alloc.vec.Vec plan.reports.Report)
    (f : Result (alloc.vec.Vec plan.reports.Report)) : Prop :=
  ∃ out' new, f = ok out' ∧ out'.val = out.val ++ new ∧
    (∀ r ∈ new, ∃ x ∈ Reports P A, x.spot = s ∧ x.kind = k ∧ ReportRep r x) ∧
    (∀ x ∈ Reports P A, x.spot = s → x.kind = k → ∃ r ∈ new, ReportRep r x) ∧
    new.Pairwise (fun r r' => ∀ x x', ReportRep r x → ReportRep r' x' → Report.Before P A x x')

theorem found_congr {P : Program} {A : Annotations} {D D' : Report → Prop}
    {out : alloc.vec.Vec plan.reports.Report} (h : ∀ x, D x ↔ D' x) (hF : Found P A D out) :
    Found P A D' out := by
  obtain ⟨xs, h1, h2, h3, h4⟩ := hF
  exact ⟨xs, h1, h2, fun x => by rw [h3 x, h x], h4⟩

/-- A report at an earlier spot of the program is before a report at a later one. -/
theorem before_of_spot {P : Program} {A : Annotations} {x y : Report}
    (h : P.spots.findIdx (fun s => decide (s = x.spot)) <
      P.spots.findIdx (fun s => decide (s = y.spot))) : Report.Before P A x y := by
  unfold Report.Before Report.Key.Before
  exact Or.inl h

/-- Of two reports at one spot, the one of the earlier kind is before the other. -/
theorem before_of_kind {P : Program} {A : Annotations} {x y : Report} (hs : x.spot = y.spot)
    (hk : x.kind.rank < y.kind.rank) : Report.Before P A x y := by
  unfold Report.Before Report.Key.Before
  exact Or.inr ⟨congrArg (fun t => P.spots.findIdx (fun s => decide (s = t))) hs, Or.inl hk⟩

/-- A step of a kind keeps what is found, and adds the reports of the kind at the spot, when
every report found so far is before every report of the kind at the spot. -/
theorem found_step {P : Program} {A : Annotations} {Done : Report → Prop}
    {out : alloc.vec.Vec plan.reports.Report} {s : Spot} {k : Rejection}
    {f : Result (alloc.vec.Vec plan.reports.Report)} (hF : Found P A Done out)
    (hK : KindStep P A s k out f) (hnew : ∀ x : Report, x.spot = s → x.kind = k → ¬ Done x)
    (hord : ∀ a b : Report, Done a → b.spot = s → b.kind = k → Report.Before P A a b) :
    ∃ out', f = ok out' ∧ Found P A (fun x => Done x ∨ (x.spot = s ∧ x.kind = k)) out' := by
  obtain ⟨xs, hxs, hnd, hmem, hsorted⟩ := hF
  obtain ⟨out', new, hf, hval, h1, h2, h3⟩ := hK
  refine ⟨out', hf, ?_⟩
  obtain ⟨xs', hxs'⟩ := forall₂_choose new (fun r hr => by
    obtain ⟨x, -, -, -, hx⟩ := h1 r hr
    exact ⟨x, hx⟩)
  have hsorted' : xs'.Pairwise (Report.Before P A) := forall₂_before hxs' h3
  have hnd' : xs'.Nodup := nodup_of_before hsorted'
  have hmem' : ∀ x, x ∈ xs' ↔ x ∈ Reports P A ∧ x.spot = s ∧ x.kind = k := by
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
  refine ⟨xs ++ xs', ?_, ?_, ?_, ?_⟩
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
  · refine List.pairwise_append.mpr ⟨hsorted, hsorted', fun a ha b hb => ?_⟩
    have h4 := (hmem a).mp ha
    have h5 := (hmem' b).mp hb
    exact hord a b h4.2 h5.2.1 h5.2.2

/-- What is found is no more than the capacity of the reports. -/
theorem found_length {P : Program} {A : Annotations} {Done : Report → Prop}
    {out : alloc.vec.Vec plan.reports.Report} (hF : Found P A Done out)
    (hcap : ∀ ys : List Report, ys.Nodup → (∀ y ∈ ys, y ∈ Reports P A) → ys.length ≤ Usize.max / 2) :
    out.val.length ≤ Usize.max / 2 := by
  obtain ⟨xs, hxs, hnd, hmem, -⟩ := hF
  rw [hxs.length_eq]
  exact hcap xs hnd (fun y hy => ((hmem y).mp hy).1)

end Lemma.Link
