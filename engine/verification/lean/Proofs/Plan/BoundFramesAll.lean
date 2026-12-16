module
public import Proofs.Plan.WidthInputs
public import Specification.Link.Plan
public import Proofs.Plan.BoundFrames

/-! `Decide.framesOfAll`: the frames of every definition, saturated at `2^100`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

/-- The occurrences of the definition `q`, or none. -/
noncomputable def occsAt (P : Program) (A : Annotations) (q : Nat) : List (Expr × Nat × Bool × Ann) :=
  match P.definitions[q]? with
  | some D => D.occs A q 0
  | none => []

theorem frames_succ_range (P : Program) (A : Annotations) (N k d : Nat) :
    P.frames A N (k + 1) d =
      fcBase (fun d => decide (P.RequestRows A d)) N P.root d +
        fcBefore (occsAt P A) (P.frames A N k) d P.definitions.length := by
  classical
  rw [frames_succ]
  have h := zipIdx_map_range P.definitions
    (fun D q => (((D.occs A q 0).filter (appliesTo d)).map (occFrames (P.frames A N k q))).sum) 0
  simp only [filter_sum_eq] at h ⊢
  rw [h]
  unfold fcBase fcBefore
  have h2 : ((List.range P.definitions.length).map fun q =>
      (P.definitions[q]?).elim 0 (fun D => ((D.occs A q 0).map (fcContrib (P.frames A N k q) d)).sum)) =
      (List.range P.definitions.length).map fun q =>
        (((occsAt P A q).map (fcContrib (P.frames A N k q) d))).sum := by
    apply List.map_congr_left
    intro q _
    unfold occsAt
    cases P.definitions[q]? <;> simp
  rw [h2]
  simp only [decide_eq_true_eq]
  omega

theorem Decide.framesOfAll_budget : Decide.framesOfAll BudgetInputs := by
  classical
  intro rp ra P A occs rows n N hin hn hocc hrows
  obtain ⟨hprog, hwp, hann, hwa, hrep, harep, room⟩ := hin
  have hpl : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  have hlenv : (alloc.vec.Vec.len rp.definitions).val = P.definitions.length := by
    rw [alloc.vec.Vec.len_val]; exact hpl
  have hroot : n.val = N := hn.1
  have hrootv : rp.root.val = P.root := hprog.2.2.1.1
  have hz := fa_zero_spec (alloc.vec.Vec.len rp.definitions) (alloc.vec.Vec.new U128) 0#usize
    (by simp) (by simp)
  obtain ⟨frames, hfr, hfv⟩ := Lemma.Proofs.spec_imp_exists hz
  have hflen : frames.val.length = P.definitions.length := by
    rw [hfv, List.length_replicate, hlenv]
  have hocc' : ∀ q, q < P.definitions.length → ∃ v2, occs.val[q]? = some v2 ∧
      List.Forall₂ (OccurrenceRep ⟨rp.exprs, rp.definitions, rp.measures, rp.root⟩ ra) v2.val
        (occsAt P A q) := by
    intro q hq
    obtain ⟨D, hD⟩ : ∃ D, P.definitions[q]? = some D := ⟨P.definitions[q], by simp [hq]⟩
    have hz : P.definitions.zipIdx[q]? = some (D, q) := by simp [hD]
    obtain ⟨v2, hv2, hr⟩ := forall₂_getElem?' hocc hz
    refine ⟨v2, hv2, ?_⟩
    unfold occsAt
    rw [hD]
    exact hr
  have hrr : ∀ k, k < P.definitions.length →
      rows.val[k]? = some (decide (P.RequestRows A k)) := by
    intro k hk
    have hz : (List.range P.definitions.length)[k]? = some k := by simp [hk]
    obtain ⟨b, hb, hbr⟩ := forall₂_getElem?' hrows hz
    rw [hb]
    congr 1
    cases b <;> simp_all
  have hstep : ∀ k d, P.frames A N (k + 1) d =
      fcBase (fun d => decide (P.RequestRows A d)) n.val rp.root.val d +
        fcBefore (occsAt P A) (P.frames A N k) d (alloc.vec.Vec.len rp.definitions).val := by
    intro k d
    rw [frames_succ_range, hroot, hrootv, hlenv]
  have hinit : ∀ d, d < P.definitions.length → ∃ x, frames.val[d]? = some x ∧
      x.val = min (P.frames A N 0 d) planCap := by
    intro d hd
    refine ⟨0#u128, ?_, ?_⟩
    · rw [hfv, hlenv]; simp [hd]
    · simp [Program.frames]
  unfold plan.lengths.frames_of_all
  dsimp only
  rw [hfr]
  simp only [bind_ok]
  have hnlt : (alloc.vec.Vec.len rp.definitions).val < Usize.max := by
    rw [alloc.vec.Vec.len_val]; exact room.fuel
  have hloop := fa_fuel_spec rp.exprs rp.definitions rp.measures rp.root ra occs rows
    n (alloc.vec.Vec.len rp.definitions) frames (occsAt P A) (fun d => decide (P.RequestRows A d)) (fun k d => P.frames A N k d)
    hnlt (fun q hq => hocc' q (by rw [← hlenv]; exact hq))
    (fun k hk => hrr k (by rw [← hlenv]; exact hk)) hstep (by rw [hlenv]; exact hflen)
    (fun d hd => hinit d (by rw [← hlenv]; exact hd))
  obtain ⟨r, hr, hr1, hr2⟩ := Lemma.Proofs.spec_imp_exists hloop
  refine ⟨r, hr, ?_⟩
  rw [List.forall₂_iff_get]
  refine ⟨by simp [hr1, hlenv], ?_⟩
  intro i h1 h2
  simp only [List.get_eq_getElem, List.getElem_range]
  have hi : i < P.definitions.length := by simpa using h2
  obtain ⟨x, hx, hxv⟩ := hr2 i (by rw [hlenv]; exact hi)
  have : r.val[i] = x := by
    have := List.getElem?_eq_getElem h1
    rw [hx] at this
    exact (Option.some.inj this).symm
  rw [this, hxv, hlenv]
  rfl

theorem Decide.framesOfAll_proof : Decide.framesOfAll :=
  fun rp ra P A occs rows n N hin =>
    Decide.framesOfAll_budget rp ra P A occs rows n N hin.budget

end Lemma.Link
