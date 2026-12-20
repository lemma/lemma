module
public import Proofs.Steps.GivenAmountLoops
public import Proofs.CommonRust

/-! `narrow_dimension` of a dimension in `i128` whose exponents fit an `i64`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem ga_narrow (d : Slice (Usize × I128))
    (hfit : ∀ p ∈ d.val, -(2 ^ 63 : Int) ≤ p.2.val ∧ p.2.val < 2 ^ 63) :
    eval.context.narrow_dimension d ⦃ r =>
      r.val.map (fun p => (p.1, p.2.val)) = d.val.map (fun p => (p.1, p.2.val)) ⦄ :=
  Lemma.Link.F1.narrow_loop_spec d _ 0#usize hfit (by simp) (by simp [alloc.vec.Vec.new])

end Lemma.Link

namespace Lemma.Link

open Lemma.Ir

theorem ga_find_map (n : List (Usize × I64)) (m : Nat) :
    (((n.map fun p => (p.1, p.2.val)).find? fun q => q.1.val == m).map Prod.snd) =
      (n.find? fun p => p.1.val == m).map fun p => p.2.val := by
  induction n with
  | nil => simp
  | cons p n ih =>
    by_cases h : p.1.val == m
    · simp [h]
    · simpa [List.find?_cons, h] using ih

theorem ga_find_unique (w : List (Usize × Int)) (hw : (w.map (·.1.val)).Pairwise (· < ·))
    {p : Usize × Int} (hp : p ∈ w) : (w.find? fun q => q.1.val == p.1.val) = some p := by
  induction w with
  | nil => simp at hp
  | cons q w ih =>
    rw [List.map_cons, List.pairwise_cons] at hw
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · have hne : ¬ (q.1.val == p.1.val) = true := by
        have := hw.1 p.1.val (List.mem_map.mpr ⟨p, hp, rfl⟩)
        simp only [beq_iff_eq]; omega
      simp only [List.find?_cons, hne]
      exact ih hw.2 hp

/-- `factors_dimension_narrow` gives the dimension of the factors when it fits an `i64`. -/
theorem ga_factors_narrow (hFD : GvFactorsDim)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (fs : Slice (Usize × I64))
    (fl : List (Key × Nat × Nat × Int)) (hE : StepEnvCore ctx heap c memo es)
    (hf : List.Forall₂ (fun (p : Usize × I64) (f : Key × Nat × Nat × Int) =>
      NatRep p.1 f.2.1 ∧ IntRep p.2 f.2.2.2) fs.val fl)
    (hFit : (c.prog.factorsDim fl).Fits64) :
    eval.context.Ctx.factors_dimension_narrow ctx fs ⦃ r => DimListRep r.val (c.prog.factorsDim fl) ⦄ := by
  unfold eval.context.Ctx.factors_dimension_narrow
  have hwide := hFD ctx heap c memo es fs fl hE hf
  step with hwide as ⟨v, hv⟩
  obtain ⟨hpw, hnm, hd⟩ := hv
  have hfit : ∀ p ∈ (alloc.vec.Vec.deref v).val, -(2 ^ 63 : Int) ≤ p.2.val ∧ p.2.val < 2 ^ 63 := by
    intro p hp
    have hp' : (p.1, (p.2 : Int)) ∈ v.val.map (fun p => (p.1, (p.2 : Int))) :=
      List.mem_map.mpr ⟨p, by simpa [alloc.vec.Vec.deref] using hp, rfl⟩
    have h1 := ga_find_unique _ hpw hp'
    have h2 := hd p.1.val
    rw [h1] at h2
    have h3 := hFit p.1.val
    simp only [Option.map_some, Option.getD_some] at h2
    rw [h2] at h3
    exact h3
  step with ga_narrow (alloc.vec.Vec.deref v) hfit as ⟨nv, hnv⟩
  have hmap : nv.val.map (fun p => (p.1, p.2.val)) = v.val.map (fun p => (p.1, p.2.val)) := by
    simpa [alloc.vec.Vec.deref] using hnv
  refine ⟨?_, ?_, ?_⟩
  · have := hpw
    have e1 : nv.val.map (·.1.val) = v.val.map (·.1.val) := by
      have := congrArg (List.map Prod.fst) hmap
      simpa [List.map_map, Function.comp_def, Prod.fst] using congrArg (List.map (fun p : Usize × Int => p.1.val)) hmap
    rw [e1]
    simpa [List.map_map, Function.comp_def] using hpw
  · intro p hp
    have hp' : (p.1, p.2.val) ∈ v.val.map (fun p => (p.1, p.2.val)) := by
      rw [← hmap]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp'
    have hq' : (q.1, (q.2 : Int)) ∈ v.val.map (fun p => (p.1, (p.2 : Int))) :=
      List.mem_map.mpr ⟨q, hq, rfl⟩
    obtain ⟨hq1, hq2⟩ := hnm _ hq'
    simp only [Prod.mk.injEq] at hqe
    rw [← hqe.1, ← hqe.2]
    exact ⟨hq1, hq2⟩
  · intro m
    rw [hd m]
    have := ga_find_map nv.val m
    rw [hmap] at this
    exact congrArg (fun o => o.getD 0) this

end Lemma.Link
