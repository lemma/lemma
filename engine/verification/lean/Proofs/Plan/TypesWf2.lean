module
public import Proofs.Plan.TypesWf1

/-! `meas_wf` is `Meas.WF`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Tt_dim_support {a : List (Usize × I64)} {d : Dimension} (h : DimListRep a d) (m : Nat) :
    m ∈ d.support ↔ ∃ p ∈ a, p.1.val = m := by
  rw [Finsupp.mem_support_iff]
  constructor
  · intro hne
    rw [h.2.2 m] at hne
    cases hf : a.find? (fun q => q.1.val == m) with
    | none => rw [hf] at hne; simp at hne
    | some q =>
      exact ⟨q, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
  · rintro ⟨p, hp, rfl⟩ h0
    rw [Lemma.Link.HeapSpec.dim_val h p hp] at h0
    exact (h.2.1 p hp).2 h0

theorem Tt_dim_ne_zero {a : List (Usize × I64)} {d : Dimension} (h : DimListRep a d) :
    d ≠ 0 ↔ a ≠ [] := by
  constructor
  · intro hd ha
    apply hd
    apply Finsupp.ext
    intro m
    rw [h.2.2 m, ha]
    simp
  · intro ha hd
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil a ha
    have h1 := Lemma.Link.HeapSpec.dim_val h p hp
    rw [hd] at h1
    exact (h.2.1 p hp).2 (by simpa using h1.symm)

theorem Tt_dim_good {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    {a : List (Usize × I64)} {d : Dimension} (h : DimListRep a d) :
    (∀ p ∈ a, Tt_goodDim rp p) ↔
      ∀ m ∈ d.support, P.measures[m]? = some .own ∧ -1024 ≤ d m ∧ d m ≤ 1024 := by
  constructor
  · intro hg m hm
    obtain ⟨p, hp, rfl⟩ := (Tt_dim_support h m).mp hm
    obtain ⟨h1, h2, h3, h4⟩ := hg p hp
    rw [Lemma.Link.HeapSpec.dim_val h p hp]
    exact ⟨(Tt_meas_own hP _).mp h2, h3, h4⟩
  · intro hg p hp
    have hm : p.1.val ∈ d.support := (Tt_dim_support h _).mpr ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hg _ hm
    rw [Lemma.Link.HeapSpec.dim_val h p hp] at h2 h3
    have h4 := (Tt_meas_own hP _).mpr h1
    exact ⟨(List.getElem?_eq_some_iff.mp h4).1, h4, h2, h3⟩

theorem Tt_meas_wf {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P)
    {m : ir.syntax.Meas} {M : Meas} (hm : MeasRep m M) :
    plan.types.meas_wf rp m ⦃ r => r = true ↔ M.WF P ⦄ := by
  cases m <;> cases M <;> simp only [MeasRep] at hm
  · simp [plan.types.meas_wf, Meas.WF]
  · rename_i v d
    unfold plan.types.meas_wf
    step as ⟨b, hb⟩
    refine spec_mono (Tt_meas_wf_loop rp v (decide (¬ b = true))) ?_
    intro r hr
    rw [hr, Meas.WF, ← Tt_dim_good hP hm, Tt_dim_ne_zero hm]
    have : b = true ↔ v.val.length = 0 := by rw [hb]
    simp only [decide_eq_true_eq, this]
    simp [List.length_eq_zero_iff]

end Lemma.Link
