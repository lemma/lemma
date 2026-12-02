module
public import Proofs.Machine.Eval

/-! Package M (the machine): `explain` refines its law, and the machine meets the laws of the
functions when the rule of every place does (`MachineOfStep`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem explain_proof (hS : StepRefines) (hdet : ∀ c, Determinism c) (hP : PairsBound) :
    ExplainRefines := by
  intro ctx heap hh c L memo es place π hrep hwf hinit hrepr hδ hset hsw hwf1 hmem hpl hentry
  obtain ⟨E, m2, h2, es2, ⟨hEl, hE30, hDB, hNum, hCost, hPO, hHas, hPC⟩, hev, hext, hgrow, henv, hsub, hcl, hhas⟩ :=
    sweep_run hS hdet hP hrep hwf hinit hrepr hδ hset
  rw [hev] at hsw
  obtain ⟨hm1, hh1⟩ : m2 = memo ∧ h2 = hh := by simpa using hsw
  subst hm1 hh1
  have hes : es = es2 := memoRep_fun hmem henv.2.2.2.2.2.1
  subst hes
  have hmax := usizeMax_of hrepr
  have hA : IsAnswer c es := henv.2.2.2.2.2.2.1
  -- π has an entry of the answer of sweep, so of the reference answer, which holds all of them
  have hπE : ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π := by
    obtain ⟨e, he, hp⟩ := hentry
    obtain ⟨e', he', hp'⟩ := hsub e he
    exact hasEntry_idx ⟨e', he', hp'.trans hp⟩
  have hesl := entries_le hEl.1 hA hsub
  have hpsE : pairsSum es ≤ 2 ^ 41 := hPO es hA hsub
  have hEE : E.length * E.length ≤ 2 ^ 60 := by
    calc E.length * E.length ≤ 2 ^ 30 * 2 ^ 30 := Nat.mul_le_mul hE30 hE30
      _ = 2 ^ 60 := by norm_num
  have henv0 : StepEnv ctx h2 c L ⟨alloc.vec.Vec.new eval.outcome.Entry⟩ [] :=
    ⟨henv.1, henv.2.1, henv.2.2.1, henv.2.2.2.1, henv.2.2.2.2.1, List.Forall₂.nil,
      ⟨List.nodup_nil, fun i e h => by simp at h⟩, henv.2.2.2.2.2.2.2.1, henv.2.2.2.2.2.2.2.2⟩
  have hrun := run_place_spec hS (hdet c) hEl.1 hEl.2.2.2 hDB hNum hCost hHas hPC hPO (by omega) (es0 := []) (π0 := π)
    (by omega) henv0 (fun e he => by simp at he) hpl hπE
  obtain ⟨⟨h3, m3⟩, hr, es3, hext3, hgrow3, henv3, hdone⟩ := spec_imp_exists hrun
  have hex : eval.explain ctx h2 place = ok (m3, h3) := by
    unfold eval.explain
    simp [eval.outcome.Memo.new, hr]
  rw [hex]
  refine ⟨m3, h3, rfl, henv3.2.1.2.2.1, ⟨es3, henv3.2.2.2.2.2.1⟩, ?_⟩
  intro es' hes'
  have := memoRep_fun henv3.2.2.2.2.2.1 hes'
  subst this
  refine ⟨hdone.1, hdone.2.2.2.1, reached_of_readLater fun i e hi => ?_⟩
  exact hdone.2.2.2.2 i e hi (Nat.zero_le _)

/-- The machine meets the laws of the functions when the rule of every place does. -/
theorem machine_of_step (hP : PairsBound) : MachineOfStep := fun hS _ hdet =>
  ⟨eval_proof hS hdet hP, sweep_proof hS hdet hP, explain_proof hS hdet hP⟩

end Lemma.Machine
