module
public import Proofs.Machine.Eval
public import Proofs.Machine.ExplainWalk

/-! Package M (the machine): `explain` refines its law, and the machine meets the laws of the
functions when the rule of every place does (`MachineOfStep`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- A sum of terms each at most `K`. -/
theorem sum_le_of_each {l : List Entry} {f : Entry → Nat} {K : Nat}
    (h : ∀ e ∈ l, f e ≤ K) : (l.map f).sum ≤ K * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun e he => h e (List.mem_cons_of_mem a he))
    omega

/-- An entry of an explanation stands for one entry of the Lean. -/
theorem explainedRepFun {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {x : eval.outcome.Explained} {a b : Entry} (h : ExplainedRep nodes heap x a)
    (h' : ExplainedRep nodes heap x b) : a = b := by
  obtain ⟨ap, ao, ar⟩ := a
  obtain ⟨bp, bo, br⟩ := b
  obtain ⟨hp, ho, hr⟩ := h
  obtain ⟨hp', ho', hr'⟩ := h'
  have e1 := placeFun hp hp'
  have e2 := outcomeFun ho ho'
  have e3 := placesFun hr hr'
  simp only at e1 e2 e3
  subst e1 e2 e3
  rfl

/-- A list of entries of an explanation stands for one list of entries of the Lean. -/
theorem explainedFun {nodes : List ir.program.Node} {heap : eval.heap.Heap} :
    ∀ {l : List eval.outcome.Explained} {xs ys : List Entry},
      List.Forall₂ (ExplainedRep nodes heap) l xs → List.Forall₂ (ExplainedRep nodes heap) l ys →
      xs = ys
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h t, .cons h' t' => by
    rw [explainedRepFun h h', explainedFun t t']

theorem explain_proof (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    : ExplainRefines := by
  intro ctx heap hh c L memo es place π hrep hwf hinit hrepr hδ hset hsw hwf1 hmem hpl hentry
  obtain ⟨E, m2, h2, es2, ⟨hEl, hE30, hDB, hNum, hCost, hHas, hPC⟩, hev, -, hgrow, henv,
    hsub, -, -⟩ := total_run hS hC hdet hrep hwf hinit hrepr hδ hset
  rw [hev] at hsw
  obtain ⟨hm1, hh1⟩ : m2 = memo ∧ h2 = hh := by simpa using hsw
  subst hm1 hh1
  have hes : es = es2 := memoRep_fun hmem henv.2.2.2.2.2.1
  subst hes
  have hmax := usizeMax_of hrepr
  have hA : IsAnswer c es := henv.2.2.2.2.2.2.1
  have hesl := entries_le hEl.1 hA hsub
  have hEE : E.length * E.length ≤ 2 ^ 60 := by
    calc E.length * E.length ≤ 2 ^ 30 * 2 ^ 30 := Nat.mul_le_mul hE30 hE30
      _ = 2 ^ 60 := by norm_num
  have hcost : (es.map (explCost c)).sum ≤
      (2 ^ 32 + 2 ^ 24 + 2 ^ 30) * es.length := by
    refine sum_le_of_each fun e he => ?_
    have h1 := hCost es hA hsub e he
    unfold longest at h1
    obtain ⟨e', he', hpe⟩ := hsub e he
    have hpc := hPC e' he'
    rw [hpe] at hpc
    unfold explCost
    omega
  have F : WalkFix ctx c L m2 es E h2 :=
    { step := hS, det := hdet c, ansE := hEl.1, allE := hEl.placedIn, db := hDB, num := hNum,
      has := hHas, sub := hsub, env := henv, room := by omega, small := by omega }
  obtain ⟨⟨xs, heap2⟩, hr, hwf2, -, -, -, es', hxs, hlaw⟩ :=
    spec_imp_exists (explain_place_spec F place hpl hentry)
  have hex : eval.explain ctx h2 m2 place = ok (xs, heap2) := by
    unfold eval.explain
    exact hr
  refine ⟨xs, heap2, hex, hwf2, ⟨es', hxs⟩, fun es'' hxs'' => ?_⟩
  rw [← explainedFun hxs hxs'']
  exact hlaw

/-- The machine meets the laws of the functions when the rule of every place does. -/
theorem machine_of_step : MachineOfStep := fun hS hC _ hdet =>
  ⟨eval_proof hS hC hdet, sweep_proof hS hC hdet, total_proof hS hC hdet,
    explain_proof hS hC hdet⟩

end Lemma.Machine
