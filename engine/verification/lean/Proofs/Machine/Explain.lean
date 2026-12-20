module
public import Proofs.Machine.Eval
public import Proofs.Machine.ExplainWalk
public import Proofs.TotalExists

/-! `explain` refines its law or stops for the work of the answer, and the machine meets the laws
of the functions when the rule of every place does (`MachineOfStep`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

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

/-- A sum of terms each at most a rate and a term of its own. -/
theorem sum_le_rate {l : List Entry} {f g : Entry → Nat} {K : Nat}
    (h : ∀ e ∈ l, f e ≤ K + g e) : (l.map f).sum ≤ K * l.length + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun e he => h e (List.mem_cons_of_mem a he))
    omega

/-- `explain` on a place of the answer of `total` returns the explanation of the place, or stops
for the work of the answer (`ExplainRefines`, for works whose work of an answer is `machineWork`).
The memo is that of an answer of the law of `total` (`total_run`, against an answer that exists,
`StructuralSetup.total`), and the run of `total` against that answer bounds the heap that `explain`
starts in. -/
theorem explain_proof (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {W : Works} (hW : ∀ c es, W.answer c es = machineWork c es) : ExplainRefines W := by
  intro ctx heap heap1 c memo es place π hrep hwf hinit hrepr hδ hset hsw hwf1 hmem hpl hentry
  rw [hW]
  obtain ⟨E0, hE0⟩ := hset.structural.total
  obtain ⟨r0, h0', hrun0, hpost0⟩ := total_run hS hC hdet hrep hwf hinit hrepr hδ hset hE0
  rw [hsw] at hrun0
  obtain ⟨hr0, hh0⟩ : r0 = .Ok memo ∧ h0' = heap1 := by simpa [eq_comm] using hrun0
  subst hr0 hh0
  obtain ⟨es1, henv1, hlaw, -⟩ := hpost0
  have hes1 : es = es1 := memoRep_fun hmem henv1.2.2.2.2.2.1
  subst hes1
  obtain ⟨r1, h1', hrun1, hpost1⟩ := total_run hS hC hdet hrep hwf hinit hrepr hδ hset hlaw
  rw [hsw] at hrun1
  obtain ⟨hr1, hh1⟩ : r1 = .Ok memo ∧ h1' = h0' := by simpa [eq_comm] using hrun1
  subst hr1 hh1
  obtain ⟨es2, henv, -, hcells⟩ := hpost1
  have hes2 : es = es2 := memoRep_fun hmem henv.2.2.2.2.2.1
  subst hes2
  have hA : IsAnswer c es := hlaw.1
  have hall := hlaw.placedIn
  have valid := ratesOf_valid (hdet c) hA
  have hcost : (es.map (explCost c)).sum ≤ entryRate c es * es.length + supSum c es := by
    refine sum_le_rate (g := fun e => suppliedCost c e.place) fun e he => ?_
    have h1 := valid.done es hA (fun x hx => ⟨x, hx, rfl⟩) e he
    simp only [ratesOf] at h1
    unfold explCost
    omega
  have hbud := machineWork_explain c es hcells
  have F : WalkFix (rustNamed hS hC) ctx c memo es h1' (machineWork c es) :=
    { allE := hall, db := Lemma.F1.f1_dimBounded_answer hset hA hall, num := numsFit_answer hset hA hall,
      has := placesInProgram_answer hset hA hall, env := henv, work := machineWork_for c es,
      room := by omega }
  obtain ⟨⟨r, heap2⟩, hr, -, hwf2, hpost⟩ :=
    spec_imp_exists (explain_place_spec (rustNamed hS hC) F place hpl hentry)
  refine ⟨r, heap2, by unfold eval.explain; exact hr, returns_of_stopped ?_⟩
  cases r with
  | Err s => exact hpost
  | Ok xs =>
    obtain ⟨-, es', hxs, hlaw'⟩ := hpost
    refine ⟨hwf2, ⟨es', hxs⟩, fun es'' hxs'' => ?_⟩
    rw [← explainedFun hxs hxs'']
    exact hlaw'

/-- The machine meets the laws of the functions when the rule of every place does, for works whose
work of an answer is `machineWork`. -/
theorem machine_of_step {W : Works} (hW : ∀ c es, W.answer c es = machineWork c es) :
    MachineOfStep W := fun hS hC _ hdet =>
  ⟨eval_proof hS hC hdet hW, sweep_proof hS hC hdet hW, total_proof hS hC hdet hW,
    explain_proof hS hC hdet hW⟩

end Lemma.Machine
