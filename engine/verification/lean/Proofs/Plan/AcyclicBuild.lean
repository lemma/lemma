module
public import Proofs.Plan.Pl2Base
public import Proofs.Plan.OccAnn

/-! `successors` and `reached` of `engine/src/core/plan/scope.rs`: the lists of successors, and the marks
that the search starts from. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The definitions that the applications of `apps` of the definition `d` apply, among the first `n`
definitions, in order. -/
def acSucc (apps : List plan.occurrences.Application) (n d : Nat) : List Nat :=
  (apps.filter fun a => decide (a.definition.val = d ∧ a.applied.val < n)).map (·.applied.val)

theorem acSucc_snoc (apps : List plan.occurrences.Application) (n d : Nat)
    (a : plan.occurrences.Application) :
    acSucc (apps ++ [a]) n d =
      acSucc apps n d ++ (if a.definition.val = d ∧ a.applied.val < n then [a.applied.val] else []) := by
  unfold acSucc
  rw [List.filter_append, List.map_append]
  congr 1
  by_cases h : a.definition.val = d ∧ a.applied.val < n <;> simp [h]

/-- The vector of successors of every definition: the first `n` are the successors, and are
vectors that stand for the lists. -/
def AcSuccRep (n : Nat) (S : Nat → List Nat) (succ : alloc.vec.Vec (alloc.vec.Vec Usize)) : Prop :=
  succ.val.length = n ∧ ∀ d, d < n → ∃ w, succ.val[d]? = some w ∧ w.val.map (·.val) = S d

theorem ac_loop0 (n : Usize) (succ : alloc.vec.Vec (alloc.vec.Vec Usize)) (d : Usize)
    (hd : d.val ≤ n.val) (hl : succ.val.length = d.val)
    (he : ∀ w ∈ succ.val, w.val = []) :
    plan.scope.successors_loop0 n succ d ⦃ r => r.val.length = n.val ∧ ∀ w ∈ r.val, w.val = [] ⦄ := by
  unfold plan.scope.successors_loop0
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec Usize) × Usize) =>
      n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val.length = q.2.val ∧ ∀ w ∈ q.1.val, w.val = [])
  · rintro ⟨o, j⟩ ⟨hj, hl', he'⟩
    simp only at hj hl' he' ⊢
    unfold plan.scope.successors_loop0.body
    by_cases hlt : j < n
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < n.val := by scalar_tac
      have hcap : o.val.length < Usize.max := by have := n.hBounds; scalar_tac
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, by simp [ho1]; omega, ?_, by omega⟩
      intro w hw
      rw [ho1] at hw
      rcases List.mem_append.mp hw with hw | hw
      · exact he' w hw
      · simp at hw; subst hw; simp [alloc.vec.Vec.new]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : ¬ j.val < n.val := by scalar_tac
      exact ⟨by omega, he'⟩
  · exact ⟨hd, hl, he⟩

theorem ac_length_acSucc_le (apps : List plan.occurrences.Application) (n d : Nat) :
    (acSucc apps n d).length ≤ apps.length := by
  unfold acSucc
  simpa using List.length_filter_le _ _

open plan.occurrences plan.scope

abbrev directEdges := Direct.Insts.Lemma_irPlanScopeEdgeBuffer

theorem ac_insert {n : Nat} {apps : List Application} {a : Application}
    {o : alloc.vec.Vec (alloc.vec.Vec Usize)} {w w1 : alloc.vec.Vec Usize}
    (ho : AcSuccRep n (acSucc apps n) o)
    (hd : a.definition.val < n) (hap : a.applied.val < n)
    (hw : o.val[a.definition.val]? = some w) (hw1 : w1.val = w.val ++ [a.applied]) :
    AcSuccRep n (acSucc (apps ++ [a]) n) (o.set a.definition w1) := by
  obtain ⟨hol,hos⟩ := ho
  refine ⟨by simp [hol],?_⟩
  intro d hdn
  obtain ⟨row,get,values⟩ := hos d hdn
  rw [acSucc_snoc]
  by_cases same : d = a.definition.val
  · subst d
    rw [hw] at get
    cases get
    refine ⟨w1,?_,by simp [hw1,values,hap]⟩
    rw [alloc.vec.Vec.set_val_eq,List.getElem?_set_self]
    rw [hol]; exact hd
  refine ⟨row,?_,?_⟩
  · rw [alloc.vec.Vec.set_val_eq,List.getElem?_set_ne (by omega)]
    exact get
  simp [values,Ne.symm same]

theorem ac_skip {n : Nat} {apps : List Application} {a : Application}
    {o : alloc.vec.Vec (alloc.vec.Vec Usize)}
    (ho : AcSuccRep n (acSucc apps n) o) (hap : ¬ a.applied.val < n) :
    AcSuccRep n (acSucc (apps ++ [a]) n) o := by
  have eq : acSucc (apps ++ [a]) n = acSucc apps n := by
    funext d
    simp [acSucc_snoc,hap]
  rwa [eq]

theorem ac_loop1 (apps : Slice plan.occurrences.Application) (n : Usize)
    (hdef : ∀ a ∈ apps.val, a.definition.val < n.val) (succ : alloc.vec.Vec (alloc.vec.Vec Usize))
    (i : Usize) (hi : i.val ≤ apps.val.length)
    (hS : AcSuccRep n.val (acSucc (apps.val.take i.val) n.val) succ) :
    plan.scope.successors_loop1 directEdges apps () n succ i ⦃ r => ∃ out, r = (.Ok out,()) ∧ AcSuccRep n.val (acSucc apps.val n.val) out ⦄ := by
  unfold plan.scope.successors_loop1
  apply loop.spec_decr_nat (measure := fun (q : Direct × alloc.vec.Vec (alloc.vec.Vec Usize) × Usize) =>
      apps.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ apps.val.length ∧
      AcSuccRep n.val (acSucc (apps.val.take q.2.2.val) n.val) q.2.1)
  · rintro ⟨u, o, j⟩ ⟨hj, ho⟩
    cases u
    simp only at hj ho ⊢
    unfold plan.scope.successors_loop1.body
    by_cases hlt : j.val < apps.val.length
    · have hlt' : j < Slice.len apps := (slice_len_lt apps j).mpr hlt
      simp only [hlt', ↓reduceIte]
      obtain ⟨a, ha⟩ : ∃ a, apps.val[j.val]? = some a := ⟨_, List.getElem?_eq_getElem hlt⟩
      rw [slice_at j ha]
      simp only [bind_ok]
      have hamem : a ∈ apps.val := List.mem_of_getElem? ha
      have hd := hdef a hamem
      have htake : apps.val.take (j.val + 1) = apps.val.take j.val ++ [a] := by
        rw [List.take_add_one, ha]; rfl
      have hos := ho.2
      by_cases hap : a.applied < n
      · simp only [hap, ↓reduceIte]
        obtain ⟨w, hw, hwv⟩ := hos a.definition.val hd
        rw [alloc.vec.Vec.index_mut_slice_index, vec_idx_mut a.definition hw]
        simp only [bind_ok]
        have hwl : w.val.length < Usize.max := by
          have h1 := ac_length_acSucc_le (apps.val.take j.val) n.val a.definition.val
          have h2 : w.val.length = (acSucc (apps.val.take j.val) n.val a.definition.val).length := by
            rw [← hwv]; simp
          have h3 : (apps.val.take j.val).length ≤ j.val := by simp
          have h4 := apps.property
          omega
        obtain ⟨w1,push,hw1⟩ := spec_imp_exists (alloc.vec.Vec.push_spec w a.applied hwl)
        simp only [
          Direct.Insts.Lemma_irPlanScopeEdgeBuffer.edge,push,bind_ok,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch]
        step as ⟨j1, hj1⟩
        refine ⟨by omega,?_,by omega⟩
        rw [hj1,htake]
        exact ac_insert ho hd (by scalar_tac) hw hw1
      · simp only [hap, ↓reduceIte]
        step as ⟨j1,hj1⟩
        refine ⟨by omega,?_,by omega⟩
        rw [hj1,htake]
        exact ac_skip ho (by scalar_tac)
    · have hlt' : ¬ j < Slice.len apps := fun h => hlt ((slice_len_lt apps j).mp h)
      simp only [hlt', ↓reduceIte, spec_ok]
      have : j.val = apps.val.length := by omega
      rw [this, List.take_length] at ho
      exact ⟨o,rfl,ho⟩
  · refine ⟨hi, hS⟩

theorem ac_seen_loop (successors : Slice (alloc.vec.Vec Usize)) (seen : alloc.vec.Vec Bool)
    (d : Usize) (hd : d.val ≤ successors.val.length)
    (hs : seen.val = List.replicate d.val false) :
    plan.scope.reached_loop0 successors seen d ⦃ r =>
      r.val = List.replicate successors.val.length false ⦄ := by
  unfold plan.scope.reached_loop0
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec Bool × Usize) =>
      successors.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ successors.val.length ∧ q.1.val = List.replicate q.2.val false)
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    simp only at hj ho ⊢
    unfold plan.scope.reached_loop0.body
    by_cases hlt : j.val < successors.val.length
    · have hlt' : j < Slice.len successors := (slice_len_lt successors j).mpr hlt
      simp only [hlt', ↓reduceIte]
      have hcap : o.val.length < Usize.max := by
        have := successors.property
        have : o.val.length = j.val := by rw [ho]; simp
        omega
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, ho, hj1, List.replicate_succ']
    · have hlt' : ¬ j < Slice.len successors := fun h => hlt ((slice_len_lt successors j).mp h)
      simp only [hlt', ↓reduceIte, spec_ok]
      have : j.val = successors.val.length := by omega
      rw [ho, this]
  · exact ⟨hd, hs⟩

/-- `successors`: the successors of every definition of the program, in order. -/
theorem ac_successors (rp : ir.program.Program) (apps : Slice plan.occurrences.Application)
    (hdef : ∀ a ∈ apps.val, a.definition.val < rp.definitions.val.length) :
    plan.scope.successors (Direct.Insts.Lemma_irPlanPremisesTableBuffer _) directEdges rp apps () ⦃ r => ∃ out, r = (.Ok out,()) ∧
      AcSuccRep rp.definitions.val.length (acSucc apps.val rp.definitions.val.length) out ⦄ := by
  simp only [plan.scope.successors,
    Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,bind_ok,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch]
  have h0 := ac_loop0 (alloc.vec.Vec.len rp.definitions)
    (alloc.vec.Vec.new (alloc.vec.Vec Usize)) 0#usize (by simp) (by simp) (by simp)
  step with h0 as ⟨succ0, hl0, he0⟩
  have hnl : (alloc.vec.Vec.len rp.definitions).val = rp.definitions.val.length :=
    alloc.vec.Vec.len_val _
  have hrep0 : AcSuccRep (alloc.vec.Vec.len rp.definitions).val
      (acSucc (apps.val.take (0#usize).val) (alloc.vec.Vec.len rp.definitions).val) succ0 := by
    refine ⟨hl0, fun d hd => ?_⟩
    obtain ⟨w, hw⟩ : ∃ w, succ0.val[d]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact ⟨w, hw, by simp [he0 w (List.mem_of_getElem? hw), acSucc]⟩
  have h1 := ac_loop1 apps (alloc.vec.Vec.len rp.definitions)
    (fun a ha => by rw [hnl]; exact hdef a ha) succ0 0#usize (by simp) hrep0
  rw [hnl] at h1
  exact h1

end Lemma.Link
