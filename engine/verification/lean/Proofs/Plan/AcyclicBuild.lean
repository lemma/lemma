module
public import Proofs.Plan.SlotStorage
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

theorem ac_length_acSucc_le (apps : List plan.occurrences.Application) (n d : Nat) :
    (acSucc apps n d).length ≤ apps.length := by
  unfold acSucc
  simpa using List.length_filter_le _ _

open plan.occurrences plan.scope

def CountedEdges (n : Nat) (apps : List Application) (counts : alloc.vec.Vec Usize) : Prop :=
  counts.val.length = n ∧ ∀ d, d < n →
    ∃ k, counts.val[d]? = some k ∧ k.val = (acSucc apps n d).length

theorem ac_counts (apps : Slice Application) (n : Usize)
    (hdef : ∀ a ∈ apps.val, a.definition.val < n.val) :
    ∃ buffer counts, eval.storage.clear_slots (alloc.vec.Vec.new Usize) n = ok buffer ∧
      count_successors apps n buffer = ok counts ∧ CountedEdges n.val apps.val counts := by
  obtain ⟨buffer,init,_,zero⟩ := Lemma.Proofs.spec_imp_exists (PlanRoom.clear_slots n)
  suffices count_successors apps n buffer ⦃ r => CountedEdges n.val apps.val r ⦄ by
    obtain ⟨counts,built,countsRep⟩ := Lemma.Proofs.spec_imp_exists this
    exact ⟨buffer,counts,init,built,countsRep⟩
  unfold count_successors count_successors_loop
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec Usize × Usize) =>
      apps.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ apps.val.length ∧ CountedEdges n.val (apps.val.take q.2.val) q.1)
  · rintro ⟨o,j⟩ ⟨hj,ho⟩
    simp only at hj ho ⊢
    unfold count_successors_loop.body
    by_cases hlt : j.val < apps.val.length
    · have hlt' := (slice_len_lt apps j).mpr hlt
      obtain ⟨a,ha⟩ : ∃ a, apps.val[j.val]? = some a := ⟨_,List.getElem?_eq_getElem hlt⟩
      have hd := hdef a (List.mem_of_getElem? ha)
      have taken : apps.val.take (j.val + 1) = apps.val.take j.val ++ [a] := by
        rw [List.take_add_one,ha]; rfl
      simp only [hlt',↓reduceIte,slice_at j ha,bind_ok]
      by_cases good : a.applied < n
      · obtain ⟨k,get,count⟩ := ho.2 _ hd
        have small : k.val < Usize.max := by
          have := ac_length_acSucc_le (apps.val.take j.val) n.val a.definition.val
          rw [List.length_take] at this
          have := apps.property
          omega
        simp only [good,↓reduceIte,alloc.vec.Vec.index_mut_slice_index,
          vec_idx_mut a.definition get,bind_ok]
        step as ⟨next,hnext⟩
        step as ⟨i,hi⟩
        refine ⟨by omega,⟨by simp [ho.1],?_⟩,by omega⟩
        intro d h
        rw [hi,taken,acSucc_snoc,alloc.vec.Vec.set_val_eq]
        by_cases same : d = a.definition.val
        · subst d
          refine ⟨next,List.getElem?_set_self (by rw [ho.1]; exact hd),?_⟩
          have ok : a.applied.val < n.val := by scalar_tac
          simp [ok,hnext,count]
        obtain ⟨v,hv,eq⟩ := ho.2 d h
        rw [List.getElem?_set_ne (by omega)]
        exact ⟨v,hv,by simp [Ne.symm same,eq]⟩
      · simp only [good,↓reduceIte]
        step as ⟨i,hi⟩
        refine ⟨by omega,⟨ho.1,?_⟩,by omega⟩
        intro d h
        have bad : ¬ a.applied.val < n.val := by scalar_tac
        simpa [hi,taken,acSucc_snoc,bad] using ho.2 d h
    · have stop : ¬ j < Slice.len apps := by scalar_tac
      have last : j.val = apps.val.length := by omega
      simp only [stop,↓reduceIte,spec_ok]
      simpa only [last,List.take_length] using ho
  · refine ⟨by simp,⟨by simp [zero],?_⟩⟩
    exact fun d h => ⟨0#usize,by simp [zero,h],by simp [acSucc]⟩

theorem ac_rows {T : Type} (counts : Slice Usize) (succ : alloc.vec.Vec (alloc.vec.Vec T)) (d : Usize)
    (hd : d.val ≤ counts.val.length) (hl : succ.val.length = d.val)
    (he : ∀ w ∈ succ.val, w.val = []) :
    plan.scope.successor_rows_loop (Direct.Insts.Lemma_irPlanPremisesTableBuffer _) counts succ () d
      ⦃ r => ∃ out, r = (.Ok out,()) ∧ out.val.length = counts.val.length ∧ ∀ w ∈ out.val, w.val = [] ⦄ := by
  unfold plan.scope.successor_rows_loop
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec T) × Direct × Usize) =>
      counts.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ counts.val.length ∧ q.1.val.length = q.2.2.val ∧ ∀ w ∈ q.1.val, w.val = [])
  · rintro ⟨o, u, j⟩ ⟨hj, hl', he'⟩
    cases u
    simp only at hj hl' he' ⊢
    unfold plan.scope.successor_rows_loop.body
    by_cases hlt : j < Slice.len counts
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < counts.val.length := by scalar_tac
      have hcap : o.val.length < Usize.max := by have := counts.property; scalar_tac
      simp only [slice_at j (List.getElem?_eq_getElem hlt'),bind_ok,uncurry,
        Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, by simp [ho1]; omega, ?_, by omega⟩
      intro w hw
      rw [ho1] at hw
      rcases List.mem_append.mp hw with hw | hw
      · exact he' w hw
      · simp at hw; subst hw; simp [alloc.vec.Vec.new]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : ¬ j.val < counts.val.length := by scalar_tac
      exact ⟨o,rfl,by omega, he'⟩
  · exact ⟨hd, hl, he⟩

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

/-- The next edge fits the reservation for its own row, including when
a destination already occurred. -/
theorem ac_write_fits {apps : List Application} {i n : Nat} {a : Application}
    (get : apps[i]? = some a) (valid : a.applied.val < n) :
    (acSucc (apps.take i) n a.definition.val).length <
      (acSucc apps n a.definition.val).length := by
  have split : apps.take (i + 1) = apps.take i ++ [a] := by
    rw [List.take_add_one,get]; rfl
  have bound : (acSucc (apps.take (i + 1)) n a.definition.val).length ≤
      (acSucc apps n a.definition.val).length := by
    conv => rhs; rw [← List.take_append_drop (i + 1) apps]
    simp only [acSucc,List.filter_append,List.map_append,List.length_append]; omega
  rw [split,acSucc_snoc] at bound
  simpa [valid] using bound

theorem ac_loop1 (apps : Slice plan.occurrences.Application) (n : Usize)
    (hdef : ∀ a ∈ apps.val, a.definition.val < n.val) (succ : alloc.vec.Vec (alloc.vec.Vec Usize))
    (i : Usize) (hi : i.val ≤ apps.val.length)
    (hS : AcSuccRep n.val (acSucc (apps.val.take i.val) n.val) succ) :
    plan.scope.fill_successors_loop apps n succ i ⦃ out => AcSuccRep n.val (acSucc apps.val n.val) out ⦄ := by
  unfold plan.scope.fill_successors_loop
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec Usize) × Usize) =>
      apps.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ apps.val.length ∧
      AcSuccRep n.val (acSucc (apps.val.take q.2.val) n.val) q.1)
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    simp only at hj ho ⊢
    unfold plan.scope.fill_successors_loop.body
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
          have fits := ac_write_fits (n := n.val) ha (by scalar_tac)
          rw [← hwv,List.length_map] at fits
          exact lt_of_lt_of_le fits ((ac_length_acSucc_le ..).trans apps.property)
        obtain ⟨w1,push,hw1⟩ := spec_imp_exists (alloc.vec.Vec.push_spec w a.applied hwl)
        simp only [uncurry,push,bind_ok]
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
      exact ho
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
    plan.scope.successors (Direct.Insts.Lemma_irPlanPremisesTableBuffer _)
      (Direct.Insts.Lemma_irPlanPremisesTableBuffer _) rp apps () ⦃ r =>
      ∃ out, r = (.Ok (out,alloc.vec.Vec.new Usize),()) ∧
        AcSuccRep rp.definitions.val.length (acSucc apps.val rp.definitions.val.length) out ⦄ := by
  let n := alloc.vec.Vec.len rp.definitions
  obtain ⟨zero,counts,init,built,hl,_⟩ := ac_counts apps n hdef
  obtain ⟨emptyQueue,resetQueue,eqQueue⟩ := Lemma.Proofs.spec_imp_exists
    (alloc.vec.Vec.resize_spec core.clone.CloneUsize counts 0#usize 0#usize (by rfl))
  have q : emptyQueue = alloc.vec.Vec.new Usize := by
    apply alloc.vec.Vec.ext
    apply List.eq_nil_of_length_eq_zero
    simp [eqQueue,List.resize_length]
  obtain ⟨r,rows,succ0,rfl,hl0,he0⟩ := Lemma.Proofs.spec_imp_exists
    (ac_rows (T := Usize) counts.deref (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) (by simp))
  rw [deref_val,hl] at hl0
  have hrep0 : AcSuccRep n.val (acSucc (apps.val.take (0#usize).val) n.val) succ0 := by
    refine ⟨hl0, fun d hd => ?_⟩
    obtain ⟨w, hw⟩ : ∃ w, succ0.val[d]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact ⟨w, hw, by simp [he0 w (List.mem_of_getElem? hw), acSucc]⟩
  obtain ⟨out,fill,rep⟩ := Lemma.Proofs.spec_imp_exists (ac_loop1 apps n hdef succ0 0#usize (by simp) hrep0)
  simp only [plan.scope.successors,Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,bind_ok,
    uncurry,core.result.Result.Insts.CoreOpsTry.branch,← show n = alloc.vec.Vec.len rp.definitions from rfl,
    init,built,successor_rows,rows,reset,resetQueue,q,fill_successors,fill,spec_ok]
  exact ⟨out,rfl,rep⟩

end Lemma.Link
