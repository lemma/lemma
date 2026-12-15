module
public import Proofs.Plan.PremisesFixpoint

/-! `Facts.request_rows` and `Facts.request_makes`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

/-- A member that is open to the request is a list of the rows of `d`. -/
def PremRows (rp : ir.program.Program) (o : List (alloc.vec.Vec Bool)) (d : Nat) (e m : Nat) : Prop :=
  PremOn o e m ∧ PremRowsAt rp e m = some d

theorem PremRequestInner_spec (rp : ir.program.Program)
    (v : alloc.vec.Vec (alloc.vec.Vec Bool)) (hS : PremShape rp v.val) (d e : Usize)
    (rd : ir.program.Definition) (hrd : rp.definitions.val[e.val]? = some rd) :
    plan.premises.Facts.request_rows_loop0_loop0 v rp d false e 0#usize ⦃ r =>
      r.1 = rp ∧ (r.2 = true ↔ ∃ m, PremRows rp v.val d.val e.val m) ⦄ := by
  unfold plan.premises.Facts.request_rows_loop0_loop0
    plan.premises.Facts.request_rows_loop0_loop0.body
  obtain ⟨ve, hve, hvel⟩ := hS.2 e.val rd hrd
  apply loop.spec_decr_nat
    (measure := fun (q : ir.program.Program × Bool × Usize) => rd.members.val.length - q.2.2.val)
    (inv := fun q => q.1 = rp ∧ q.2.2.val ≤ rd.members.val.length ∧
      (q.2.1 = true ↔ ∃ m, m < q.2.2.val ∧ PremRows rp v.val d.val e.val m))
  · rintro ⟨pr, found, m⟩ ⟨hpr, hm, h⟩
    simp only at hpr hm h ⊢
    subst pr
    by_cases hf : found = true
    · simp only [hf, ↓reduceIte, spec_ok]
      obtain ⟨j, _, hj⟩ := h.mp hf
      exact ⟨trivial, fun _ => ⟨j, hj⟩, fun _ => trivial⟩
    · have hff : found = false := Bool.eq_false_iff.mpr hf
      subst hff
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hvb : e.val < v.val.length := hS.1 ▸ (PremIndex_of_getElem? hrd).1
      step as ⟨v1, hv1⟩
      have hv1' : v1 = ve := by rw [hv1]; exact (PremIndex_of_getElem? hve).2
      subst hv1'
      by_cases hlt : m < alloc.vec.Vec.len v1
      · have hms : m.val < rd.members.val.length := by
          have : m.val < v1.val.length := hlt
          omega
        simp only [hlt, ↓reduceIte]
        step as ⟨b, hb⟩
        by_cases hbt : b = true
        · simp only [hbt, ↓reduceIte]
          step as ⟨d1, hd1⟩
          have e1 : d1 = rd := by rw [hd1]; exact (PremIndex_of_getElem? hrd).2
          subst e1
          step as ⟨m1, hm1⟩
          step with PremRowsOf_spec m1.ty as ⟨o, ho⟩
          have hrm : d1.members.val[m.val]? = some m1 := by
            rw [hm1, List.getElem?_eq_getElem hms]
          have hon : PremOn v.val e.val m.val :=
            ⟨v1, hve, by rw [List.getElem?_eq_getElem (by omega), ← hb]; exact congrArg some hbt⟩
          have hrows : PremRowsAt rp e.val m.val = (PremRowsOf m1.ty).map (·.val) := by
            simp [PremRowsAt, hrd, hrm]
          have hxe : ∀ x : Bool, (x = true ↔ PremRowsAt rp e.val m.val = some d.val) →
              ∀ m' : Usize, m'.val = m.val + 1 →
              (m'.val ≤ d1.members.val.length ∧
                (x = true ↔ ∃ j, j < m'.val ∧ PremRows rp v.val d.val e.val j)) := by
            intro x hxx m' hm'
            refine ⟨by omega, ?_⟩
            rw [hm']
            constructor
            · intro hxt
              exact ⟨m.val, by omega, hon, hxx.mp hxt⟩
            · rintro ⟨j, hj, hjr⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | heq
              · exact absurd (h.mpr ⟨j, hlt', hjr⟩) (by simp)
              · subst heq; exact hxx.mpr hjr.2
          cases o with
          | none =>
            simp only
            step as ⟨m', hm'⟩
            have := hxe false (by
              rw [hrows]; have : PremRowsOf m1.ty = none := ho.symm
              simp [this]) m' hm'
            exact ⟨this.1, this.2, by omega⟩
          | some y =>
            simp only
            step as ⟨m', hm'⟩
            have := hxe (decide (y = d)) (by
              rw [hrows]
              have : PremRowsOf m1.ty = some y := ho.symm
              simp only [this, Option.map_some, Option.some.injEq, decide_eq_true_eq]
              constructor
              · intro h1; rw [h1]
              · intro h1; exact UScalar.eq_of_val_eq h1) m' hm'
            exact ⟨this.1, this.2, by omega⟩
        · have hbf : b = false := Bool.eq_false_iff.mpr hbt
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          step as ⟨m', hm'⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hm']
          constructor
          · intro hh; exact absurd hh (by simp)
          · rintro ⟨j, hj, hjr⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | heq
            · exact absurd (h.mpr ⟨j, hlt', hjr⟩) (by simp)
            · subst heq
              obtain ⟨w, hw, hw2⟩ := hjr.1
              rw [hve] at hw
              have := Option.some.inj hw
              subst this
              rw [List.getElem?_eq_getElem (by omega), ← hb] at hw2
              exact absurd (Option.some.inj hw2) (by simp [hbf])
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hmm : m.val = rd.members.val.length := by
          have : ¬ m.val < v1.val.length := hlt
          omega
        refine ⟨trivial, ?_⟩
        rw [h]
        constructor
        · rintro ⟨j, hj, hjr⟩; exact ⟨j, hjr⟩
        · rintro ⟨j, hjr⟩
          obtain ⟨w, hw, hw2⟩ := hjr.1
          rw [hve] at hw
          have := Option.some.inj hw
          subst this
          exact ⟨j, by have := (PremIndex_of_getElem? hw2).1; omega, hjr⟩
  · refine ⟨rfl, by simp, by simp⟩
    
theorem PremRequestRows_spec (rp : ir.program.Program) (F : plan.premises.Facts)
    (hS : PremShape rp F.open.val) (d : Usize) :
    plan.premises.Facts.request_rows F rp d ⦃ r =>
      r = true ↔ ∃ e m, PremRows rp F.open.val d.val e m ⦄ := by
  unfold plan.premises.Facts.request_rows plan.premises.Facts.request_rows_loop0
    plan.premises.Facts.request_rows_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : ir.program.Program × Bool × Usize) => F.open.val.length - q.2.2.val)
    (inv := fun q => q.1 = rp ∧ q.2.2.val ≤ F.open.val.length ∧
      (q.2.1 = true ↔ ∃ e m, e < q.2.2.val ∧ PremRows rp F.open.val d.val e m))
  · rintro ⟨pr, found, e⟩ ⟨hpr, he, h⟩
    simp only at hpr he h ⊢
    subst pr
    by_cases hf : found = true
    · simp only [hf, ↓reduceIte, spec_ok]
      obtain ⟨a, b, _, hab⟩ := h.mp hf
      exact ⟨fun _ => ⟨a, b, hab⟩, fun _ => trivial⟩
    · have hff : found = false := Bool.eq_false_iff.mpr hf
      subst hff
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : e < alloc.vec.Vec.len F.open
      · have hes : e.val < F.open.val.length := hlt
        have hed : e.val < rp.definitions.val.length := hS.1 ▸ hes
        obtain ⟨rd, hrd⟩ : ∃ rd, rp.definitions.val[e.val]? = some rd :=
          ⟨_, List.getElem?_eq_getElem hed⟩
        simp only [hlt, ↓reduceIte]
        step with PremRequestInner_spec rp F.open hS d e rd hrd as ⟨pr', found', hpr', hfound'⟩
        step as ⟨e', he'⟩
        refine ⟨hpr', by omega, ?_, by omega⟩
        rw [he']
        constructor
        · intro hh
          obtain ⟨m, hm⟩ := hfound'.mp hh
          exact ⟨e.val, m, by omega, hm⟩
        · rintro ⟨a, b, ha, hab⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt' | heq
          · exact absurd (h.mpr ⟨a, b, hlt', hab⟩) (by simp)
          · subst heq; exact hfound'.mpr ⟨b, hab⟩
      · simp only [hlt, ↓reduceIte, spec_ok]
        have : e.val = F.open.val.length := by
          have : ¬ e.val < F.open.val.length := hlt
          omega
        constructor
        · intro hh; exact absurd hh (by simp)
        · rintro ⟨a, b, hab⟩
          have := (PremIndex_of_getElem? hab.1.choose_spec.1).1
          exact absurd (h.mpr ⟨a, b, by omega, hab⟩) (by simp)
  · exact ⟨rfl, by simp, by simp⟩

theorem PremRequestMakes_spec (rp : ir.program.Program) (F : plan.premises.Facts)
    (hS : PremShape rp F.open.val) (d : Usize) :
    plan.premises.Facts.request_makes F rp d ⦃ r =>
      r = true ↔ d = rp.root ∨ ∃ e m, PremRows rp F.open.val d.val e m ⦄ := by
  unfold plan.premises.Facts.request_makes
  by_cases h : d = rp.root
  · simp [h]
  · simp only [h, ↓reduceIte, false_or]
    exact PremRequestRows_spec rp F hS d

end Lemma.Link
