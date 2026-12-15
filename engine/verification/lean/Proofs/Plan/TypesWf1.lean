module
public import Proofs.Plan.TypesElems

/-! Package PT-T: well-formed measures (`meas_wf`) and the definitions of a set (`all_defined`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-! ## Lists related item by item -/

theorem Tt_F2_get {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) (i : Nat) (b : β) (hb : m[i]? = some b) :
    ∃ a, l[i]? = some a ∧ R a b := by
  induction h generalizing i with
  | nil => simp at hb
  | cons hr _ ih =>
    cases i with
    | zero => simp at hb; subst hb; exact ⟨_, rfl, hr⟩
    | succ i => exact ih i (by simpa using hb)

theorem Tt_F2_get' {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) (i : Nat) (a : α) (ha : l[i]? = some a) :
    ∃ b, m[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at ha
  | cons hr _ ih =>
    cases i with
    | zero => simp at ha; subst ha; exact ⟨_, rfl, hr⟩
    | succ i => exact ih i (by simpa using ha)

theorem Tt_F2_all {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {P : α → Prop} {Q : β → Prop} (hPQ : ∀ a b, R a b → (P a ↔ Q b)) :
    (∀ a ∈ l, P a) ↔ ∀ b ∈ m, Q b := by
  induction h with
  | nil => simp
  | cons hr _ ih => simp [hPQ _ _ hr, ih]

/-! ## The measures of a program -/

theorem Tt_meas_own {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P) (m : Nat) :
    rp.measures.val[m]? = some .Own ↔ P.measures[m]? = some .own := by
  constructor
  · intro h
    obtain ⟨s, hs, hr⟩ := Tt_F2_get' hP.2.1 m _ h
    cases s with
    | own => exact hs
    | derived fs => exact absurd hr id
  · intro h
    obtain ⟨r, hr, hrep⟩ := Tt_F2_get hP.2.1 m _ h
    cases r with
    | Own => exact hr
    | Derived fs => exact absurd hrep id

theorem Tt_meas_len {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P) :
    rp.measures.val.length = P.measures.length := hP.2.1.length_eq

theorem Tt_defs_len {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P) :
    rp.definitions.val.length = P.definitions.length := hP.1.length_eq

/-! ## `all_defined` -/

theorem Tt_all_defined (program : ir.program.Program) (s : Slice Usize) :
    plan.types.all_defined program s ⦃ r => r = true ↔
      ∀ x ∈ s.val, x.val < program.definitions.val.length ⦄ := by
  unfold plan.types.all_defined plan.types.all_defined_loop plan.types.all_defined_loop.body
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => s.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ s.val.length ∧
      (q.1 = true ↔ ∀ k (hk : k < q.2.val) (hk' : k < s.val.length),
        s.val[k].val < program.definitions.val.length))
  · rintro ⟨ok1, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    split_ifs with hok hl
    · have hs : i.val < s.val.length := by have := Slice.len_val s; scalar_tac
      step as ⟨y, hy⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi']
      have hy' : s.val[i.val] = y := hy.symm
      constructor
      · intro h1 k hk hk'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · exact (h.mp hok) k hlt hk'
        · subst heq
          rw [hy']
          simpa using h1
      · intro h1
        have := h1 i.val (by omega) hs
        rw [hy'] at this
        simpa using this
    · simp only [spec_ok]
      have : i.val = s.val.length := by have := Slice.len_val s; scalar_tac
      rw [this] at h
      constructor
      · intro hx y hy
        obtain ⟨j, hj⟩ := List.getElem_of_mem hy
        rw [← hj.2]; exact (h.mp hok) j hj.1 hj.1
      · intro hx
        exact h.mpr fun k _ hk' => hx _ (List.getElem_mem hk')
    · simp only [spec_ok]
      constructor
      · intro hx; exact absurd hx hok
      · intro hx
        exfalso; apply hok
        exact h.mpr fun k _ hk' => hx _ (List.getElem_mem hk')
  · refine ⟨by simp, ?_⟩
    simp

/-! ## `meas_wf` -/

/-- What `meas_wf` asks of one exponent of a dimension. -/
def Tt_goodDim (rp : ir.program.Program) (p : Usize × I64) : Prop :=
  p.1.val < rp.measures.val.length ∧ rp.measures.val[p.1.val]? = some .Own ∧
    -1024 ≤ p.2.val ∧ p.2.val ≤ 1024

theorem Tt_meas_test (program : ir.program.Program) (p : Usize) (hp : I64) :
    (if p < alloc.vec.Vec.len program.measures then do
        let md ← alloc.vec.Vec.index_usize program.measures p
        let b ←
          match md with
          | ir.program.MeasureDecl.Own => ok true
          | ir.program.MeasureDecl.Derived _ => ok false
        if b = true then
          if (-1024)#i64 ≤ hp then ok (decide (hp ≤ 1024#i64)) else ok false
        else ok false
      else ok false) ⦃ b => b = true ↔ Tt_goodDim program (p, hp) ⦄ := by
  by_cases hm : p < alloc.vec.Vec.len program.measures
  · have hm' : p.val < program.measures.val.length := by simpa using hm
    simp only [hm, ↓reduceIte]
    step as ⟨md, hmd⟩
    cases md with
    | Own =>
      simp only [Std.bind_ok, ↓reduceIte]
      by_cases h1 : (-1024)#i64 ≤ hp
      · simp only [h1, ↓reduceIte, spec_ok]
        have h2 : (-1024 : Int) ≤ hp.val := by scalar_tac
        simp only [Tt_goodDim, decide_eq_true_eq]
        have : program.measures.val[p.val]? = some .Own := by
          rw [List.getElem?_eq_getElem hm', ← hmd]
        constructor
        · intro h3
          exact ⟨hm', this, h2, by scalar_tac⟩
        · intro h3; scalar_tac
      · simp only [h1, ↓reduceIte, spec_ok]
        simp only [Tt_goodDim]
        constructor
        · intro h; exact absurd h (by simp)
        · intro h; exfalso; apply h1; scalar_tac
    | Derived fs =>
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, spec_ok]
      simp only [Tt_goodDim]
      constructor
      · intro h; exact absurd h (by simp)
      · intro h
        have : program.measures.val[p.val]? = some .Own := h.2.1
        rw [List.getElem?_eq_getElem hm', ← hmd] at this
        exact absurd (Option.some.inj this) (by simp)
  · have hm' : ¬ p.val < program.measures.val.length := by simpa using hm
    simp only [hm, ↓reduceIte, spec_ok]
    simp only [Tt_goodDim]
    constructor
    · intro h; exact absurd h (by simp)
    · intro h; exact absurd h.1 hm'

theorem Tt_meas_wf_loop (program : ir.program.Program) (d : alloc.vec.Vec (Usize × I64))
    (ok1 : Bool) :
    plan.types.meas_wf_loop program d ok1 0#usize ⦃ r => r = true ↔
      (ok1 = true ∧ ∀ p ∈ d.val, Tt_goodDim program p) ⦄ := by
  unfold plan.types.meas_wf_loop plan.types.meas_wf_loop.body
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => d.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ d.val.length ∧
      (q.1 = true ↔ (ok1 = true ∧ ∀ k (hk : k < q.2.val) (hk' : k < d.val.length),
        Tt_goodDim program d.val[k])))
  · rintro ⟨ok2, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    split_ifs with hok hl
    · have hs : i.val < d.val.length := by simpa using hl
      step as ⟨p, hp, hpe⟩
      step with Tt_meas_test program p hp as ⟨ok3, hok3⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi']
      have hdi : d.val[i.val] = (p, hp) := hpe.symm
      constructor
      · intro h3
        refine ⟨(h.mp hok).1, fun k hk hk' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · exact (h.mp hok).2 k hlt hk'
        · subst heq
          rw [hdi]; exact hok3.mp h3
      · rintro ⟨h4, h5⟩
        apply hok3.mpr
        have := h5 i.val (by omega) hs
        rwa [hdi] at this
    · simp only [spec_ok]
      have : i.val = d.val.length := by have := hl; simp at this; omega
      rw [this] at h
      constructor
      · intro hx
        obtain ⟨h1, h2⟩ := h.mp hx
        exact ⟨h1, fun q hq => by
          obtain ⟨j, hj⟩ := List.getElem_of_mem hq
          rw [← hj.2]; exact h2 j hj.1 hj.1⟩
      · rintro ⟨h1, h2⟩
        exact h.mpr ⟨h1, fun k _ hk' => h2 _ (List.getElem_mem hk')⟩
    · simp only [spec_ok]
      constructor
      · intro hx; exact absurd hx hok
      · rintro ⟨h1, h2⟩
        exfalso; apply hok
        exact h.mpr ⟨h1, fun k _ hk' => h2 _ (List.getElem_mem hk')⟩
  · refine ⟨by simp, ?_⟩
    simp

end Lemma.Link
