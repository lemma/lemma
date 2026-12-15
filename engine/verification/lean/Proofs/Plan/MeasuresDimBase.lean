module
public import Proofs.Plan.MeasuresWideSpec
public import Specification.Link.Static
public import Specification.Ir.Representable

/-! Package PM-C: the small functions that `dim_wide` calls (`engine/src/core/plan/measures.rs`,
`engine/src/core/plan/types.rs`): the factors of a measure, `position`, `contains`, `single`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

theorem mvec_at {T : Type} {v : alloc.vec.Vec T} (i : Usize) {x : T} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x := by
  rw [alloc.vec.Vec.index_slice_index]
  simp [alloc.vec.Vec.index_usize, h]

theorem mslice_at {T : Type} {v : Slice T} (i : Usize) {x : T} (h : v.val[i.val]? = some x) :
    Slice.index_usize v i = ok x := by
  simp [Slice.index_usize, h]

theorem dim_usize_max (hp : Platform64) : Usize.max = 2 ^ 64 - 1 := by
  unfold Platform64 at hp
  simp [Usize.max, Usize.numBits, hp]

theorem nd_len {l : List Usize} {n : Nat} (h : (l.map (·.val)).Nodup) (hl : ∀ x ∈ l, x.val < n) :
    l.length ≤ n := by
  have h1 : (l.map (·.val)).toFinset ⊆ Finset.range n := by
    intro y hy
    simp only [List.mem_toFinset, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact Finset.mem_range.mpr (hl x hx)
  have := Finset.card_le_card h1
  rw [List.toFinset_card_of_nodup h] at this
  simpa using this

/-- The measures of the Rust program are those of the Lean program. -/
theorem meas_len {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P) :
    rp.measures.val.length = P.measures.length := h.2.1.length_eq

theorem meas_get {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P) {m : Nat}
    {pm : MeasureDecl} (hm : P.measures[m]? = some pm) :
    ∃ md, rp.measures.val[m]? = some md ∧ MeasureDeclRep md pm := by
  have hf := h.2.1
  rw [List.forall₂_iff_get] at hf
  obtain ⟨hl, hr⟩ := hf
  have hlt : m < P.measures.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hm
    exact absurd hm (by simp)
  have hlt' : m < rp.measures.val.length := by omega
  refine ⟨rp.measures.val[m], by simp, ?_⟩
  have := hr m hlt' hlt
  have hp : pm = P.measures[m] := by
    have : P.measures[m]? = some P.measures[m] := by simp
    rw [this] at hm
    exact (Option.some.inj hm).symm
  subst hp
  simpa using this

theorem meas_none {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P) {m : Nat}
    (hm : P.measures[m]? = none) : rp.measures.val[m]? = none := by
  rw [List.getElem?_eq_none_iff] at hm ⊢
  rw [meas_len h]
  exact hm

/-- The number of factors of a measure of the program: none for an own measure or another one. -/
def fcount (P : Program) (m : Nat) : Nat :=
  match P.measures[m]? with
  | some (.derived fs) => fs.length
  | _ => 0

theorem factor_count_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (m : Usize) : plan.measures.factor_count rp m ⦃ c => c.val = fcount P m.val ⦄ := by
  unfold plan.measures.factor_count
  have hl : (alloc.vec.Vec.len rp.measures).val = rp.measures.val.length := by simp
  by_cases hm : m.val < rp.measures.val.length
  · have hlt : m < alloc.vec.Vec.len rp.measures := by scalar_tac
    simp only [hlt, ↓reduceIte]
    have hlt2 : m.val < P.measures.length := by rw [← meas_len h]; exact hm
    obtain ⟨md, hmd, hr⟩ := meas_get h (m := m.val) (pm := P.measures[m.val]) (by simp)
    rw [mvec_at m hmd]
    simp only [bind_ok]
    cases md with
    | Own =>
      cases hp : P.measures[m.val] with
      | own => simp [fcount, hlt2, hp, spec_ok]
      | derived fs => rw [hp] at hr; exact absurd hr (by simp [MeasureDeclRep])
    | Derived fs =>
      cases hp : P.measures[m.val] with
      | own => rw [hp] at hr; exact absurd hr (by simp [MeasureDeclRep])
      | derived gs =>
        rw [hp] at hr
        have := hr.length_eq
        simp [fcount, hlt2, hp, spec_ok, this]
  · have hnl : ¬ m < alloc.vec.Vec.len rp.measures := by scalar_tac
    simp only [hnl, ↓reduceIte, spec_ok]
    have : P.measures[m.val]? = none := by
      rw [List.getElem?_eq_none_iff, ← meas_len h]; omega
    simp [fcount, this]

theorem factor_measure_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (m j : Usize) (hj : j.val < fcount P m.val) :
    plan.measures.factor_measure rp m j ⦃ f => ∃ fs x, P.measures[m.val]? = some (.derived fs) ∧
      fs[j.val]? = some x ∧ NatRep f x.1 ⦄ := by
  unfold plan.measures.factor_measure
  cases hp : P.measures[m.val]? with
  | none => simp [fcount, hp] at hj
  | some pm =>
    obtain ⟨md, hmd, hr⟩ := meas_get h hp
    rw [mvec_at m hmd]
    simp only [bind_ok]
    cases pm with
    | own => simp [fcount, hp] at hj
    | derived fs =>
      simp only [fcount, hp] at hj
      cases md with
      | Own => exact absurd hr (by simp [MeasureDeclRep])
      | Derived v =>
        have hf := hr
        simp only [MeasureDeclRep] at hf
        have hjv : j.val < v.val.length := by rw [hf.length_eq]; exact hj
        obtain ⟨p, hpv⟩ : ∃ p, v.val[j.val]? = some p := ⟨v.val[j.val], by simp [hjv]⟩
        dsimp only
        rw [mvec_at j hpv]
        have hrel := (List.forall₂_iff_get.mp hf).2 j.val hjv hj
        have hpe : p = v.val[j.val] := by simpa [hjv] using hpv.symm
        have hrel' : NatRep p.1 fs[j.val].1 ∧ IntRep p.2 fs[j.val].2 := by rw [hpe]; simpa using hrel
        obtain ⟨pa, pb⟩ := p
        simp only [bind_ok]
        show (ok pa : Result Usize) ⦃ f => ∃ fs_1 x, some (MeasureDecl.derived fs) = some (MeasureDecl.derived fs_1) ∧ fs_1[j.val]? = some x ∧ NatRep f x.1 ⦄
        simp only [spec_ok]
        exact ⟨fs, fs[j.val], rfl, by simp [hj], hrel'.1⟩

theorem factor_exponent_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (m j : Usize) (hj : j.val < fcount P m.val) :
    plan.measures.factor_exponent rp m j ⦃ z => ∃ fs x, P.measures[m.val]? = some (.derived fs) ∧
      fs[j.val]? = some x ∧ IntRep z x.2 ⦄ := by
  unfold plan.measures.factor_exponent
  cases hp : P.measures[m.val]? with
  | none => simp [fcount, hp] at hj
  | some pm =>
    obtain ⟨md, hmd, hr⟩ := meas_get h hp
    rw [mvec_at m hmd]
    simp only [bind_ok]
    cases pm with
    | own => simp [fcount, hp] at hj
    | derived fs =>
      simp only [fcount, hp] at hj
      cases md with
      | Own => exact absurd hr (by simp [MeasureDeclRep])
      | Derived v =>
        have hf := hr
        simp only [MeasureDeclRep] at hf
        have hjv : j.val < v.val.length := by rw [hf.length_eq]; exact hj
        obtain ⟨p, hpv⟩ : ∃ p, v.val[j.val]? = some p := ⟨v.val[j.val], by simp [hjv]⟩
        dsimp only
        rw [mvec_at j hpv]
        have hrel := (List.forall₂_iff_get.mp hf).2 j.val hjv hj
        have hpe : p = v.val[j.val] := by simpa [hjv] using hpv.symm
        have hrel' : NatRep p.1 fs[j.val].1 ∧ IntRep p.2 fs[j.val].2 := by rw [hpe]; simpa using hrel
        obtain ⟨pa, pb⟩ := p
        simp only [bind_ok]
        show (ok pb : Result I64) ⦃ z => ∃ fs_1 x, some (MeasureDecl.derived fs) = some (MeasureDecl.derived fs_1) ∧ fs_1[j.val]? = some x ∧ IntRep z x.2 ⦄
        simp only [spec_ok]
        exact ⟨fs, fs[j.val], rfl, by simp [hj], hrel'.2⟩

theorem is_own_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P) (m : Usize) :
    plan.measures.is_own rp m ⦃ b => b = true ↔ P.measures[m.val]? = some .own ⦄ := by
  unfold plan.measures.is_own
  by_cases hm : m.val < rp.measures.val.length
  · have hlt : m < alloc.vec.Vec.len rp.measures := by scalar_tac
    simp only [hlt, ↓reduceIte]
    have hlt2 : m.val < P.measures.length := by rw [← meas_len h]; exact hm
    obtain ⟨md, hmd, hr⟩ := meas_get h (m := m.val) (pm := P.measures[m.val]) (by simp)
    rw [mvec_at m hmd]
    simp only [bind_ok]
    cases md with
    | Own =>
      cases hp : P.measures[m.val] with
      | own => simp [hlt2, hp, spec_ok]
      | derived fs => rw [hp] at hr; exact absurd hr (by simp [MeasureDeclRep])
    | Derived fs =>
      cases hp : P.measures[m.val] with
      | own => rw [hp] at hr; exact absurd hr (by simp [MeasureDeclRep])
      | derived gs => simp [hlt2, hp, spec_ok]
  · have hnl : ¬ m < alloc.vec.Vec.len rp.measures := by scalar_tac
    simp only [hnl, ↓reduceIte, spec_ok]
    have : P.measures[m.val]? = none := by
      rw [List.getElem?_eq_none_iff, ← meas_len h]; omega
    simp [this]

end Lemma.Link.Meas
