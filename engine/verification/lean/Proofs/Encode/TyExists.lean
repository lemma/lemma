module
public import Proofs.Encode.Numbers
public import Mathlib.Data.Finset.Sort
public import Proofs.CommonRust
public import Proofs.Plan.TypingMachineFun

/-! The Rust types that stand for the Lean types (`TyRep`): for every type that is `Named` and
`Counted` there is one, which is built here by total functions, and what a Rust type stands for is
a function of it. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-! ## Total constructors of the Rust numbers and vectors -/

/-- The `usize` of a number that is one, zero of another. -/
noncomputable def uz (k : ℕ) : Usize :=
  if h : k ≤ Usize.max then UScalar.ofNatCore k (by scalar_tac)
  else UScalar.ofNatCore 0 (by scalar_tac)

theorem uz_val {k : ℕ} (h : k < nameLimit) : (uz k).val = k := by
  have h' : k ≤ Usize.max := by simp only [nameLimit] at h; scalar_tac
  simp [uz, h']

/-- The value of a target-word annotation survives encoding. -/
theorem uz_val_word {k : ℕ} (h : k < wordLimit) : (uz k).val = k := by
  have h' : k ≤ Usize.max := by rw [usize_max_word]; omega
  simp [uz, h']

theorem uz_natRep {k : ℕ} (h : k < nameLimit) : NatRep (uz k) k := ⟨uz_val h, h⟩

/-- The `i64` of an integer that fits one, zero of another. -/
noncomputable def iz (z : ℤ) : I64 :=
  if h : -(2 ^ 63 : ℤ) ≤ z ∧ z < 2 ^ 63 then IScalar.ofInt z (by obtain ⟨a, b⟩ := h; scalar_tac)
  else IScalar.ofInt 0 (by scalar_tac)

theorem iz_val {z : ℤ} (h : -(2 ^ 63 : ℤ) ≤ z ∧ z < 2 ^ 63) : (iz z).val = z := by
  unfold iz
  split_ifs
  exact IScalar.ofInt_val_eq _

theorem iz_intRep {z : ℤ} (h : Exponent z) : IntRep (iz z) z := by
  have h1 : -2147483648 < z := by simpa [Exponent, exponentLimit] using h.1
  have h2 : z < 2147483648 := by simpa [Exponent, exponentLimit] using h.2
  exact ⟨iz_val ⟨by omega, by omega⟩, h⟩

/-- The `Vec` of a list that fits one, the empty one of another. -/
noncomputable def vecOf {α : Type} (l : List α) : alloc.vec.Vec α :=
  if h : l.length ≤ Usize.max then mkVec l h else mkVec [] (by simp)

theorem vecOf_val_le {α : Type} {l : List α} (h : l.length ≤ Usize.max) : (vecOf l).val = l := by
  simp [vecOf, h]

theorem vecOf_val {α : Type} {l : List α} (h : l.length < nameLimit) : (vecOf l).val = l :=
  vecOf_val_le (length_le_max h)

/-! ## Sets and dimensions -/

/-- The sorted `Vec` of a set of numbers. -/
noncomputable def encSet (s : Finset ℕ) : alloc.vec.Vec Usize := vecOf ((s.sort (· ≤ ·)).map uz)

theorem encSet_ids {s : Finset ℕ} (hn : ∀ d ∈ s, d < nameLimit) (hc : s.card < nameLimit) :
    ids (encSet s) = s.sort (· ≤ ·) := by
  have hl : ((s.sort (· ≤ ·)).map uz).length < nameLimit := by simpa using hc
  unfold ids
  rw [encSet, vecOf_val hl, List.map_map]
  conv_rhs => rw [← List.map_id (s.sort (· ≤ ·))]
  apply List.map_congr_left
  intro a ha
  exact uz_val (hn a ((Finset.mem_sort _).mp ha))

theorem setRep_enc {s : Finset ℕ} {B : ℕ} (hn : ∀ d ∈ s, d < nameLimit) (hc : s.card < nameLimit)
    (hb : ∀ d ∈ s, d ≤ B) (hw : LabelRoom B) : SetRep (encSet s) s := by
  rw [SetRep, encSet_ids hn hc]
  refine ⟨(Finset.sortedLT_sort s).pairwise, fun x hx => ?_, ?_⟩
  · have hx := (Finset.mem_sort _).mp hx
    exact (hw x (hb x hx) (hn x hx)).trans_le measureLimit_le_nodeLimit
  exact (Finset.sort_toFinset s _).symm

/-- The dimension as a `Vec` of measures and exponents. -/
noncomputable def encDim (d : Dimension) : alloc.vec.Vec (Usize × I64) :=
  vecOf ((d.support.sort (· ≤ ·)).map fun m => (uz m, iz (d m)))

theorem find_self (l : List ℕ) (m : ℕ) (h : m ∈ l) : l.find? (fun x => x == m) = some m := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases hx : x = m
    · subst hx; simp
    · have : m ∈ l := by simpa [Ne.symm hx] using h
      simp [hx, ih this]

theorem find_enc (l : List ℕ) (hl : ∀ x ∈ l, x < nameLimit) (f : ℕ → I64) (m : ℕ) :
    (l.map fun x => (uz x, f x)).find? (fun p => p.1.val == m) =
      (l.find? (fun x => x == m)).map fun x => (uz x, f x) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := uz_val (hl x (by simp))
    have ih' := ih (fun y hy => hl y (by simp [hy]))
    by_cases h : x = m
    · subst h; simp [hx]
    · simp [hx, h, ih']

theorem dimRep_enc {d : Dimension} {B : ℕ} (hn : ∀ m ∈ d.support, m < nameLimit) (hf : d.Fits64)
    (hc : d.support.card < nameLimit) (hb : ∀ m ∈ d.support, m ≤ B) (hw : LabelRoom B) :
    DimRep (encDim d) d := by
  have hl : ((d.support.sort (· ≤ ·)).map fun m => (uz m, iz (d m))).length < nameLimit := by
    simpa using hc
  have hmem : ∀ m ∈ d.support.sort (· ≤ ·), m < nameLimit := fun m hm =>
    hn m ((Finset.mem_sort _).mp hm)
  unfold DimRep DimListRep
  rw [encDim, vecOf_val hl]
  refine ⟨?_, ?_, ?_⟩
  · have : (((d.support.sort (· ≤ ·)).map fun m => (uz m, iz (d m))).map (·.1.val)) =
        d.support.sort (· ≤ ·) := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (d.support.sort (· ≤ ·))]
      apply List.map_congr_left
      intro a ha
      exact uz_val (hmem a ha)
    rw [this]
    exact (Finset.sortedLT_sort d.support).pairwise
  · intro p hp
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
    refine ⟨by
      rw [uz_val (hmem m hm)]
      exact hw m (hb m ((Finset.mem_sort _).mp hm)) (hmem m hm), ?_⟩
    rw [iz_val (hf m)]
    exact Finsupp.mem_support_iff.mp ((Finset.mem_sort _).mp hm)
  · intro m
    by_cases hm : m ∈ d.support
    · have hmm : m ∈ d.support.sort (· ≤ ·) := (Finset.mem_sort _).mpr hm
      rw [find_enc _ hmem, find_self _ _ hmm]
      simp [iz_val (hf m)]
    · have hmm : m ∉ d.support.sort (· ≤ ·) := fun h => hm ((Finset.mem_sort _).mp h)
      rw [find_enc _ hmem]
      have : (d.support.sort (· ≤ ·)).find? (fun x => x == m) = none := by
        rw [List.find?_eq_none]
        intro x hx
        simp only [beq_iff_eq]
        rintro rfl
        exact hmm hx
      rw [this]
      simpa using Finsupp.notMem_support_iff.mp hm

/-! ## Lists that are represented -/

theorem forall₂_enc {α β : Type} {R : α → β → Prop} {f : β → α} {l : List β}
    (h : ∀ x ∈ l, R (f x) x) : List.Forall₂ R (l.map f) l := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .cons (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-! ## Types -/

noncomputable def encMeas : Meas → ir.syntax.Meas
  | .ratio => .Ratio
  | .dimension d => .Dimension (encDim d)

noncomputable def encRangeOf : RangeOf → ir.syntax.RangeOf
  | .number => .Number
  | .measure m => .Measure (encMeas m)

noncomputable def encPart : Part → ir.syntax.Part
  | .boolean => .Boolean
  | .number => .Number
  | .text => .Text
  | .measure m => .Measure (encMeas m)

noncomputable def encKeyPart : KeyPart → ir.syntax.KeyPart
  | .plain p => .Plain (encPart p)
  | .range p => .Range (encPart p)

noncomputable def encElem : Elem → ir.syntax.Elem
  | .boolean => .Boolean
  | .number => .Number
  | .text => .Text
  | .measure m => .Measure (encMeas m)
  | .range r => .Range (encRangeOf r)
  | .inst s => .Inst (encSet s)
  | .row d => .Row (uz d)

noncomputable def encTy : Ty → ir.syntax.Ty
  | .elem e => .Elem (encElem e)
  | .list e => .List (encElem e)
  | .keyed s ps => .Keyed (encSet s) (vecOf (ps.map encKeyPart))

theorem measRep_enc {m : Meas} {B : ℕ} (hn : m.Named) (hc : m.Counted) (hb : m.Below B) (hw : LabelRoom B) :
    MeasRep (encMeas m) m := by
  cases m with
  | ratio => exact trivial
  | dimension d => exact dimRep_enc hn.1 hn.2 hc hb hw

theorem rangeOfRep_enc {r : RangeOf} {B : ℕ} (hn : r.Named) (hc : r.Counted)
    (hb : r.Below B) (hw : LabelRoom B) :
    RangeOfRep (encRangeOf r) r := by
  cases r with
  | number => exact trivial
  | measure m => exact measRep_enc hn hc hb hw

theorem partRep_enc {p : Part} {B : ℕ} (hn : p.Named) (hc : p.Counted) (hb : p.Below B) (hw : LabelRoom B) :
    PartRep (encPart p) p := by
  cases p with
  | boolean => exact trivial
  | number => exact trivial
  | text => exact trivial
  | measure m => exact measRep_enc hn hc hb hw

theorem keyPartRep_enc {p : KeyPart} {B : ℕ} (hn : p.Named) (hc : p.Counted)
    (hb : p.Below B) (hw : LabelRoom B) :
    KeyPartRep (encKeyPart p) p := by
  cases p with
  | plain h => exact partRep_enc hn hc hb hw
  | range h => exact partRep_enc hn hc hb hw

theorem elemRep_enc {e : Elem} {B : ℕ} (hn : e.Named) (hc : e.Counted) (hb : e.Below B) (hw : LabelRoom B) :
    ElemRep (encElem e) e := by
  cases e with
  | boolean => exact trivial
  | number => exact trivial
  | text => exact trivial
  | measure m => exact measRep_enc hn hc hb hw
  | range r => exact rangeOfRep_enc hn hc hb hw
  | inst s => exact setRep_enc hn hc hb hw
  | row d => exact ⟨uz_val hn, (hw d hb hn).trans_le measureLimit_le_nodeLimit⟩

theorem tyRep_enc {t : Ty} {B : ℕ} (hn : t.Named) (hc : t.Counted) (hb : t.Below B) (hw : LabelRoom B) :
    TyRep (encTy t) t := by
  cases t with
  | elem e => exact elemRep_enc hn hc hb hw
  | list e => exact elemRep_enc hn hc hb hw
  | keyed s ps =>
    obtain ⟨hn1, hn2⟩ := hn
    obtain ⟨hc1, hc2, hc3⟩ := hc
    refine ⟨setRep_enc hn1 hc1 hb.1 hw, ?_⟩
    rw [vecOf_val (by simpa using hc2)]
    exact forall₂_enc fun p hp => keyPartRep_enc (hn2 p hp) (hc3 p hp) (hb.2 p hp) hw

end Lemma.Link.Encode
