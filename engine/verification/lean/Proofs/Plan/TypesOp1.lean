module
public import Proofs.Plan.TypesDim9
public import Proofs.Plan.TypesBuiltin

/-! The kinds of the operands (`kind_of`, `of_dim`) and the shape of what `op_type`
says. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The kind of the Rust stands for the kind of the Lean. -/
def Tt_KindRep : plan.types.Kind → Kind → Prop
  | .Ratio, .ratio => True
  | .Dim v, .dim d => DimListRep v.val d
  | _, _ => False

/-- What `op_type` says of the type that `opType` gives. -/
def Tt_OpRes (l : Option Elem) (r : Option ir.syntax.Elem) : Prop :=
  match r with
  | some e => ∃ E, ElemRep e E ∧ l = some E
  | none => l = none ∨ ∀ E, l = some E → ∃ d, E = .measure (.dimension d) ∧ ¬ d.Fits64

theorem Tt_usize_max (h : Platform64) : Usize.max = 2 ^ 64 - 1 := by
  simp [Usize.max, Usize.numBits, Platform64] at *
  rw [h]
  norm_num

theorem Tt_dim_length {l : List (Usize × I64)} {d : Dimension} (h : DimListRep l d) :
    l.length ≤ 2 ^ 32 := by
  have hnd : (l.map (·.1.val)).Nodup := h.1.imp (fun x => ne_of_lt x)
  have hsub : (l.map (·.1.val)).toFinset ⊆ Finset.range (2 ^ 32) := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact Finset.mem_range.mpr (lt_of_lt_of_le (h.2.1 p hp).1 (Nat.min_le_left _ _))
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at this
  simpa using this

theorem Tt_ofDim_empty {l : List (Usize × I64)} {d : Dimension} (h : DimListRep l d) :
    d = 0 ↔ l = [] := by
  have := Tt_dim_ne_zero h
  constructor
  · intro hd; by_contra hl; exact (this.mpr hl) hd
  · intro hl; by_contra hd; exact (this.mp hd) hl

theorem Tt_of_dim (v : alloc.vec.Vec (Usize × I64)) (d : Dimension) (h : DimListRep v.val d) :
    plan.types.of_dim v ⦃ e => ElemRep e (Elem.ofDim d) ⦄ := by
  unfold plan.types.of_dim
  step as ⟨b, hb⟩
  by_cases hbe : b = true
  · have hv : v.val = [] := by
      have : v.val.length = 0 := by rw [hbe] at hb; simpa using hb.symm
      exact List.length_eq_zero_iff.mp this
    have hd : d = 0 := (Tt_ofDim_empty h).mpr hv
    simp only [hbe, ↓reduceIte, spec_ok, Elem.ofDim, hd]
    simp [ElemRep]
  · have hv : v.val ≠ [] := by
      intro hv; apply hbe; rw [hb]; simp [hv]
    have hd : d ≠ 0 := fun hd => hv ((Tt_ofDim_empty h).mp hd)
    simp only [hbe, Bool.false_eq_true, ↓reduceIte, spec_ok, Elem.ofDim, hd]
    simpa [ElemRep, MeasRep, DimRep] using h

theorem Tt_kind_of (e : ir.syntax.Elem) (E : Elem) (he : ElemRep e E) :
    plan.types.kind_of e ⦃ r =>
      match r with
      | none => E.kind? = none
      | some k => ∃ K, E.kind? = some K ∧ Tt_KindRep k K ⦄ := by
  cases e <;> cases E <;> simp only [ElemRep] at he
  all_goals try (simp [plan.types.kind_of, Elem.kind?]; done)
  · simp only [plan.types.kind_of, Elem.kind?, spec_ok]
    refine ⟨.dim 0, rfl, ?_⟩
    simp [Tt_KindRep, alloc.vec.Vec.new, DimListRep]
  · rename_i m M
    cases m <;> cases M <;> simp only [MeasRep] at he
    · simp [plan.types.kind_of, Elem.kind?, Tt_KindRep]
    · rename_i v d
      simp only [plan.types.kind_of]
      rw [Tt_to_vec (BuiltinClone (Usize × I64)) (Tt_builtin_clone _) v]
      simp only [Std.bind_ok, spec_ok, Elem.kind?]
      exact ⟨.dim d, rfl, he⟩

end Lemma.Link
