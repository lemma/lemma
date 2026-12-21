module
public import Proofs.Plan.TypesDim9
public import Proofs.Plan.BinderSlice
import all Aeneas.Std.Core.Core
public import Aeneas.Std.Primitives
public import Proofs.Plan.MeasuresBuiltin
public import Proofs.CommonRust

/-! The kinds of the operands (`kind_of`, `of_dim`) and the shape of what `op_type`
says. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The kind of the Rust stands for the kind of the Lean. -/
def Tt_KindRep : plan.types.Kind → Kind → Prop
  | .Ratio, .ratio => True
  | .Dim s, .dim d => ∃ v : alloc.vec.Vec (Usize × I64), s = v.deref ∧ DimListRep v.val d
  | _, _ => False

/-- What `op_type` says of the type that `opType` gives. -/
def Tt_OpRes (l : Option Elem) (r : Option ir.syntax.Elem) : Prop :=
  match r with
  | some e => ∃ E, ElemRep e E ∧ l = some E
  | none => l = none ∨ ∀ E, l = some E → ∃ d, E = .measure (.dimension d) ∧ ¬ d.Fits64


open plan.occurrences.Direct.Insts

abbrev dimBuffer := Lemma_irPlanPremisesTableBuffer (Usize × I64)

theorem forward_decision {M T : Type} (call : CopyTrace.Call T M)
    (next : core.result.Result T eval.storage.Stop × M → CopyTrace.Call T M)
    (same : ∀ x, next x = ok x) :
    Std.bind call next = call := by
  rw [funext same]
  exact Aeneas.Std.bind_pure call

theorem direct_dimension (v : alloc.vec.Vec (Usize × I64)) :
    plan.types.copy_slice (BuiltinCopy (Usize × I64)) dimBuffer v.deref () = ok (.Ok v,()) :=
  CopyTrace.direct_ok (CopyTrace.slice (BuiltinCopy (Usize × I64)) (prior := []) (state := ())
    (CopyTrace.direct_fresh _ 1) trivial v)

def checkedType (l : Option Elem) :
    (core.result.Result (Option ir.syntax.Elem) eval.storage.Stop × Unit) → Prop
  | (.Ok e,()) => Tt_OpRes l e
  | (.Err _,()) => False

theorem Tt_dim_length {l : List (Usize × I64)} {d : Dimension} (h : DimListRep l d) :
    l.length ≤ measureLimit := by
  have hnd : (l.map (·.1.val)).Nodup := h.1.imp (fun x => ne_of_lt x)
  have hsub : (l.map (·.1.val)).toFinset ⊆ Finset.range measureLimit := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact Finset.mem_range.mpr (h.2.1 p hp).1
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
  · simp only [plan.types.kind_of, Elem.kind?, lift, bind_ok, spec_ok]
    refine ⟨.dim 0, rfl, ?_⟩
    exact ⟨alloc.vec.Vec.new _, by apply Slice.ext; rfl, by simp [alloc.vec.Vec.new,DimListRep]⟩
  · rename_i m M
    cases m <;> cases M <;> simp only [MeasRep] at he
    · simp [plan.types.kind_of, Elem.kind?, Tt_KindRep]
    · rename_i v d
      simp only [plan.types.kind_of, spec_ok, Elem.kind?]
      exact ⟨.dim d, rfl, v, rfl, he⟩

end Lemma.Link
