module
public import Proofs.CommonRust
public import Proofs.Plan.InferenceRoom
public import Proofs.Plan.KeyBuild

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

namespace CombineRoom

def measurement : ir.syntax.Meas → Prop
  | .Ratio => True
  | .Dimension v => v.val.length ≤ nameLimit

def element : ir.syntax.Elem → Prop
  | .Inst v => v.val.length ≤ nameLimit
  | .Measure x | .Range (.Measure x) => measurement x
  | _ => True

def operand : ir.syntax.Ty → Prop
  | .Elem e | .List e => element e
  | .Keyed v _ => v.val.length ≤ nameLimit

def operands (xs : Slice ir.syntax.Ty) : Prop := ∀ x ∈ xs.val, operand x

theorem measure_rep {r t} (h : MeasRep r t) : measurement r := by
  cases r <;> cases t <;> simp only [MeasRep,measurement] at h ⊢
  · rename_i v d
    have length := BinderStorage.dimension_length h
    have support : d.support ⊆ Finset.range measureLimit := by
      intro i hi
      obtain ⟨p,hp,rfl⟩ := (Tt_dim_support h i).mp hi
      exact Finset.mem_range.mpr (h.2.1 p hp).1
    have bound := Finset.card_le_card support
    rw [Finset.card_range] at bound
    exact length.le.trans (bound.trans measureLimit_le)

theorem set_rep {v ds} (h : SetRep v ds) : v.val.length ≤ nameLimit := by
  have support : ds ⊆ Finset.range nodeLimit := by
    intro i hi
    rw [h.2.2, List.mem_toFinset] at hi
    exact Finset.mem_range.mpr (h.2.1 i hi)
  have bound := Finset.card_le_card support
  rw [Finset.card_range] at bound
  exact (BinderStorage.ids_length h).le.trans (bound.trans (min_le_left _ _))

theorem elem_rep {r t} (h : ElemRep r t) : element r := by
  cases r <;> cases t <;> simp only [ElemRep] at h
  all_goals try first | exact measure_rep h | exact set_rep h | trivial
  rename_i a b
  cases a <;> cases b <;> simp only [RangeOfRep] at h <;> first | trivial | exact measure_rep h

theorem ty_rep {r t} (h : TyRep r t) : operand r := by
  cases r <;> cases t <;> simp only [TyRep] at h <;> first | exact elem_rep h | exact set_rep h.1

theorem measure_room (s : BinderLayout) {e} (small : measurement e) :
    Addressable 64 (s.sizes.measure e) := by
  cases e with
  | Ratio => simp [BinderStorage.measure,Addressable]
  | Dimension => exact BinderLayout.fresh small (s.dimension.trans (by decide))

theorem elem_room (s : BinderLayout) {e} (small : element e) :
    Addressable 64 (s.sizes.element e) := by
  cases e with
  | Inst => exact BinderLayout.fresh small (s.word.trans (by decide))
  | Measure m => exact measure_room s (e := m) small
  | Range r =>
    cases r with
    | Number => simp [BinderStorage.element,Addressable]
    | Measure m => exact measure_room s (e := m) small
  | _ => simp [BinderStorage.element,Addressable]

theorem base_room (s : InferenceLayout) {t} (small : operand t) :
    Addressable 64 (s.listBase t) := by
  cases t with
  | Elem => simp [InferenceLayout.listBase,Addressable]
  | List e => exact elem_room s.copies (e := e) small
  | Keyed => exact BinderLayout.fresh small (s.copies.word.trans (by decide))

theorem combined_room {n stride : Nat} (small : n ≤ 2 * nameLimit) (size : stride ≤ 128) :
    Addressable 64 (freshEvents n stride) := by
  have fits : n * stride < 2 ^ (64 - 1 : Nat) :=
    lt_of_le_of_lt (Nat.mul_le_mul small size) (by decide)
  unfold freshEvents
  split <;> simp [Addressable]
  exact fits

theorem key_room (s : BinderLayout) {k K} (h : KeyPartRep k K) :
    Addressable 64 (s.sizes.keyPart k) := by
  cases k <;> cases K <;> simp only [KeyPartRep] at h
  all_goals
    rename_i r p
    cases r <;> cases p <;> simp only [PartRep] at h
    all_goals first
      | exact measure_room s (measure_rep h)
      | simp [BinderStorage.keyPart,BinderStorage.part,Addressable]

def definition (d : ir.program.Definition) : Prop :=
  d.key.val.length ≤ nameLimit ∧ ∃ nodes D, DefRep nodes d D

def program (rp : ir.program.Program) : Prop :=
  ∀ d ∈ rp.definitions.val, definition d

theorem program_rep {rp P} (rep : ProgramRep rp P) (small : P.Counted) : program rp := by
  intro d mem
  obtain ⟨D,inside,rel⟩ := QuerySearch.forall₂_mem_left rep.1 mem
  exact ⟨rel.2.1.length_eq.le.trans (small.2.2.2.1 D inside).2.1.le,_,_,rel⟩

theorem keys_room (s : BinderLayout) {d} (small : definition d) :
    Addressable 64 (KeyMaterial.writes s.sizes d) := by
  obtain ⟨count,nodes,D,rep⟩ := small
  refine Addressable.append (BinderLayout.fresh count s.key) ?_
  generalize d.key.val = labels
  induction labels with
  | nil => simp [KeyMaterial.events,Addressable]
  | cons l ls ih =>
    rw [KeyMaterial.events]
    have rel := KeyMaterial.label_rep rep (l := l) rfl
    cases eq : KeyMaterial.atLabel d l with
    | none => simp [Addressable]
    | some k =>
      rw [eq] at rel
      obtain ⟨K,_,hk⟩ := typ_optRep_some rel
      exact Addressable.append (key_room s hk) ih

end CombineRoom

end Lemma.Link.PlanRoom
