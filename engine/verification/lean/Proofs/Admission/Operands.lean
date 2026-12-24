module
public import Proofs.Admission.FieldLoop
public import Proofs.Admission.KeyTypes
public import Proofs.Admission.BitLimit
public import Proofs.Admission.Room

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec Lemma.Ir.Execution PlanRoom

variable {ns : List ir.program.Node}

def Decodable (ns : List ir.program.Node) (i : Nat) := ∃ e, ExprRep ns i e

theorem decode_many {xs : List Nat} (h : ∀ i ∈ xs, Decodable ns i) :
    ∃ es, List.Forall₂ (ExprRep ns) xs es := by
  induction xs with
  | nil => exact ⟨[],.nil⟩
  | cons i xs ih =>
    obtain ⟨e,rep⟩ := h i (by simp)
    obtain ⟨es,tail⟩ := ih (fun j hj => h j (by simp [hj]))
    exact ⟨e::es,.cons rep tail⟩

theorem decode_arguments {xs : List ir.program.Argument}
    (names : ∀ x ∈ xs, x.label.val < nameLimit)
    (h : ∀ i ∈ xs.map (·.expr.val), Decodable ns i) :
    ∃ es, ArgsRep ns xs es ∧ ∀ x ∈ es, x.1 < nameLimit := by
  induction xs with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons x xs ih =>
    have label := names x (by simp)
    obtain ⟨e,rep⟩ := h x.expr.val (by simp)
    obtain ⟨es,tail,good⟩ := ih (fun y hy => names y (by simp [hy]))
      (fun j hj => h j (List.mem_cons_of_mem _ hj))
    exact ⟨(x.label.val,e)::es,.cons ⟨rfl,label⟩ rep tail,List.forall_mem_cons.mpr ⟨label,good⟩⟩

theorem decode_factors {xs : List ir.program.Factor}
    (names : ∀ x ∈ xs, x.measure.val < nameLimit ∧ x.unit.val < nameLimit ∧ Exponent x.exponent.val)
    (h : ∀ i ∈ xs.map (·.instance.val), Decodable ns i) :
    ∃ es, FactorsRep ns xs es ∧ ∀ x ∈ es,
      x.2.1 < nameLimit ∧ x.2.2.1 < nameLimit ∧ Exponent x.2.2.2 := by
  induction xs with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons x xs ih =>
    obtain ⟨m,u,z⟩ := names x (by simp)
    obtain ⟨e,rep⟩ := h x.instance.val (by simp)
    obtain ⟨es,tail,good⟩ := ih (fun y hy => names y (by simp [hy]))
      (fun j hj => h j (List.mem_cons_of_mem _ hj))
    exact ⟨(e,x.measure.val,x.unit.val,x.exponent.val)::es,
      .cons rep ⟨rfl,m⟩ ⟨rfl,u⟩ ⟨rfl,z⟩ tail,List.forall_mem_cons.mpr ⟨⟨m,u,z⟩,good⟩⟩

theorem decode_branches {xs : List ir.program.Branch}
    (h : ∀ i ∈ xs.flatMap (fun x => [x.condition.val,x.value.val]), Decodable ns i) :
    ∃ es, BranchesRep ns xs es := by
  induction xs with
  | nil => exact ⟨[],.nil⟩
  | cons x xs ih =>
    obtain ⟨c,cond⟩ := h x.condition.val (by simp)
    obtain ⟨v,value⟩ := h x.value.val (by simp)
    obtain ⟨es,tail⟩ := ih (fun j hj => h j (List.mem_append_right _ hj))
    exact ⟨(c,v)::es,.cons cond value tail⟩

theorem larger_left_right {x y z : Usize} (large : plan.room.larger x y = ok z)
    (limit : z.val ≤ stepRoom / 2) : x.val ≤ stepRoom / 2 ∧ y.val ≤ stepRoom / 2 := by
  obtain ⟨v,run,val⟩ := spec_imp_exists (larger_spec x y)
  cases ok_injective (run.symm.trans large)
  rwa [val,max_le_iff] at limit

end Lemma.Link.Admission
