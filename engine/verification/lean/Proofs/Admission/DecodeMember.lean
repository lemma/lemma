module
public import Proofs.Admission.MemberRoom
public import Proofs.Admission.NodeParts

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec Lemma.Ir.Execution PlanRoom

theorem map_rep {α β : Type} {xs : List α} {R : α → β → Prop} (f : α → β)
    (h : ∀ x ∈ xs, R x (f x)) : List.Forall₂ R xs (xs.map f) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem decode_measure_decl {m : ir.program.MeasureDecl}
    (call : plan.admission.declarations.factors m = ok true) :
    ∃ d, MeasureDeclRep m d ∧ d.Named ∧ d.Counted := by
  cases m with
  | Own => exact ⟨.own,trivial,trivial,trivial⟩
  | Derived fs =>
    simp only [plan.admission.declarations.factors,input_named,bind_ok] at call
    obtain ⟨len,good⟩ := measure_fields call
    refine ⟨.derived (fs.val.map fun p => (p.1.val,p.2.val)),?_,?_,?_⟩
    · exact map_rep (R := fun p q => NatRep p.1 q.1 ∧ IntRep p.2 q.2)
        (fun p : Usize × I64 => (p.1.val,p.2.val))
        fun p hp => ⟨⟨rfl,(good p hp).1⟩,⟨rfl,(good p hp).2⟩⟩
    · intro p hp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      exact good x hx
    · simpa [MeasureDecl.Counted] using len

def MemberBounds (d : MemberDecl) : Prop :=
  (d.label < nameLimit ∧ d.about < nameLimit ∧ d.ty.Named ∧
    ∀ a ∈ d.rowArguments, a.1 < nameLimit ∧ a.2 < nameLimit) ∧
  d.ty.Counted ∧ d.rowArguments.length < nameLimit

theorem decode_member {ns : List ir.program.Node} {m : ir.program.Member}
    (call : plan.admission.declarations.member m = ok true) (width : MemberFits m)
    (root : Decodable ns m.expr.val) : ∃ d, MemberRep ns m d ∧ MemberBounds d := by
  unfold plan.admission.declarations.member at call
  simp only [input_named,bind_ok,decide_eq_true_eq] at call
  obtain ⟨b,hb,loop⟩ := (bind_eq_ok ..).mp call
  obtain ⟨rfl,rows⟩ := row_fields loop
  split at hb
  · rename_i label
    split at hb
    · rename_i about
      obtain ⟨okTy,hTy,final⟩ := (bind_eq_ok ..).mp hb
      cases okTy with
      | false => cases ok_injective final
      | true =>
        obtain ⟨k,largest,lim⟩ := width
        obtain ⟨ty,rep,named,counted⟩ := decode_type hTy largest lim
        obtain ⟨e,expr⟩ := root
        let args := m.row_arguments.val.map fun a => (a.1.val,a.2.val)
        refine ⟨⟨m.label.val,ty,m.about.val,e,args⟩,
          ⟨⟨rfl,label⟩,rep,⟨rfl,about⟩,expr,?_⟩,⟨label,about,named,?_⟩,counted,?_⟩
        · exact map_rep (R := fun a b => NatRep a.1 b.1 ∧ NatRep a.2 b.2)
            (fun a : Usize × Usize => (a.1.val,a.2.val))
            fun a ha => ⟨⟨rfl,(rows a ha).1⟩,⟨rfl,(rows a ha).2⟩⟩
        · intro a ha
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
          exact rows x hx
        · simpa [args,ok.injEq] using final
    · cases ok_injective hb
  · cases ok_injective hb

end Lemma.Link.Admission
