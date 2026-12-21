module
public import Proofs.Plan.TypingRustMeasures

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.KeyMaterial

open ir.syntax

def part : Elem → Option KeyPart
  | .Boolean => some (.Plain .Boolean)
  | .Text => some (.Plain .Text)
  | .Number => some (.Plain .Number)
  | .Measure m => some (.Plain (.Measure m))
  | .Range .Number => some (.Range .Number)
  | .Range (.Measure m) => some (.Range (.Measure m))
  | _ => none

def atLabel (d : ir.program.Definition) (l : Usize) : Option KeyPart :=
  (d.members.val.find? (fun m => decide (m.label = l))).bind fun m =>
    match m.ty with
    | .Elem e => part e
    | _ => none

/-- Only the prefix through the first invalid declaration is visited. -/
def events (s : BinderStorage) (d : ir.program.Definition) : List Usize → List Event
  | [] => []
  | l :: ls =>
    match atLabel d l with
    | none => []
    | some p => s.keyPart p ++ events s d ls

theorem part_rep {e : Elem} {E : Ir.Elem} (h : ElemRep e E) :
    OptRep KeyPartRep (part e) E.keyPart? := by
  cases e <;> cases E <;> simp only [ElemRep] at h
  all_goals try exact True.intro
  · exact h
  · rename_i r R
    cases r <;> cases R <;> simp only [RangeOfRep] at h <;> exact h

theorem label_rep {nodes : List ir.program.Node} {d : ir.program.Definition} {D : Ir.Definition}
    (hdef : DefRep nodes d D) {l : Usize} {L : Nat} (hl : l.val = L) :
    OptRep KeyPartRep (atLabel d l)
      ((D.member L).bind fun m => match m.ty with | .elem e => e.keyPart? | _ => none) := by
  have rel := typ_find_rel hdef.1 (fun m => decide (m.label = l))
    (fun m => decide (m.label = L)) (fun a b hr => by
      simp only [decide_eq_decide,← hr.1.1,← hl]; exact ⟨fun e => congrArg (fun x : Usize => x.val) e,UScalar.eq_of_val_eq⟩)
  unfold atLabel Ir.Definition.member
  cases found : d.members.val.find? (fun m => decide (m.label = l)) with
  | none =>
    rw [found] at rel
    rw [typ_optRep_none rel]
    trivial
  | some member =>
    rw [found] at rel
    obtain ⟨M, eq, hr⟩ := typ_optRep_some rel
    rw [eq]
    have ty := hr.2.1
    simp only [Option.bind_some]
    generalize member.ty = t at ty ⊢
    generalize M.ty = T at ty ⊢
    cases t <;> cases T <;> simp only [TyRep] at ty
    all_goals try exact True.intro
    exact part_rep ty

theorem parts_rep {nodes : List ir.program.Node} {d : ir.program.Definition} {D : Ir.Definition}
    (hdef : DefRep nodes d D) :
    OptRep (List.Forall₂ KeyPartRep) (d.key.val.mapM (atLabel d)) D.keyParts := by
  let f := fun l => (D.member l).bind fun m => match m.ty with | .elem e => e.keyPart? | _ => none
  change OptRep _ _ (D.key.mapM f)
  have rel := hdef.2.1
  generalize d.key.val = xs at rel ⊢
  generalize D.key = ys at rel ⊢
  induction rel with
  | nil => exact List.Forall₂.nil
  | @cons l L ls labels label _ ih =>
    have head : OptRep KeyPartRep (atLabel d l) (f L) := label_rep hdef label.1
    cases h : atLabel d l with
    | none =>
      rw [h] at head
      simp [h,typ_optRep_none head,OptRep]
    | some p =>
      rw [h] at head
      obtain ⟨P,first,part⟩ := typ_optRep_some head
      cases rest : ls.mapM (atLabel d) with
      | none =>
        rw [rest] at ih
        simp [first,rest,typ_optRep_none ih,OptRep]
      | some ps =>
        rw [rest] at ih
        obtain ⟨qs,last,tail⟩ := typ_optRep_some ih
        simpa [h,first,rest,last,OptRep] using List.Forall₂.cons part tail

end Lemma.Link.KeyMaterial
