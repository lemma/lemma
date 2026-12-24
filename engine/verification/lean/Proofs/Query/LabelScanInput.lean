module
public import Proofs.Query.LabelScan
public import Proofs.Query.ConditionAlign
public import Proofs.Encode.IntakePaths

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions

variable {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root : outcome.Place} {π : Place}
  {frame field : Usize} {Φ : Frame} {j : Nat}

private theorem scalar_input {ty : ir.syntax.Ty} {t : Ty} : TyRep ty t →
    (match ty with
      | .Elem e => match e with
        | .Boolean | .Number => ok true
        | .Text | .Measure _ | .Range _ | .Inst _ | .Row _ => ok false
      | .List _ | .Keyed _ _ => ok false) =
    ok (decide (t = .elem .boolean ∨ t = .elem .number)) := by
  intro rep
  cases ty <;> cases t <;> simp [TyRep] at rep ⊢
  rename_i a b
  cases a <;> cases b <;> simp [ElemRep] at rep ⊢

theorem free_input_spec (input : QueryInputs ctx h c memo es root π)
    (scope : FrameRep ctx.program.exprs.nodes.val h frame.val Φ)
    (index : NatRep field j) (label : Usize × Bool) (prior : Place → Bool) :
    free_input ctx h frame field label =
      ok (LabelFree.visit c.prog (label.1.val,label.2) prior ⟨Φ,.given j none⟩) := by
  obtain ⟨l,atRoot⟩ := label
  obtain ⟨inst,read,hinst⟩ := spec_imp_exists (gv_frame_instance scope)
  obtain ⟨d,get,hd⟩ := spec_imp_exists (gv_instance_definition hinst)
  obtain ⟨o,lookup,related⟩ := spec_imp_exists
    (Lemma.Link.given_member input.rep.1 input.wf.2.2.2.2 d field)
  rw [hd.1,index.1] at related
  simp only [free_input,read,get,lookup,bind_ok,LabelFree.visit]
  cases defn : c.prog.definitions[Φ.instance.definition]? with
  | none => rw [defn] at related; subst o; rfl
  | some D =>
    simp only [defn] at related
    simp only [Option.bind_some]
    cases mem : D.member j with
    | none => rw [mem] at related; subst o; rfl
    | some m =>
      rw [mem] at related
      obtain ⟨a,rfl,rep⟩ := related
      obtain ⟨p,path,hp⟩ := spec_imp_exists (gv_instance_path hinst)
      have rootEq : decide (p = 0#usize) = Φ.instance.path.isEmpty := by
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq,List.isEmpty_iff]
        constructor
        · intro zero
          subst p
          exact Encode.pathRep_zero input.wf.2.2.1.1 hp
        · intro empty
          rw [empty] at hp
          exact UScalar.eq_of_val_eq (Encode.pathRep_nil_zero input.wf.2.2.1 hp)
      obtain ⟨arg,readArg,ha⟩ := spec_imp_exists (gv_instance_argument hinst field)
      rw [index.1] at ha
      have empty : core.option.Option.is_none arg = (Φ.instance.argument j).isNone := by
        cases arg with
        | none => rw [ha]; rfl
        | some t => obtain ⟨_,eq,_⟩ := ha; rw [eq]; rfl
      simp only [path,bind_ok,rootEq,readArg,empty]
      by_cases noArg : Φ.instance.argument j = none <;>
        simp [index.1,noArg]
      by_cases same : j = l.val <;>
        by_cases site : Φ.instance.path.isEmpty = atRoot <;> simp [same,site]
      all_goals
        have scalar := scalar_input rep.2.1
        simp at scalar
        generalize a.ty = ty at scalar ⊢
        cases ty <;> exact scalar

end Lemma.Ir.Execution.Conditions
