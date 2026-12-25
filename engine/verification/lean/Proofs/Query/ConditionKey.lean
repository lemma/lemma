module
public import Proofs.Query.ConditionContext

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {A : Annotations} {π : Place} {k : Key}
  {R : Place → Instance → Prop}

/-- A successful alternative can require a real key only. The empty
path distinguishes the universal result from every finite answer. -/
theorem RequiredByFormFor.nonempty_key (h : RequiredByFormFor c R π k) :
    CanValueFor c R π → k ≠ [] := by
  induction h using RequiredByFormFor.rec
      (motive_2 := fun Φ bs d j _ => CanChooseFor c R Φ bs d → j ≠ []) with
  | given => simp [Frame.keyOf]
  | bound hb _ ih =>
    intro can
    cases can with
    | given h => exact ih (h _ _ hb)
    | strict hf => exact hf.elim
  | «name» hd hm _ ih =>
    intro can
    cases can with
    | «name» h => exact ih (h _ _ hd hm)
    | strict hf => exact hf.elim
  | binder ht hj _ ih =>
    intro can
    cases can with
    | binder h => exact ih (h _ _ ht hj)
    | strict hf => exact hf.elim
  | strict p _ ih =>
    intro can
    cases can with
    | strict _ h => exact ih (h _ p)
    | _ => simp [Expr.strictParts,Expr.bodyOp?] at p
  | and ne _ ih =>
    intro can
    cases can with
    | andNone => exact (ne rfl).elim
    | and hp h => exact ih _ hp h
    | strict hf => exact hf.elim
  | or ne _ ih =>
    intro can
    cases can with
    | orNone => exact (ne rfl).elim
    | or hp h => exact ih _ hp h
    | strict hf => exact hf.elim
  | choose _ ih =>
    intro can
    cases can with
    | choose h => exact ih h
    | strict hf => exact hf.elim
  | operand _ ih =>
    intro can
    cases can with
    | project h => exact ih h
    | strict hf => exact hf.elim
  | member _ ih =>
    intro can
    cases can with
    | project _ hj hd hm h => exact ih _ hj _ _ hd hm h
    | strict hf => exact hf.elim
  | violate =>
    intro can
    cases can with
    | strict hf => exact hf.elim
  | never no => exact fun can => (no can).elim
  | default _ ih =>
    rename_i can
    cases can with
    | default h => exact ih h
  | cond _ ih =>
    rename_i can
    cases can with
    | body h | rest h => exact ih h
  | ways _ _ yes no =>
    rename_i can
    cases can with
    | body _ h => exact yes h
    | rest _ h => exact no h

theorem InspectionRequired.nonempty_key {P : Program} (h : InspectionRequired P π k) : k ≠ [] := by
  induction h with
  | given => simp [Frame.keyOf]
  | _ => assumption

theorem ReportedRequired.empty_iff (setup : Setup c A) :
    ReportedRequired c A π [] ↔ ¬ CanValue (c.accepting A).ctx A π := by
  constructor
  · intro required can
    have canHere : CanValue c A π :=
      CanValueFor.program (c := (c.accepting A).ctx) (t := c) rfl can
    obtain ⟨Φ,e⟩ := π
    unfold ReportedRequired at required
    dsimp only at required
    split at required
    · exact required.nonempty_key rfl
    · split at required
      · exact required.nonempty_key rfl
      · exact required.nonempty_key canHere rfl
    · exact required.nonempty_key canHere rfl
  · intro no
    apply (ReportedRequired.bounds setup).1
    exact .never fun can => no (CanValueFor.program (c := c) (t := (c.accepting A).ctx) rfl can)

end Lemma.Ir
