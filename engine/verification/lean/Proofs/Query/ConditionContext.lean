module
public import Proofs.Query.ConditionRun

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {π g : Place} {k : Key}
  {R : Place → Instance → Prop} {r : GuardResult}

theorem CanValueFor.program (eq : c.prog = t.prog) (h : CanValueFor c R π) :
    CanValueFor t R π := by
  induction h using CanValueFor.rec
      (motive_2 := fun Φ bs d _ => CanChooseFor t R Φ bs d) with
  | given _ ih => exact .given ih
  | «name» _ ih => exact .name fun D m hd => ih D m (eq.symm ▸ hd)
  | binder _ ih => exact .binder ih
  | strict form _ ih => exact .strict form ih
  | andNone => exact .andNone
  | orNone => exact .orNone
  | and p _ ih => exact .and p ih
  | or p _ ih => exact .or p ih
  | choose _ ih => exact .choose ih
  | project _ recv hd hm _ operand ih => exact .project operand recv (eq ▸ hd) hm ih
  | default _ ih => exact .default ih
  | body _ _ a b => exact .body a b
  | rest _ _ a b => exact .rest a b

theorem RequiredByFormFor.program (eq : c.prog = t.prog) (h : RequiredByFormFor c R π k) :
    RequiredByFormFor t R π k := by
  induction h using RequiredByFormFor.rec
      (motive_2 := fun Φ bs d j _ => RequiredChooseFor t R Φ bs d j) with
  | given arg path => exact .given arg path
  | bound arg _ ih => exact .bound arg ih
  | «name» hd hm _ ih => exact .name (eq ▸ hd) hm ih
  | binder arg pos _ ih => exact .binder arg pos ih
  | strict part _ ih => exact .strict part ih
  | and nonempty _ ih => exact .and nonempty ih
  | or nonempty _ ih => exact .or nonempty ih
  | choose _ ih => exact .choose ih
  | operand _ ih => exact .operand ih
  | member _ ih => exact .member fun j recv D m hd => ih j recv D m (eq.symm ▸ hd)
  | violate => exact .violate
  | never no => exact .never fun can => no (can.program eq.symm)
  | default _ ih => exact .default ih
  | cond _ ih => exact .cond ih
  | ways _ _ yes no => exact .ways yes no

theorem SplitRequired.program (eq : c.prog = t.prog) (same : c.MayInst A = t.MayInst A)
    (h : SplitRequired c A g r π k) : SplitRequired t A g r π k := by
  induction h with
  | base old =>
    apply SplitRequired.base
    unfold RequiredByForm
    rw [← same]
    exact old.program eq
  | strict part _ ih => exact .strict part ih
  | «name» hd hm _ ih => exact .name (eq ▸ hd) hm ih
  | inspect required => exact .inspect (eq ▸ required)
  | guard _ ih => exact .guard ih
  | ways _ _ yes no => exact .ways yes no
  | branch aligned _ _ yes no => exact .branch (eq ▸ aligned) yes no

theorem SplitRequired.accepting :
    SplitRequired (c.accepting A).ctx A g r π k ↔ SplitRequired c A g r π k :=
  ⟨fun h => h.program (c := (c.accepting A).ctx) (t := c) rfl rfl,
    fun h => h.program (c := c) (t := (c.accepting A).ctx) rfl rfl⟩

end Lemma.Ir
