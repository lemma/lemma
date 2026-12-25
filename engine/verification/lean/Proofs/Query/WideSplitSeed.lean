module
public import Specification.Ir.WideSplit
public import Proofs.Query.InspectionReported

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {A : Annotations} {π g : Place} {k : Key} {r : GuardResult}

theorem SplitBlocked.of_required (setup : Setup c A) (required : SplitRequired c A g r π k) :
    SplitBlocked c.prog (fun y => ReportedRequired c A y k) g r π := by
  induction required with
  | base h => exact .base ((ReportedRequired.bounds setup).1 h)
  | inspect h => exact .base h
  | strict part _ ih => exact .strict part ih
  | «name» defn member _ ih => exact .name defn member ih
  | guard _ ih => exact .guard ih
  | ways _ _ yes no => exact .ways yes no
  | branch same _ _ yes no => exact .branch same yes no

theorem SplitBlocked.to_required
    (block : SplitBlocked c.prog (fun y => ReportedRequired c A y k) g r π) :
    SplitRequired c A g r π k := by
  induction block with
  | base h => exact h.split
  | strict part _ ih => exact .strict part ih
  | «name» defn member _ ih => exact .name defn member ih
  | guard _ ih => exact .guard ih
  | ways _ _ yes no => exact .ways yes no
  | branch same _ _ yes no => exact .branch same yes no

theorem SplitBlocked.restrict {P : Program} {seed : Place → Prop} {s : GuardResult}
    (block : SplitBlocked P seed g r π)
    (compatible : ∀ b, s = .decision b → r = .decision b) :
    SplitBlocked P seed g s π := by
  induction block with
  | base h => exact .base h
  | strict part _ ih => exact .strict part ih
  | «name» defn member _ ih => exact .name defn member ih
  | guard _ ih => exact .guard ih
  | ways _ _ yes no => exact .ways yes no
  | branch same _ _ yes no =>
    exact .branch same (fun eq => yes (compatible _ eq)) (fun eq => no (compatible _ eq))

end Lemma.Ir
