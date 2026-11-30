module
public import Proofs.BoundCoverVal

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

variable {cov : Place → Prop} {mad : Instance → Prop}

theorem apply_plain {δ : Precision} {op : Op} {vs : List Value} {v : Value}
    (h : Op.apply δ op vs = some (.ok v)) : IsPlain v := by
  unfold Op.apply at h
  split at h <;>
  first
  | (simp only [Option.some.injEq, Except.ok.injEq] at h; subst h; exact make_plain _ _)
  | (simp only [Option.some.injEq] at h; first
      | exact exact_plain h | exact holds_plain h | exact divided_plain h
      | exact stepped_plain h | exact approximate_plain h)
  | (split at h <;>
      first
      | (simp only [Option.some.injEq] at h; first
          | exact exact_plain h | exact holds_plain h | exact divided_plain h
          | exact stepped_plain h)
      | (simp only [Option.some.injEq, Except.ok.injEq] at h; subst h; trivial)
      | exact powered_plain h
      | simp at h)
  | (simp only [Option.some.injEq, Except.ok.injEq] at h; subst h; trivial)
  | simp at h

end BoundProof

end Lemma.Ir
