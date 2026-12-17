module
public import Proofs.Math.Symbolic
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
  | (rcases symbolic_result h with ⟨b,eq⟩ | eq | ⟨a,d,t,tail,_,eq⟩ | ⟨x,y,d,e,_,eq⟩
     · cases eq; trivial
     · cases eq
     · obtain ⟨_,_,rfl⟩ := radicalStep_value eq.symm
       exact make_plain _ _
     · rcases algebraic_result _ x y d e with h | h | ⟨a,_,h⟩ <;> rw [h] at eq <;> cases eq
       exact make_plain _ _)
  | (simp only [Option.some.injEq] at h; unfold squareRoot at h; split_ifs at h <;> cases h <;> trivial)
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

end BoundProof

end Lemma.Ir
