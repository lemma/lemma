module
public import Proofs.ProgressLeaf
public import Proofs.ProgressGiven
public import Proofs.ProgressUnitPrim
public import Proofs.ProgressLogicIter
public import Proofs.ProgressSeekFold
public import Proofs.ProgressKeyed

/-! Progress (theorem 2): the rule of a framed place has a step that reads only lower places. -/

@[expose] public section

namespace Lemma.Ir

open Classical

variable {c : Ctx} {A : Annotations} {L : Limits} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop} {π : Place}
  {M : Memo}

/-- **Step existence.** -/
theorem step_exists (E : PEnv c A L Lower Fr Inv π M) (hfr : FramedG c A π) :
    ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  rcases hfr with ⟨d, Γ, a, ns, hF, hocc, T, ht⟩ | ⟨m, u, j, hp, hj, hsz⟩
  · rcases π with ⟨Φ, e⟩
    have h : At c A Φ e d Γ ns a T := ⟨hF, hocc, ht⟩
    cases e with
    | sizeOf _ _ => exact absurd trivial (Typed.not_sizeOf ht)
    | _ =>
      first
        | exact stepEx_leaf E rfl h trivial
        | exact stepEx_read E rfl h trivial
        | exact stepEx_apply E rfl h trivial
        | exact stepEx_given E rfl h trivial
        | exact ProgressUnitPrim.stepEx_unit E rfl h trivial
        | exact ProgressUnitPrim.stepEx_prim E rfl h trivial
        | exact stepEx_logic E rfl h trivial
        | exact stepEx_iter E rfl h trivial
        | exact stepEx_seek E rfl h trivial
        | exact stepEx_fold E rfl h trivial
        | exact ProgressKeyed.stepEx_keyed E rfl h trivial
  · exact stepEx_sizeOf E hp hj hsz

end Lemma.Ir
