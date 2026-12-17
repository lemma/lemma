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

variable {c : Ctx} {A : Annotations} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop} {π : Place}
  {M : Memo}

/-- **Step existence.** -/
theorem step_exists (E : PEnv c A Lower Fr Inv π M) (hfr : FramedGFor .structural c A π) :
    ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  rcases hfr with ⟨d, Γ, a, ns, hF, hocc, T, ht⟩ | ⟨m, u, j, hp, hj, hsz⟩
  · rcases π with ⟨Φ, e⟩
    have h : At c A Φ e d Γ ns a T := ⟨hF, hocc, ht⟩
    cases e with
    | sizeOf _ _ => exact absurd trivial (Typed.not_sizeOf ht)
    | _ =>
      first
        | exact stepEx_leaf E.toPEnvB rfl h trivial
        | exact stepEx_read E.toPEnvB rfl h trivial
        | exact stepEx_apply E.toPEnvB rfl h trivial
        | exact stepEx_given E.toPEnvB (WalkRules.of_rules E.rules) rfl h trivial
        | exact ProgressUnitPrim.stepEx_unit E.toPEnvB rfl h trivial
        | exact ProgressUnitPrim.stepEx_prim E.toPEnvB rfl h trivial
        | exact stepEx_logic E.toPEnvB rfl h trivial
        | exact stepEx_iter E.toPEnvB rfl h trivial
        | exact stepEx_seek E.toPEnvB rfl h trivial
        | exact stepEx_fold E.toPEnvB rfl h trivial
        | exact ProgressKeyed.stepEx_keyed E.toPEnvB rfl h trivial
  · exact stepEx_sizeOf E.toPEnvB hp hj hsz

end Lemma.Ir
