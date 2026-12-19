module

public import Proofs.Query.RustSearchLeavesF
public import Proofs.Steps.WorldSideMemo

/-! The modes in which `astep.rs` searches satisfy `SearchStep`.

`abstract_step` searches in the mode `values` at a folded strict maker (`strict_fold`), in the mode
`cond` at `choose` only, and in the mode `pass` at a projection and at every expression it sends to
no other rule. `astep/lists.rs`
searches in the modes `pass` and `values`. In the mode `cond` the place is no `given`, so
`StepSide.pending` holds vacuously there and a `given` step (the only one that uses the helpers
`Helper.readsTop`, `readsElem`, `readsLeaf`, `pathRead`, `readsAmount`) is never stepped in that
mode: `PendingOk` is needed only for the memos of the other modes (`pendingOk_witnesses`). -/

@[expose] public section

namespace Lemma.Ir

namespace AbsStep

open QueryDepthW

theorem searchStep_values {π : Place} : TS.SearchStep .values π := fun h =>
  nomatch h

theorem searchStep_pass {π : Place} : TS.SearchStep .pass π := fun h => nomatch h

theorem searchStep_choose (Φ : Frame) (d : Expr) (bs : List (Expr × Expr)) (ty : Ty) :
    TS.SearchStep .cond ⟨Φ, .choose d bs ty⟩ :=
  fun _ => Or.inr ⟨d, bs, ty, rfl⟩

/-- In the mode `cond` the place stepped is no `given`. -/
theorem searchStep_cond_notGiven {π : Place} (h : TS.SearchStep .cond π) :
    ∀ l fb, π.expr ≠ .given l fb := by
  intro l fb hg
  rcases h rfl with ⟨os, ho | ho⟩ | ⟨d, bs, ty, ho⟩ <;> rw [ho] at hg <;> cases hg

end AbsStep

end Lemma.Ir
