module

public import Proofs.Query.RustSearchMakers
public import Proofs.Steps.WorldSideMemo

/-! Part C7a of goal 5 (S4 premises): the modes in which `astep.rs` searches satisfy `SearchStep`.

`abstract_step` searches in the mode `values` at a folded strict maker (`strict_fold`), in the mode
`cond` at `choose` only, and in the mode `pass` at a projection and at every expression it sends to
no other rule (`unique` and `index` go to `lists::keyed`, which never steps). `astep/lists.rs`
searches in the modes `pass` and `values` (C7b). In the mode `cond` the place is no `given`, so
`StepSide.pending` holds vacuously there and a `given` step (the only one that uses the helpers
`Helper.readsTop`, `readsElem`, `readsLeaf`, `pathRead`, `readsAmount`) is never stepped in that
mode: `PendingOk` is needed only for the memos of the other modes (`pendingOk_witnesses`). -/

@[expose] public section

namespace Lemma.Ir

namespace AbsStep

open QueryDepthW

theorem searchStep_values {π : Place} (hk : Folded π.expr) : TS.SearchStep .values π := by
  refine ⟨fun le => ⟨fun h => ?_, fun h => ?_⟩, fun h => nomatch h⟩ <;> rw [h] at hk <;> exact hk.elim

theorem searchStep_pass {π : Place} (hk : ∀ le, π.expr ≠ .unique le ∧ π.expr ≠ .index le) :
    TS.SearchStep .pass π :=
  ⟨hk, fun h => nomatch h⟩

theorem searchStep_choose (Φ : Frame) (d : Expr) (bs : List (Expr × Expr)) (ty : Ty) :
    TS.SearchStep .cond ⟨Φ, .choose d bs ty⟩ :=
  ⟨fun _ => ⟨by simp, by simp⟩, fun _ => Or.inr ⟨d, bs, ty, rfl⟩⟩

/-- In the mode `cond` the place stepped is no `given`. -/
theorem searchStep_cond_notGiven {π : Place} (h : TS.SearchStep .cond π) :
    ∀ l fb, π.expr ≠ .given l fb := by
  intro l fb hg
  rcases h.2 rfl with ⟨os, ho | ho⟩ | ⟨d, bs, ty, ho⟩ <;> rw [ho] at hg <;> cases hg

end AbsStep

end Lemma.Ir
