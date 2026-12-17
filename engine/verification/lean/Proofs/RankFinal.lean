module
public import Proofs.RankProgress
public import Proofs.RankFamA1
public import Proofs.RankFamA4
public import Proofs.RankFamA6
public import Proofs.RankFamA8
public import Proofs.RankFamA9
public import Proofs.RankFamB1
public import Proofs.RankFamC2
public import Proofs.RankFamDIter
public import Proofs.RankFamDLogic
public import Proofs.RankFamE2
public import Proofs.RankFamE3
public import Proofs.RankFamF2
public import Proofs.RankFamF3

/-! Theorem 2, the answer exists: from the preservation of the rank invariant by
every family of the rules (`Proofs/RankFam*.lean`), the roots and the swept places. -/

@[expose] public section

namespace Lemma.Ir

/-- The preservation lemmas of all the families. -/
theorem rankFamilies : RankFamilies where
  leaf := rankFam_leaf
  read := rankFam_read
  apply := rankFam_apply
  given := rankFam_given
  unit := rankFam_unit
  prim := rankFam_prim
  logic := rankFam_logic
  iter := rankFam_iter
  seek := RankFamE.rankFam_seek
  fold := RankFamE.rankFam_fold
  keyed := RankFamE.rankFam_keyed
  size := rankFam_size

/-- **Theorem 2.** An accepted request, for a planned program, has an answer. -/
theorem answerExists_final (c : Ctx) (A : Annotations) (L : Limits) : AnswerExists c A L :=
  answerExists_of_rank (fun c A L hS => progress_rank rankFamilies c A L hS) sweptRank c A L

theorem StructuralSetup.assignment {c : Ctx} {A : Annotations} (hS : StructuralSetup c A) :
    ∃ G : Memo, WeakAssignment c (c.Lower A) G ∧ (∀ π o, G π = some o → FramedR c A π ∧ RankO c A π o) ∧
      ∀ π, FramedR c A π → G π ≠ none :=
  weak_of_progress (c.lower_wf A)
    (@Ctx.lower_trans c A) (hS.progress (hS.preserve_rank rankFamilies))
    (fun M hM π hs => hS.swept_rank (M := M) (π := π) hM hs)

/-- Local preservation suffices to construct the complete finite sweep.
The order, closure of the swept places and overall finiteness follow from
the structure of the program and the current request. -/
theorem StructuralSetup.sweep {c : Ctx} {A : Annotations} (hS : StructuralSetup c A) :
    ∃ es, Execution.Sweep c es := by
  obtain ⟨G, hG, -, -⟩ := hS.assignment
  obtain ⟨es, -, result⟩ := hG.sweep_of_structure hS.shaped hS.scope hS.ann hS.intake
  exact ⟨es,result⟩

end Lemma.Ir
