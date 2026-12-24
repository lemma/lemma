module
public import Proofs.Reasons.TypingDirect
public import Proofs.Reasons.TypingWalkDefs
public import Proofs.Reasons.TypingShared

/-! The statements that the packages of the proof of `Decide.reasonsTyping` deliver and use: the walk
of `Typed.NoTypeAt` (`NoTypeSpec`), and the reports of each spot (`Piece`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir Lemma.Proofs

namespace Lemma.Link

/-- `no_type_paths` of the root `root` (the expression `e`) of the definition `d`, which has no type
in the scope of the definition: it ends, and gives the paths of `Typed.NoTypeAt` in the order
`PathBefore`, with the flag of `Typed.SecondaryAt`. The expression has fewer than `nodeLimit` positions (the evidence of its
shape, `Ann.Fits`), and the paths are positions of the evidence, so no more than its nodes. -/
def NoTypeSpec : Prop :=
  ∀ (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (d root : Usize) (dl : Nat) (e : Expr) (a : Ann),
    PlanInputs rp ra P A → ∀ members, KeyTableRep members (onTwo (memberAt rp)) →
    NatRep d dl → dl < P.definitions.length →
    ExprRep rp.exprs.nodes.val root.val e → Ann.Fits a e → a.size < nodeLimit →
    ¬ Typed.Has P ⟨dl, []⟩ e →
    ∃ found, plan.typing_reasons.no_type_paths SC.directReports () members rp d root = .ok (.Ok found,()) ∧
      ∃ Ls : List (List Nat × Bool),
        List.Forall₂ (fun (p : alloc.vec.Vec Usize × Bool) (q : List Nat × Bool) =>
          IndexPathRep p.1 q.1 ∧ p.2 = q.2) found.val Ls ∧
        (∀ q ∈ Ls, Typed.NoTypeAt P ⟨dl, []⟩ e q.1 ∧
          (q.2 = true ↔ Typed.SecondaryAt P ⟨dl, []⟩ e q.1)) ∧
        (∀ ns, Typed.NoTypeAt P ⟨dl, []⟩ e ns → ∃ q ∈ Ls, q.1 = ns) ∧
        (Ls.map Prod.fst).Pairwise PathBefore ∧ Ls.length ≤ a.size ∧
        (∀ q ∈ Ls, (SC.follow SC.annKids q.1 a).isSome)

/-- The spot of the program. -/
def ProgramPiece : Prop :=
  ∀ (dd : PlanData) (P : Program) (A : Annotations), PlanRep dd P A →
    P.Fits → Annotations.Fits P A → DataRoom dd.program dd.annotations →
    Piece (RLt (rowAt P A .typing .program)) plan.reports.Spot.Program (TyF P A .program) (TyQ P A .program)
      (fun out => SC.delivered (plan.typing_reasons.program_reasons SC.directReports dd.program ((),out)))

/-- The spot of a measure. -/
def MeasurePiece : Prop :=
  ∀ (dd : PlanData) (P : Program) (A : Annotations), PlanRep dd P A →
    P.Fits → Annotations.Fits P A →
    ∀ (i : Usize) (il : Nat), NatRep i il →
    Piece (RLt (rowAt P A .typing (.measure il))) (plan.reports.Spot.Measure i) (TyF P A (.measure il)) (TyQ P A (.measure il))
      (fun out => SC.delivered (plan.typing_reasons.measure_reasons SC.directReports dd.program i ((),out)))

/-- The spot of a definition. -/
def DefinitionPiece : Prop :=
  ∀ (dd : PlanData) (P : Program) (A : Annotations), PlanRep dd P A →
    P.Fits → Annotations.Fits P A →
    ∀ (members : eval.table.KeyTable), KeyTableRep members (onTwo (memberAt dd.program)) →
    ∀ (d : Usize) (dl : Nat), NatRep d dl →
    Piece (RLt (rowAt P A .typing (.definition dl))) (plan.reports.Spot.Definition d) (TyF P A (.definition dl))
      (TyQ P A (.definition dl)) (fun out => SC.delivered (plan.typing_reasons.definition_reasons SC.directReports members dd.program d ((),out)))

/-- The spot of the expression of a member. -/
def MemberPiece : Prop :=
  NoTypeSpec → ∀ (dd : PlanData) (P : Program) (A : Annotations), PlanRep dd P A →
    P.Fits → Annotations.Fits P A → DataRoom dd.program dd.annotations →
    ∀ (sh : plan.Shared), TypingShared dd.program dd.annotations P A sh →
    ∀ (d l : Usize) (dl ll : Nat), NatRep d dl → NatRep l ll →
    Piece (RLt (rowAt P A .typing (.member dl ll))) (plan.reports.Spot.Member d l) (TyF P A (.member dl ll)) (TyQ P A (.member dl ll))
      (fun out => SC.delivered (plan.typing_reasons.member_reasons SC.directReports dd.program dd.annotations sh
        (plan.reports.Spot.Member d l) d l ((),out)))

/-- The spot of the size of a unit. -/
def SizePiece : Prop :=
  NoTypeSpec → ∀ (dd : PlanData) (P : Program) (A : Annotations), PlanRep dd P A →
    P.Fits → Annotations.Fits P A → DataRoom dd.program dd.annotations →
    ∀ sh, TypingShared dd.program dd.annotations P A sh →
    ∀ (d m u : Usize) (dl ml ul : Nat), NatRep d dl → NatRep m ml → NatRep u ul →
    Piece (RLt (rowAt P A .typing (.size dl ml ul))) (plan.reports.Spot.Size d m u) (TyF P A (.size dl ml ul)) (TyQ P A (.size dl ml ul))
      (fun out => SC.delivered (plan.typing_reasons.size_spot_reasons SC.directReports sh dd.program dd.annotations
        (plan.reports.Spot.Size d m u) (d, m, u) ((),out)))

end Lemma.Link
