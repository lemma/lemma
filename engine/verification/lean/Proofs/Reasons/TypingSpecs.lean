module
public import Proofs.Reasons.TypingWalkDefs
public import Proofs.Reasons.TypingShared

/-! The statements that the packages of the proof of `Decide.reasonsTyping` deliver and use: the walk
of `Typed.NoTypeAt` (`NoTypeSpec`), and the reports of each spot (`Piece`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir Lemma.Proofs

namespace Lemma.Link

/-- `no_type_paths` of the root `root` (the expression `e`) of the definition `d`, which has no type
in the scope of the definition: it ends, and gives the paths of `Typed.NoTypeAt`, each once, with the
flag of `Typed.SecondaryAt`. The expression has fewer than `nameLimit` positions (the evidence of its
shape, `Ann.Fits`), and the paths are positions of the evidence, so no more than its nodes. -/
def NoTypeSpec : Prop :=
  ∀ (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (d root : Usize) (dl : Nat) (e : Expr) (a : Ann),
    PlanInputs rp ra P A → NatRep d dl → dl < P.definitions.length →
    ExprRep rp.exprs.nodes.val root.val e → Ann.Fits a e → a.size < nameLimit →
    ¬ Typed.Has P ⟨dl, []⟩ e →
    ∃ found, plan.typing_reasons.no_type_paths rp d root = .ok found ∧
      ∃ Ls : List (List Nat × Bool),
        List.Forall₂ (fun (p : alloc.vec.Vec Usize × Bool) (q : List Nat × Bool) =>
          IndexPathRep p.1 q.1 ∧ p.2 = q.2) found.val Ls ∧
        (∀ q ∈ Ls, Typed.NoTypeAt P ⟨dl, []⟩ e q.1 ∧
          (q.2 = true ↔ Typed.SecondaryAt P ⟨dl, []⟩ e q.1)) ∧
        (∀ ns, Typed.NoTypeAt P ⟨dl, []⟩ e ns → ∃ q ∈ Ls, q.1 = ns) ∧
        (Ls.map Prod.fst).Nodup ∧ Ls.length ≤ a.size ∧
        (∀ q ∈ Ls, (SC.follow SC.annKids q.1 a).isSome)

/-- The spot of the program. -/
def ProgramPiece : Prop :=
  ∀ (dd : PlanData) (P : Program) (A : Annotations) (L : Limits), PlanRep dd P A L →
    P.Representable → Annotations.Representable P A → L.Representable →
    Piece plan.reports.Spot.Program (TyF P A L .program) (TyQ P A L .program)
      (plan.typing_reasons.program_reasons dd.program)

/-- The spot of a measure. -/
def MeasurePiece : Prop :=
  ∀ (dd : PlanData) (P : Program) (A : Annotations) (L : Limits), PlanRep dd P A L →
    P.Representable → Annotations.Representable P A → L.Representable →
    ∀ (i : Usize) (il : Nat), NatRep i il →
    Piece (plan.reports.Spot.Measure i) (TyF P A L (.measure il)) (TyQ P A L (.measure il))
      (plan.typing_reasons.measure_reasons dd.program i)

/-- The spot of a definition. -/
def DefinitionPiece : Prop :=
  ∀ (dd : PlanData) (P : Program) (A : Annotations) (L : Limits), PlanRep dd P A L →
    P.Representable → Annotations.Representable P A → L.Representable →
    ∀ (d : Usize) (dl : Nat), NatRep d dl →
    Piece (plan.reports.Spot.Definition d) (TyF P A L (.definition dl))
      (TyQ P A L (.definition dl)) (plan.typing_reasons.definition_reasons dd.program d)

/-- The spot of the expression of a member. -/
def MemberPiece : Prop :=
  NoTypeSpec → ∀ (dd : PlanData) (P : Program) (A : Annotations) (L : Limits), PlanRep dd P A L →
    P.Representable → Annotations.Representable P A → L.Representable →
    ∀ (sh : plan.Shared), TypingShared dd.program dd.annotations P A sh →
    ∀ (d l : Usize) (dl ll : Nat), NatRep d dl → NatRep l ll →
    Piece (plan.reports.Spot.Member d l) (TyF P A L (.member dl ll)) (TyQ P A L (.member dl ll))
      (plan.typing_reasons.member_reasons dd.program dd.annotations sh
        (plan.reports.Spot.Member d l) d l)

/-- The spot of the size of a unit. -/
def SizePiece : Prop :=
  NoTypeSpec → ∀ (dd : PlanData) (P : Program) (A : Annotations) (L : Limits), PlanRep dd P A L →
    P.Representable → Annotations.Representable P A → L.Representable →
    ∀ (sh : plan.Shared), TypingShared dd.program dd.annotations P A sh →
    ∀ (d m u : Usize) (dl ml ul : Nat), NatRep d dl → NatRep m ml → NatRep u ul →
    Piece (plan.reports.Spot.Size d m u) (TyF P A L (.size dl ml ul)) (TyQ P A L (.size dl ml ul))
      (plan.typing_reasons.size_spot_reasons dd.program dd.annotations sh
        (plan.reports.Spot.Size d m u) (d, m, u))

end Lemma.Link
