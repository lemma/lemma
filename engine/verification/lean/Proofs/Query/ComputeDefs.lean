module

public import Proofs.Query.WorldRecall
public import Proofs.QueryRecordElems
public import Proofs.Query.FollowAlone

/-! What the rules of `World::compute` (`world.rs`) give beside `Post`: the abstract step
(`StepHyp`), the paths that a supplied value names (`KnownOk`), and the records that `elements`
recalls (`ElemUses`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record

/-- The fields of `Record.Hyp` that the abstract step gives, for some set of outcomes `S`. -/
def StepHyp (w : Late.World) (π : Place) (C : ARep) (sr : List Place) : Prop :=
  ∃ S : Outcome → Prop, Exact (Clo S) C ∧ (∀ o, S o → Late.MayOut w π o) ∧
    (∀ o, StepOut w π o → S o ∨ GivenOut w π o ∨ RecordJoin.PickOut w π o) ∧
    (∀ M rs o ρ, Late.AStepOwn w M π rs o → Valid w M rs → ρ ∈ rs →
      ρ ∈ sr ∨ PickElemRead w π ρ ∨ KeyElemRead w π ρ) ∧
    (∀ ρ ∈ sr, ∃ M rs o, Late.AStepOwn w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) ∧
    (∀ o, RecordJoin.LateMemberOut w π o → S o)

/-- What `named_by` gives for the paths that the value supplied for `π` names, when `π` is a `given`
that no argument binds (`FollowOk`); nothing is met at another place. -/
def KnownOk (nodes : List ir.program.Node) (heap : eval.heap.Heap) (w : Late.World) (π : Place)
    (f : eval.paths.Followed) : Prop :=
  (∀ (Φ : Frame) (l : Nat) (fb : Option Expr) (rv : ReqVal) (D : Definition) (m : MemberDecl),
    π = ⟨Φ, .given l fb⟩ → Φ.instance.argument l = none →
    w.ctx.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
    w.ctx.req (Φ.keyOf l) = some rv →
      Follow.FollowOk w w.ctx.ann nodes heap (Shape w.ctx Φ.instance.definition l m.ty rv) rv f) ∧
  ((∀ (Φ : Frame) (l : Nat) (fb : Option Expr) (rv : ReqVal), π = ⟨Φ, .given l fb⟩ →
    Φ.instance.argument l = none → w.ctx.req (Φ.keyOf l) ≠ some rv) → f.met.val = [])

/-- The records that `elements` recalls are exact: the fields of `Record.Uses` for the places `rd`
read. -/
structure ElemUses (w : Late.World) (R : Place → ARec) (π : Place) (rd : List Place) : Prop where
  pass : ∀ ρ ∈ rd, Place.Flows π ρ → Late.ARec.Rep w ρ (R ρ)
  operand : ∀ e l ds ty, π.expr = .project e l ds ty → Late.ARec.Rep w ⟨π.frame, e⟩ (R ⟨π.frame, e⟩)
  member : ∀ e l ds ty j m, π.expr = .project e l ds ty →
    Late.MayOut w ⟨π.frame, e⟩ (.val (.inst j)) → memberOf? w j l = some m →
    ⟨j.frame l, m.expr⟩ ∈ rd → Late.ARec.Rep w ⟨j.frame l, m.expr⟩ (R ⟨j.frame l, m.expr⟩)
  endElem : ∀ l first v ts e Ψ, (π.expr = .first l ∧ first = true ∨ π.expr = .last l ∧ first = false) →
    ¬ Late.MayBePresent w ⟨π.frame, l⟩ → Late.MayOut w ⟨π.frame, l⟩ (.val v) → v.asList? = some ts →
    endOf first ts = some (.pending e Ψ) → Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)
  findCond : ∀ l c v ts k t, π.expr = .find l c → ¬ Late.MayBePresent w ⟨π.frame, l⟩ →
    Late.MayOut w ⟨π.frame, l⟩ (.val v) → v.asList? = some ts → ts[k]? = some t →
    (∀ k' t', k' < k → ts[k']? = some t' → Late.MayOut w (condPlace π c t' k') (.val (.bool false))) →
    Late.ARec.Rep w (condPlace π c t k) (R (condPlace π c t k))
  findElem : ∀ l c v ts k e Ψ, π.expr = .find l c → ¬ Late.MayBePresent w ⟨π.frame, l⟩ →
    Late.MayOut w ⟨π.frame, l⟩ (.val v) → v.asList? = some ts → ts[k]? = some (.pending e Ψ) →
    (∀ k' t', k' < k → ts[k']? = some t' → Late.MayOut w (condPlace π c t' k') (.val (.bool false))) →
    Late.MayOut w (condPlace π c (.pending e Ψ) k) (.val (.bool true)) → Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)

/-- The places whose elements and families `elements` adds. -/
noncomputable def elemSrcs (w : Late.World) (R : Place → ARec) (π : Place) (rd : List Place) :
    List Place :=
  passSrc π rd ++ memberSrc w R π rd ++ pickedSrc w R π ++ endSrc R π ++ foundSrc R π

end Lemma.Link.WorldEnsure
