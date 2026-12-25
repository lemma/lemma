module
public import Proofs.Query.RequiredRoundChecked
public import Proofs.Query.ReturnChecked
public import Proofs.Query.SizeRequired

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable RequiredLoop
open query.machine plan.occurrences.Direct.Insts WorldStorage
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride : Usize}
    {bound : Nat} {ms : Requireds} {Z : Option Sizes} {nodes : List ir.program.Node}
    {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW.Family Lemma.Link.Lists WorldEnsure


variable {wanted : alloc.vec.Vec eval.outcome.Place}


open Classical
variable {z : Sizes}

variable {origin : SolveStart} {collect : Bool} {S0 : Place → Set Key}


variable {π₀ : Place} {stack : alloc.vec.Vec Usize}

open Lemma.Size

variable {P fee k : Nat} {rt : Rate}
variable {e : Nat}

/-- Checked visits charge only outstanding accepting places. -/
def CutVisits (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (bound : Nat) (nodes : List ir.program.Node) (c : Ctx) (dp : Option Nat)
    (z : Sizes) (P k : Nat) : Prop :=
  ∀ {w : Late.World} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {p : eval.outcome.Place} {π : Place} {state : M} {prior : List Event},
    Stage (requestContext c dp) w → (w.cut ↔ dp.isSome = true) →
    Calm (requestContext c dp) (dp.getD 0) w (WorldEnsure.Done W ps) →
    Rested z.C z.ctx nodes (requestContext c dp) w z.w₀ z.S W heap ps →
    PlaceRep nodes heap p π → Late.MadeP w c.ann z.S π →
    18 * (owedCut P k W heap + 1) + 1 ≤ bound →
    live state prior → Passed m prior →
    W.try_ensure (query.world.RoundBuffer.Blanket host) heap p state ⦃ r =>
      WorldEnded m live prior id (W.ensure heap p) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄

theorem RecordHost.cut_operand (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (fits : (requestContext c dp).Fits) (precision : (requestContext c dp).δ = δRust)
    (E : CutEnv nodes c dp z P k)
    (visit : CutVisits host m live bound nodes c dp z P k)
    (room : 18 * (owedCut P k W heap + 1) + 1 ≤ bound) :
    OperandCalls host m live bound nodes c dp z W heap ps := by
  intro w p π state prior stage cut calm R hp hm here paid
  refine spec_mono (b.return_record layout stage fits precision R.rep calm R.wf hp hm.1 paid ?_
    (visit stage cut calm R hp hm room here paid)) ?_
  · intro i t g call
    have := ((ensure_cut E stage cut calm R hp hm).out call).2 i rfl
    have le := held_le_owedCut (P := P) (b := k) t g
    dsimp only at this
    omega
  rintro ⟨r,t,g,s⟩ out
  refine ⟨out,?_⟩
  rintro rc rfl
  obtain ⟨xs,ax,⟨_,_,call⟩ | ⟨reason,bad,-⟩⟩ := out
  · have := ((record_cut E stage cut calm R hp hm).out call).2 rc rfl
    have le := held_le_owedCut (P := P) (b := k) t g
    dsimp only at this ⊢
    omega
  · cases bad

theorem RecordHost.cut_step_calls (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (fits : (requestContext c dp).Fits) (precision : (requestContext c dp).δ = δRust)
    (E : CutEnv nodes c dp z P k)
    (visit : CutVisits host m live bound nodes c dp z P k)
    (T : St (some z) nodes c dp S ms W heap ps)
    (he : NodesWithin nodes c.prog needLen e)
    (room : 18 * (owedCut P k W heap + requiredStepAdds e z.C.insts + 1) + 1 ≤ bound)
    (pending : 3 * (stack.val.length + 2 * z.C.insts + 1) ≤ bound) :
    StepCalls host m live bound nodes c dp z W heap ps stack collect := by
  have cap := held_le_owedCut (P := P) (b := k) W heap
  unfold held at cap
  rw [T.world.table.1.length_eq] at cap
  unfold requiredStepAdds at room
  refine ⟨by omega,by omega,?_⟩
  intro π origin S0 S ms i I hroom hi hg hm hs hw
  constructor
  · intro paths t S1 p wanted T mode hp wait hwanted
    have reserve : 18 * (owedCut P k W heap + 1) + 1 ≤ bound := by omega
    refine ⟨b.cut_operand (W := {W with paths := paths}) layout fits precision E visit reserve,?_⟩
    obtain ⟨n,hn⟩ : ∃ n, nodes[p.expr.val]? = some n := by
      obtain ⟨Φ,x⟩ := π
      obtain ⟨-,hx⟩ := hp
      dsimp only at hx
      cases hx <;> exact ⟨_,by assumption⟩
    have progEq : (base c dp).ctx.prog = c.prog := by cases dp <;> rfl
    have hne := he _ n _ hn hp.2 (by rw [← progEq]; exact Works.good_hasExpr (w := base c dp) hg.1)
    unfold needLen at hne
    refine post_mono (form_set_within E fits precision T hroom hp hg hm hs wait hwanted hn) ?_
    rintro ⟨r,t1,w,g,v,⟨⟩⟩ h a rfl
    have cost : owedCut P k w g ≤ owedCut P k W heap + (formLen n + 3 * z.C.insts) :=
      h.1.size (fun _ h => by cases h)
    have := held_le_owedCut (P := P) (b := k) w g
    dsimp only
    omega
  · refine post_mono (required_advance_size E fits precision I hroom hi hg hm hs hw
      (wanted := alloc.vec.Vec.new _) (by simp) he) ?_
    rintro ⟨r,t,w,g,v,⟨⟩⟩ h q rfl
    have cost := h.1.size (fun _ h => by cases h)
    have := held_le_owedCut (P := P) (b := k) w g
    unfold held at this
    dsimp only at cost h ⊢
    constructor <;> omega

end Lemma.Ir.Execution
