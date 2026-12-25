module
public import Proofs.Query.RequiredRulesChecked
public import Proofs.Query.RequiredStepChecked
public import Proofs.Query.ClosureRecord
public import Proofs.Query.StableWideStep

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

theorem RecordHost.wide_operand (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (V : WideEnv z.C z.ctx nodes c z.S P rt fee) (world : z.w₀ = c.widening c.ann)
    (visit : VisitCalls host m live z.C z.ctx nodes c z.S P rt bound)
    (room : 18 * (owed c z.S P rt fee W heap ps + 1) + 1 ≤ bound) :
    OperandCalls host m live bound nodes c none z W heap ps := by
  intro w p π state prior stage cut calm R hp hm here paid
  obtain rfl := stage.wide (fun h => by cases cut.mp h)
  rw [world] at R
  refine spec_mono (b.closure_record layout V visit R hp hm.1 hm room here paid) ?_
  rintro ⟨r,t,g,s⟩ out
  refine ⟨out,?_⟩
  rintro rc rfl
  obtain ⟨xs,ax,⟨_,_,call⟩ | ⟨reason,bad,-⟩⟩ := out
  · obtain ⟨after,_,smaller,-⟩ := ((record_owed V R hp hm).out call).2 rc rfl
    have := held_le_owed (c := c) (S := z.S) (P := P) (rt := rt) (b := fee) t g after
    dsimp only at smaller ⊢
    omega
  · cases bad

theorem RecordHost.wide_step_calls (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (V : WideEnv z.C z.ctx nodes c z.S P rt fee) (world : z.w₀ = c.widening c.ann)
    (E : CutEnv nodes c none z P k)
    (visit : VisitCalls host m live z.C z.ctx nodes c z.S P rt bound)
    (R : Rest z.C z.ctx nodes c z.S W heap ps)
    (room : 18 * (owed c z.S P rt fee W heap ps + 1) + 1 ≤ bound)
    (pending : 3 * (stack.val.length + 2 * z.C.insts + 1) ≤ bound) :
    StepCalls host m live bound nodes c none z W heap ps stack false := by
  have cap := held_le_owed (c := c) (S := z.S) (P := P) (rt := rt) (b := fee) W heap ps
  unfold held at cap
  rw [R.rep.table.1.length_eq] at cap
  refine ⟨by omega,by omega,?_⟩
  intro π origin S0 S ms i I hroom hi hg hm hs hw
  constructor
  · intro paths t S1 p wanted T mode hp wait hwanted
    refine ⟨b.wide_operand (W := {W with paths := paths}) layout V world visit room,?_⟩
    obtain ⟨n,hn⟩ : ∃ n, nodes[p.expr.val]? = some n := by
      obtain ⟨Φ,x⟩ := π
      obtain ⟨-,hx⟩ := hp
      dsimp only at hx
      cases hx <;> exact ⟨_,by assumption⟩
    refine post_mono (wide_form (gl := 0) V E world mode T hroom hp hg hm hs wait hwanted hn) ?_
    rintro ⟨r,t1,w,g,v,⟨⟩⟩ h a rfl
    obtain ⟨⟨ps1,go⟩,-⟩ := h.2 (fun _ h => by cases h)
    have size : owed c z.S P rt fee w g ps1 ≤ owed c z.S P rt fee W heap ps + (z.C.insts + 1) := by
      have hsize := go.size
      simp only [owes,Nat.mul_zero,Nat.add_zero] at hsize
      exact hsize
    have := held_le_owed (c := c) (S := z.S) (P := P) (rt := rt) (b := fee) w g ps1
    dsimp only
    omega
  · refine post_mono (wide_advance (gl := 0) V E world I hroom hi hg hm hs hw
      (wanted := alloc.vec.Vec.new _) (by simp)) ?_
    rintro ⟨r,t,w,g,v,⟨⟩⟩ h q rfl
    obtain ⟨⟨ps1,go⟩,len⟩ := h.2 (fun _ h => by cases h)
    have size := go.size
    simp only [owes,Nat.mul_zero,Nat.add_zero] at size
    have := held_le_owed (c := c) (S := z.S) (P := P) (rt := rt) (b := fee) w g ps1
    unfold held at this
    dsimp only at len ⊢
    constructor <;> omega

end Lemma.Ir.Execution
