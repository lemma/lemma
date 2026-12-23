module
public import Proofs.Query.AdvanceChecked
public import Proofs.Query.PushLoop

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world eval.query.ways
open WorldStorage WorldId WorldEnsure NeedStackSpec plan.occurrences.Direct.Insts
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record row stride rep : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {C : Place → Prop}
    {h : heap.Heap} {τ : Place} {state : M} {prior : List Event}

def RoundEnded {α : Type} (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (direct : Result (core.result.Result α storage.Stop × eval.query.world.World × heap.Heap × Unit))
    (r : core.result.Result α storage.Stop × eval.query.world.World × heap.Heap × M) : Prop :=
  WorldEnded m live prior id
    (do let (out,t,g,_) ← direct; ok (out,t,g))
    (r.1,(r.2.1,r.2.2.1),r.2.2.2)

/-- The waiting flag is set before advancing. A successful step removes its
    link without growing the stack. On suspension only the newly demanded
    operands can cause further writes. -/
theorem round_step_checked (b : Lemma.Size.RetryHost host m live word entry place flag record row rep)
    (links : SlotsAt (Option Link) host m live stride)
    (layout : RecordLayout m place flag record row bound)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (stage : Stage c w) (fits : c.Fits) (precision : c.δ = δRust) (again : Again w)
    {W : eval.query.world.World} {ps : List Place} {top : Usize} {rest : List Nat}
    (R : RoundRep nodes c w C W h ps (top.val :: rest))
    (wf : WfHeap nodes h) (atKey : ps[top.val]? = some τ)
    (asked : Asked nodes W h ps (top.val :: rest) [])
    (paid : Passed m prior)
    (budget : ∀ q t g, eval.query.world.World.advance Lemma_irEvalQueryWorldRoundBuffer
        { W with waiting := W.waiting.set top true } h top () = ok (.Err (.Need q),t,g,()) →
      t.table.places.val.length + t.wanted.val.length + 1 ≤ bound)
    (publish : let u := { W with waiting := W.waiting.set top true }
               ∀ r t g, directCompute u h top = ok (.Ok r,t,g) → 2 * Lemma.Size.held t g + 1 ≤ bound)
    (compute : let u := { W with waiting := W.waiting.set top true }
               computeCall (RoundBuffer.Blanket host) u h top state ⦃ r =>
                 WorldEnded m live prior Halt.Stop (directCompute u h top)
                   (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄) :
    W.round_step (RoundBuffer.Blanket host) h top state ⦃ r =>
      RoundEnded m live prior (W.round_step Lemma_irEvalQueryWorldRoundBuffer h top ()) r ⦄ := by
  unfold RoundEnded eval.query.world.World.round_step
  have lt : top.val < ps.length := R.lt _ List.mem_cons_self
  have room : top.val < W.waiting.val.length := by rw [R.core.waitingLen]; exact lt
  simp only [vec_index_mut_ok (List.getElem?_eq_getElem room),bind_ok]
  let u := { W with waiting := W.waiting.set top true }
  have inv : WorldCore nodes c w u h ps :=
    { R.core with waitingLen := (congrArg List.length (alloc.vec.Vec.set_val_eq ..)).trans (List.length_set.trans R.core.waitingLen) }
  obtain ⟨π,hπ,good,fin⟩ := R.todo _ List.mem_cons_self
  cases atKey.symm.trans hπ
  have done : ∀ v : alloc.vec.Vec outcome.Place, u.asked.val[top.val]? = some v →
      v.val.Nodup ∧ ∀ p ∈ v.val, Finished nodes u h ps p := fun v hv =>
    ⟨(asked _ v hv).1,fun p hp => by
      rcases (asked _ v hv).2.2 p hp with f | f | ⟨-,j,-,-,f⟩
      · exact f
      · cases f
      · exact absurd f (above_head R.stack.1)⟩
  have adv := advance_spec stage fits precision again inv wf R.wanted R.making.length atKey good fin done
  have ready := b.records.advance layout stage fits precision again inv wf R.wanted R.making.length
    atKey good fin done paid publish compute
  refine spec_bind ready ?_
  rintro ⟨r,t,g,s⟩ ⟨xs,ax,ans⟩
  dsimp only [uncurry] at ans ⊢
  rcases ans with ⟨active,pass,run⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    rw [spec_ok]
    exact .stopped paid ax stop rfl
  have actual : u.advance Lemma_irEvalQueryWorldRoundBuffer h top () = ok (r,t,g,()) := by
    have eq := restore_three (u.advance Lemma_irEvalQueryWorldRoundBuffer h top ())
    rw [run,bind_ok] at eq
    exact eq
  rw [actual,spec_ok] at adv
  simp only [u] at actual
  rw [actual,bind_ok]
  cases r with
  | Ok x =>
    obtain ⟨ps1,n,step⟩ := adv
    dsimp only at step ⊢
    have length := step.len
    have lt1 : top.val < t.waiting.val.length := by rw [step.core.waitingLen]; omega
    have stack : StackRep t.stack (top.val :: rest) := by rw [step.stack]; exact R.stack
    obtain ⟨ns,remove,-⟩ := spec_imp_exists (remove_spec stack top)
    simp only [vec_index_mut_ok (List.getElem?_eq_getElem lt1),bind_ok,remove,uncurry,spec_ok]
    exact .granted ax active pass rfl
  | Err err =>
    cases err with
    | Stop reason =>
      simp only [bind_ok,uncurry,spec_ok]
      exact .granted ax active pass rfl
    | Need q =>
      obtain ⟨ps1,n,step,flags,-,-,needs,wants,-⟩ := adv
      dsimp only at step flags needs wants ⊢
      obtain ⟨R1,ask1,low⟩ := suspended_round R atKey asked step flags (q := q) wants
      have small := budget q t g actual
      rw [step.core.table.1.length_eq] at small
      refine WorldEnded.after_writes ax paid ?_
      refine spec_bind (push_needs_checked b links layout bytes active pass R1 low q small needs ask1) ?_
      rintro ⟨a,y,z⟩ ⟨ys,bill,res⟩
      dsimp only [uncurry] at res ⊢
      rw [spec_ok]
      rcases res with ⟨alive,through,eq⟩ | ⟨reason,fail,stop,-⟩
      · refine .granted bill alive through ?_
        have call := restore_pair (t.push_needs Lemma_irEvalQueryWorldRoundBuffer q ())
        rw [eq,bind_ok] at call
        simp only [call,bind_ok,uncurry]
      · exact .stopped pass bill stop fail

end Lemma.Ir.Execution
