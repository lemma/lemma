module
public import Proofs.Query.DecisionJoin
public import Proofs.Query.GatherWrites
import Proofs.Machine.SweepHistory
public import Proofs.Query.RustOutcome

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable Lemma.eval.query.table

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize} {bound : Nat}

variable {nodes : List ir.program.Node} {h : heap.Heap}

/-- A range pushes both endpoints, in order. Even if the second write is denied,
the first is accounted for. The stack never needs more slots than the heap. -/
theorem MergeHost.rigidity (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (hw : WfHeap nodes h) {id : Usize} {x : Value}
    (hx : ValueRep nodes h id.val x) (size : h.cells.val.length ≤ bound) :
    MergeRun m live bound (try_is_rigid (table.IndexBuffer.Blanket host) h id)
      (try_is_rigid directIds h id) := by
  intro state prior here paid
  let active (s : M) := ∃ xs, MergeWrites bound xs ∧ live s (prior ++ xs) ∧ Passed m (prior ++ xs)
  let denied (_ : M) (reason : storage.Stop) :=
    ∃ xs, MergeWrites bound xs ∧ GrowthStop m (prior ++ xs) reason
  have start : active state := ⟨[],.empty,by simpa using here,by simpa using paid⟩
  have run := rigid_traversal hw hx (table.IndexBuffer.Blanket host) active denied
  have write : ∀ (s : M) (stack : alloc.vec.Vec Usize) (j : Usize),
      active s → stack.val.length < h.cells.val.length →
      ∃ next, (∃ dst, plan.typing.Slot.Blanket.store host s stack j = ok (.Ok (),next,dst) ∧
        dst.val = stack.val ++ [j] ∧ active next) ∨
      ∃ reason dst, plan.typing.Slot.Blanket.store host s stack j = ok (.Err reason,next,dst) ∧
        denied next reason := by
    rintro s stack j ⟨xs,cx,alive,pass⟩ lt
    have small := lt_of_lt_of_le lt h.cells.property
    obtain ⟨g,next,res⟩ := SlotsAt.write b.ids width alive pass (v := stack) j small
    have cost := cx.append (.push (g := g) b.wordSize (lt_of_lt_of_le lt size))
    refine ⟨next,?_⟩
    rcases res with ⟨dst,save,push,ready,passed⟩ | ⟨reason,save,stop⟩
    · obtain ⟨v,pushed,grown⟩ := spec_imp_exists (alloc.vec.Vec.push_spec stack j small)
      cases ok_injective (push.symm.trans pushed)
      exact .inl ⟨dst,save,grown,_,cost,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩
    · exact .inr ⟨reason,stack,save,_,cost,by rwa [← List.append_assoc]⟩
  obtain ⟨⟨r,next⟩,call,res⟩ := spec_imp_exists (run write state start)
  cases r with
  | Err reason =>
    obtain ⟨xs,cx,stop⟩ := show denied next reason from res
    exact ⟨xs,cx,next,.inr ⟨reason,call,stop⟩⟩
  | Ok rigid =>
    obtain ⟨⟨xs,cx,alive,pass⟩,eq⟩ := show active next ∧ (rigid = true ↔ x.Rigid) from res
    obtain ⟨_,direct,v,rfl,iff⟩ := spec_imp_exists (is_rigid_spec hw hx)
    have same : rigid = v := Bool.eq_iff_iff.mpr (eq.trans iff.symm)
    exact ⟨xs,cx,next,.inl ⟨rigid,call,alive,pass,by rwa [same]⟩⟩

/-- Classification of one concrete result, including the possibly empty
set for a final violation and the range stack of a numeric result. -/
theorem MergeHost.outcome (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (hw : WfHeap nodes h)
    {o : eval.outcome.Outcome} {O : Outcome} (rep : OutcomeRep nodes h o O)
    (size : h.cells.val.length ≤ bound) (pos : 0 < bound) :
    MergeRun m live bound (Rep.try_of_outcome (table.IndexBuffer.Blanket host) h o)
      (Rep.try_of_outcome directIds h o) := by
  intro state prior here paid
  cases rep with
  | @violation v ss hne hs =>
    have decision := veto_status_spec (OutcomeRep.violation hne hs)
    obtain ⟨xs,cx,next,res⟩ := b.empty_parts_checked width here paid
    refine ⟨xs,cx.mono (Nat.zero_le _),next,?_⟩
    rcases res with ⟨p,call,active,pass,direct⟩ | ⟨reason,call,stop⟩
    · simp only [Rep.try_of_outcome,decision,bind_ok]
      cases (Outcome.violation ss hne).vetoStatus
      · refine .inl ⟨.Top p,?_,active,pass,?_⟩ <;>
          simp only [call,direct_empty_parts,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      · refine .inl ⟨.Plain true p,?_,active,pass,?_⟩ <;>
          simp only [call,direct_empty_parts,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    · refine .inr ⟨reason,?_,stop⟩
      simp only [Rep.try_of_outcome,decision,bind_ok]
      cases (Outcome.violation ss hne).vetoStatus <;>
        simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
  | @val v x hx =>
    obtain ⟨xs,cx,mid,⟨rigid,call,active,pass,direct⟩ | ⟨reason,call,stop⟩⟩ :=
      b.rigidity width hw hx size here paid
    case inr =>
      refine ⟨_,cx,mid,.inr ⟨reason,?_,stop⟩⟩
      simp [Rep.try_of_outcome,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    simp only [Rep.try_of_outcome,call,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    cases rigid
    case true =>
      exact ⟨_,cx,mid,.inl ⟨.Single v,rfl,active,pass,rfl⟩⟩
    simp only [Bool.false_eq_true,↓reduceIte]
    obtain ⟨ys,cy,next,⟨p,empty,ready,passed,start⟩ | ⟨reason,empty,stop⟩⟩ :=
      b.empty_parts_checked width active pass
    case inr =>
      refine ⟨_,cx.append (cy.mono (Nat.zero_le _)),next,.inr ⟨reason,?_,by rwa [← List.append_assoc]⟩⟩
      simp [empty,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    have cost := cx.append (cy.mono (Nat.zero_le _))
    have hpr := parts_empty_spec nodes h
    rw [start,spec_ok] at hpr
    obtain ⟨⟨ls,hl,fl⟩,⟨ins,hi,fi⟩,⟨os,ho,fo⟩⟩ := hpr
    cases fl; cases fi; cases fo
    obtain ⟨_,dr,rigid,rfl,eq⟩ := spec_imp_exists (is_rigid_spec hw hx)
    rw [direct] at dr
    cases ok_injective dr
    have hnr : ¬ x.Rigid := fun h => by simpa using eq.mpr h
    simp only [empty,direct_empty_parts,start,uncurry,bind_ok]
    generalize hvn : v.val = vn at hx
    cases hx with
    | bool hc => exact absurd (.scalar (by simp [view])) hnr
    | num hc => exact absurd (.scalar (by simp [view])) hnr
    | @amt _ _ _ _ _ n hc => exact absurd (.scalar (by cases n <;> simp [view])) hnr
    | text hc => exact absurd (.scalar (by simp [view])) hnr
    | range hc ha hb =>
      rw [← hvn] at hc
      obtain ⟨zs,cz,last,res⟩ := b.decision_insert width ready passed ho pos (by simp; scalar_tac) v
      refine ⟨_,cost.append cz,last,?_⟩
      rw [← List.append_assoc,← List.append_assoc]
      rcases res with ⟨added,dst,insert,alive,ok',result⟩ | ⟨reason,dst,insert,stop⟩
      · refine .inl ⟨.Plain false {p with other := dst},?_,alive,ok',?_⟩ <;>
          simp only [given_index_cell h v _ hc,insert,direct_insert_id,result,uncurry,bind_ok]
      · refine .inr ⟨reason,?_,stop⟩
        simp [given_index_cell h v _ hc,insert,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    | list hc | keyed hc =>
      rw [← hvn] at hc
      obtain ⟨zs,cz,last,res⟩ := b.decision_insert width ready passed hl pos (by simp; scalar_tac) v
      refine ⟨_,cost.append cz,last,?_⟩
      rw [← List.append_assoc,← List.append_assoc]
      rcases res with ⟨added,dst,insert,alive,ok',result⟩ | ⟨reason,dst,insert,stop⟩
      · refine .inl ⟨.Plain false {p with lists := dst},?_,alive,ok',?_⟩ <;>
          simp only [given_index_cell h v _ hc,insert,direct_insert_id,result,uncurry,bind_ok]
      · refine .inr ⟨reason,?_,stop⟩
        simp [given_index_cell h v _ hc,insert,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    | inst hc =>
      rw [← hvn] at hc
      obtain ⟨zs,cz,last,res⟩ := b.decision_insert width ready passed hi pos (by simp; scalar_tac) v
      refine ⟨_,cost.append cz,last,?_⟩
      rw [← List.append_assoc,← List.append_assoc]
      rcases res with ⟨added,dst,insert,alive,ok',result⟩ | ⟨reason,dst,insert,stop⟩
      · refine .inl ⟨.Plain false {p with insts := dst},?_,alive,ok',?_⟩ <;>
          simp only [given_index_cell h v _ hc,insert,direct_insert_id,result,uncurry,bind_ok]
      · refine .inr ⟨reason,?_,stop⟩
        simp [given_index_cell h v _ hc,insert,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]

theorem MergeHost.add_outcome (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (hw : WfHeap nodes h)
    {o : eval.outcome.Outcome} {O : Outcome} (rep : OutcomeRep nodes h o O)
    {r : Rep} {A : ARep} (current : RepRep nodes h r A)
    (size : h.cells.val.length ≤ bound) (space : A.size + 1 ≤ bound)
    (room : bound + 2 ≤ Usize.max) :
    MergeRun m live bound (Rep.try_add (table.IndexBuffer.Blanket host) h r o)
      (Rep.try_add directIds h r o) := by
  intro state prior here paid
  obtain ⟨xs,cx,mid,⟨one,call,active,pass,direct⟩ | ⟨reason,call,stop⟩⟩ :=
    b.outcome width hw rep size (by omega) here paid
  case inr =>
    refine ⟨_,cx,mid,.inr ⟨reason,?_,stop⟩⟩
    simp [Rep.try_add,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  have result := rep_of_outcome_spec hw rep
  simp only [Rep.of_outcome,direct,uncurry,bind_ok,plan.types.copied,spec_ok] at result
  obtain ⟨ys,cy,next,res⟩ := b.join_reps width current result
    (by have := ofOutcome_size O; omega) room active pass
  refine ⟨_,cx.append cy,next,?_⟩
  simp only [Rep.try_add,call,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    ← List.append_assoc]
  exact res

end Lemma.Ir.Execution
