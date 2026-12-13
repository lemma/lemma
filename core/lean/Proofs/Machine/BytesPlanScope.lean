module
public import Proofs.Machine.BytesPlanOccurrences
public import Proofs.Plan.PremisesFactsLean

/-! Successor rows count applications with multiplicity. The search queue
counts definitions once, even with repeated edges and cycles. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Link Lemma.Ir Lemma.Proofs
open Lemma.plan.occurrences

namespace Lemma.Machine.GlobalBytes

def ReachBuffers (succ : alloc.vec.Vec (alloc.vec.Vec Usize)) (start : Usize) :=
  ∃ seen first stack out,
    plan.scope.reached succ.deref start = ok out ∧
    plan.scope.reached_loop0 succ.deref (alloc.vec.Vec.new Bool) 0#usize = ok seen ∧
    PushRoom seen.val.length 1 ∧
    plan.scope.visit_successors succ.deref start seen (alloc.vec.Vec.new Usize) = ok (first,stack) ∧
    History (reachBody succ.deref) (fun q _ => AcInv succ.val.length q.1 q.2.1 ∧
      PushRoom q.1.val.length 1 ∧ PushRoom q.2.1.val.length idBytes) (first,stack,0#usize) out

theorem reachBuffers {n S succ} (rep : AcSuccRep n S succ) (small : n ≤ nameLimit)
    (edges : ∀ d, d < n → ∀ y ∈ S d, y < n) (start : Usize) (lt : start.val < n) :
    ReachBuffers succ start := by
  obtain ⟨out,run,⟨seen,first,stack,init,len,visit,path⟩,-⟩ :=
    spec_ex (ac_reached_history (S := S) succ.deref (by simpa using rep.1)
      (by simpa using rep.2) edges start lt)
  refine ⟨seen,first,stack,out,run,init,planPrefixes (len.trans_le small) (by decide),visit,
    path.mapWork ?_⟩
  intro q r pending
  have inv := pending.2.1
  exact ⟨rep.1.symm ▸ inv,planPrefixes (inv.1.trans_le small) (by decide),
    planPrefixes ((ac_stack_len inv).trans small) (by decide)⟩

def ScopeBuffers (rp : ir.program.Program) (apps : Slice Application) (sealed : List Bool) :=
  ∃ marks succ out,
    plan.scope.sealed rp apps = ok out ∧ out.val = sealed ∧ PushRoom out.val.length 1 ∧
    plan.scope.sealed_loop0 rp.definitions.len (alloc.vec.Vec.new Bool) 0#usize = ok marks ∧
    PushRoom marks.val.length 1 ∧ plan.scope.successors rp apps = ok succ ∧
    PushRoom succ.val.length chunkBytes ∧
    (∀ row ∈ succ.val, PushRoom row.val.length idBytes) ∧
    ∀ start : Usize, start.val < succ.val.length → ReachBuffers succ start

theorem scopeBuffers {rp ra P A} (hin : PlanInputs rp ra P A) (apps : Slice Application)
    (rep : List.Forall₂ (ApplicationRep rp ra) apps.val (P.applications A)) :
    plan.scope.sealed rp apps ⦃ r => ScopeBuffers rp apps r.val ⦄ := by
  have len := hin.1.1.length_eq
  have defs : rp.definitions.val.length ≤ nameLimit := len.trans_le hin.2.2.2.2.1.2.2.1.1.le
  have small : apps.val.length ≤ nameLimit := rep.length_eq.trans_le
    ((apps_total_le P A).trans hin.2.2.2.2.2.2.1.le)
  obtain ⟨marks,init,eq⟩ := spec_ex (sealed_loop0_spec rp.definitions.len (alloc.vec.Vec.new Bool)
    0#usize (by simp) (by simp [alloc.vec.Vec.new]))
  obtain ⟨succ,call,rows⟩ := spec_ex (ac_successors rp apps (by
    intro a ha
    obtain ⟨x,hx,hrep⟩ := ac_forall₂_mem_left rep ha
    rw [len,hrep.1.1]
    exact ac_app_def_lt hx))
  refine spec_mono (QueryWorld.with_call (sealed_spec hin.1 apps rep)) ?_
  rintro out ⟨run,valid⟩
  refine ⟨marks,succ,out,run,rfl,planPrefixes (valid.1.trans_le (len ▸ defs)) (by decide),
    init,planPrefixes (by simpa [eq] using defs) (by decide),call,
    planPrefixes (rows.1.trans_le defs) (by decide),?_,?_⟩
  · intro row mem
    obtain ⟨d,pos⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨v,hv,idsEq⟩ := rows.2 d ((List.getElem?_eq_some_iff.mp pos).1.trans_eq rows.1)
    rw [pos] at hv
    cases hv
    have le := ac_length_acSucc_le apps.val rp.definitions.val.length d
    rw [← idsEq,List.length_map] at le
    exact planPrefixes (le.trans small) (by decide)
  · intro start lt
    refine reachBuffers rows defs ?_ start (lt.trans_eq rows.1)
    intro d hd y hy
    simp only [acSucc, List.mem_map, List.mem_filter, decide_eq_true_eq] at hy
    obtain ⟨a,⟨-, -, inRange⟩,rfl⟩ := hy
    exact inRange

end Lemma.Machine.GlobalBytes
