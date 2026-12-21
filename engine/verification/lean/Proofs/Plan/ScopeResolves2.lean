module
public import Proofs.Plan.OccParts
public import Proofs.Plan.ScopeResolves
public import Proofs.Plan.ResolutionWrites

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open SC.DiscoveryWriter plan.scope

/-- Each child inherits the parent scope before the corresponding queue
slot is acquired. A denied copy leaves the later siblings unvisited. -/
theorem scopeA_resolves_push {P : Program} {Γ : Scope} {scope : plan.typing.Scope}
    (small : P.Counted) (wf : Γ.WF P) (rep : ScopeRep scope Γ)
    (bl : Γ.binders.length < nodeLimit)
    (node : ir.program.Node) (parts : alloc.vec.Vec Usize)
    (view : ids parts = nodeParts node) (stack : NameQueue)
    (i : Usize) (hi : i.val ≤ parts.val.length)
    (hcap : stack.val.length + (parts.val.length - i.val) ≤ Usize.max)
    (bound : stack.val.length + (parts.val.length - i.val) ≤ nodeLimit) :
    ∃ out, Checks (fun inst state =>
      resolve_parts_loop inst state stack scope node parts.len i) out ∧
      out.val = stack.val ++ (parts.val.drop i.val).map (fun p => (p, scope)) := by
  by_cases hlt : i.val < parts.val.length
  · have active : i < parts.len := by simpa [UScalar.lt_equiv] using hlt
    have read := operand_read view i (List.getElem?_eq_getElem hlt)
    have copy : Checks (fun inst state => inst.child_scope state scope none) scope :=
      Checks.childScope small wf rep bl none scope.binders rfl
    obtain ⟨mid,push,contents⟩ :=
      Checks.resolution stack (parts.val[i.val],scope) (by omega) (by omega)
    have len : mid.val.length = stack.val.length + 1 := by simp [contents]
    obtain ⟨j,inc,eq⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
      (by have := parts.property; scalar_tac))
    have succ : j.val = i.val + 1 := by rw [eq]; simp
    obtain ⟨out,tail,items⟩ := scopeA_resolves_push small wf rep bl node parts view mid j
      (by omega) (by omega) (by omega)
    refine ⟨out,?_,?_⟩
    · apply copy.thenCall
      case success =>
        intro M inst state next h
        unfold resolve_parts_loop
        rw [loop.eq_def]
        simp only [resolve_parts_loop.body,active,ite_true,h,uncurry,bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch,read]
        rfl
      case failure =>
        intro M inst state reason next h
        unfold resolve_parts_loop
        rw [loop.eq_def]
        simp [resolve_parts_loop.body,active,h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      apply push.thenCall tail
      · intro M inst state next h
        erw [h]
        simp [inc,resolve_parts_loop]
        rfl
      · intro M inst state reason next h
        erw [h]
        simp [
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · rw [items,contents,succ,List.drop_eq_getElem_cons hlt]
      simp only [List.map_cons,List.append_assoc,List.singleton_append]
      rfl
  · have last : ¬ i < parts.len := by simp [UScalar.lt_equiv,hlt]
    refine ⟨stack,Checks.constant _ ?_,by simp [List.drop_of_length_le (by omega : parts.val.length ≤ i.val)]⟩
    intro M inst state
    unfold resolve_parts_loop
    rw [loop.eq_def]
    simp [resolve_parts_loop.body,last]
termination_by parts.val.length - i.val

end Lemma.Link
