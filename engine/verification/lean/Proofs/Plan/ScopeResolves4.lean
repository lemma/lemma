module
public import Proofs.Plan.ScopeAdvance

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open SC.DiscoveryWriter plan.scope

/-- Each iteration consumes one node of the fitted annotation. A body
whose operand has no list type contributes no new scope. -/
theorem scopeA_resolves_loop (hW : scopeA_TypedWF)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A)
    {members : eval.table.KeyTable} (hidx : KeyTableRep members (onTwo (memberAt rp)))
    {N : Nat} (hN : N < Usize.max) (hNn : N < nodeLimit)
    (stack : NameQueue) (next : Usize) (L : List (Expr × Scope × Nat))
    (index : next.val ≤ stack.val.length)
    (items : List.Forall₂ (scopeA_RItem P rp.exprs.nodes.val N) (stack.val.drop next.val) L)
    (bound : next.val + (L.map (·.2.2)).sum ≤ N) :
    Classifies (fun inst state => resolves_loop inst state members rp stack next true)
      (∀ p ∈ L, P.Resolves p.2.1 p.1) := by
  by_cases active : next.val < stack.val.length
  · have more := (vec_len_lt stack next).mpr active
    rw [List.drop_eq_getElem_cons active] at items
    cases items with
    | cons current rest =>
      rename_i p tail
      obtain ⟨E,Γ,c⟩ := p
      obtain ⟨it,sc,hit⟩ : ∃ it sc, stack.val[next.val]? = some (it,sc) :=
        ⟨_,_,List.getElem?_eq_getElem active⟩
      have read := (List.getElem?_eq_some_iff.mp hit).2
      rw [read] at current
      have length := rest.length_eq
      simp only [List.length_drop] at length
      have tailBound := scopeA_ritems_len rest
      simp only [List.map_cons,List.sum_cons] at bound
      obtain ⟨valid,out,step,result⟩ := scopeA_advance hW hin hidx hit current (by omega) hN hNn
      obtain ⟨j,inc,eq⟩ := spec_imp_exists (Usize.add_spec (x := next) (y := 1#usize)
        (by have := stack.property; scalar_tac))
      have succ : j.val = next.val + 1 := by rw [eq]; simp
      have verdict : Classifies (fun inst state => resolves_loop inst state members rp out j valid)
          (∀ p ∈ (E,Γ,c) :: tail, P.Resolves p.2.1 p.1) := by
        cases valid with
        | false =>
          change ¬ P.Resolves Γ E at result
          refine ⟨false,Checks.constant _ ?_,by simp [result]⟩
          intro M inst state
          unfold resolves_loop
          rw [loop.eq_def]
          simp [resolves_loop.body]
        | true =>
          obtain ⟨pushed,children,slots,related,cost,sem⟩ := result
          have size : j.val ≤ out.val.length := by
            rw [slots,List.length_append,consumed,alloc.vec.Vec.set_val_eq,List.length_set]
            omega
          have suffix : List.Forall₂ (scopeA_RItem P rp.exprs.nodes.val N)
              (out.val.drop j.val) (tail ++ children) := by
            rw [slots,consumed,alloc.vec.Vec.set_val_eq,succ,
              List.drop_append_of_le_length (by rw [List.length_set]; omega),
              List.drop_set_of_lt (by omega)]
            exact List.rel_append rest related
          have budget : j.val + ((tail ++ children).map (·.2.2)).sum ≤ N := by
            rw [List.map_append,List.sum_append]
            omega
          rw [List.forall_mem_cons,sem,and_comm,← List.forall_mem_append]
          exact scopeA_resolves_loop hW hin hidx hN hNn out j (tail ++ children) size suffix budget
      obtain ⟨b,run,ok⟩ := verdict
      refine ⟨b,step.thenCall run ?_ ?_,ok⟩
      · intro M inst state mid h
        unfold resolves_loop
        rw [loop.eq_def]
        simp only [resolves_loop.body,ite_true,more,h,uncurry,bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch,inc]
      · intro M inst state reason mid h
        unfold resolves_loop
        rw [loop.eq_def]
        simp [resolves_loop.body,more,h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  · have last : ¬ next < stack.len := fun h => active ((vec_len_lt stack next).mp h)
    rw [List.drop_of_length_le (by omega : stack.val.length ≤ next.val)] at items
    cases items
    refine ⟨true,Checks.constant _ ?_,by simp⟩
    intro M inst state
    unfold resolves_loop
    rw [loop.eq_def]
    simp [resolves_loop.body,last]
termination_by N - next.val

theorem scopeA_resolves (hW : scopeA_TypedWF)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A)
    {members : eval.table.KeyTable} (hidx : KeyTableRep members (onTwo (memberAt rp)))
    (d expr : Usize) (dl : Nat) (e : Expr) (hd : NatRep d dl)
    (hE : ExprRep rp.exprs.nodes.val expr.val e) (N : Nat) (hC : scopeA_Cnt e N)
    (hN : N < Usize.max) (hNn : N < nodeLimit) :
    Classifies (fun inst state => resolves inst state members rp d expr) (P.Resolves ⟨dl,[]⟩ e) := by
  let root : plan.typing.Scope := ⟨d,alloc.vec.Vec.new ir.syntax.Ty⟩
  have pos := hC.pos
  obtain ⟨stack,start,slots⟩ := Checks.resolution (alloc.vec.Vec.new _) (expr,root)
    (by simp; omega) (by simp; omega)
  have entries : List.Forall₂ (scopeA_RItem P rp.exprs.nodes.val N) (stack.val.drop (0#usize).val)
      [(e,⟨dl,[]⟩,N)] := by
    simp only [slots,show (0#usize).val = 0 by rfl,List.drop_zero]
    refine .cons ⟨hE,⟨hd,?_⟩,?_,hC,?_⟩ .nil
    · simp [root]
    · intro T hT; simp at hT
    · simp
  obtain ⟨b,run,result⟩ := scopeA_resolves_loop hW hin hidx hN hNn stack 0#usize _
    (by simp) entries (by simp)
  refine ⟨b,start.thenCall run ?_ ?_,by simpa using result⟩
  · intro M inst state mid h
    unfold resolves
    erw [h]
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  · intro M inst state reason mid h
    unfold resolves
    erw [h]
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

end Lemma.Link
