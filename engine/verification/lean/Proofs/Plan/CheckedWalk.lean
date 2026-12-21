module
public import Proofs.Plan.CheckedChildren
public import Proofs.Plan.WalkEvents
public import Proofs.Plan.OccurrenceStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom
open plan.occurrences HeapSpec

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {stride : Usize} {g : WalkGrowth}
  {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}

private theorem walk_unfold (inst : RootBuffer M) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (out : alloc.vec.Vec Occurrence) (s : M)
    (stack : alloc.vec.Vec Occurrence) (top : Usize) :
    walk_stack_loop inst rp ra out s stack top = (do
      let action ← walk_stack_loop.body inst rp ra out s stack top
      match action with
      | .cont q => walk_stack_loop inst rp ra q.1 q.2.1 q.2.2.1 q.2.2.2
      | .done x => ok x) := by
  unfold walk_stack_loop
  rw [loop.eq_def]
  congr 1
  funext action
  cases action <;> rfl

theorem checked_visits {state : M} {prior : List Event} {T : List (Expr × Bool × Ann)}
    (root : Nat)
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    (hin : WalkInputs rp ra P A) (has : ∀ it ∈ T, P.HasExpr it.1)
    (small : T.length ≤ Usize.max) (room : T.length * stride.val < 2 ^ (m.bits - 1))
    (out stack : alloc.vec.Vec Occurrence) (top : Usize) (v : alloc.vec.Vec Occurrence)
    (O Lr : Occurrences)
    (hO : List.Forall₂ (OccurrenceRep rp ra) out.val O)
    (hS : List.Forall₂ (OccurrenceRep rp ra) (stack.val.take top.val) Lr)
    (hT : T = O ++ Lr.reverse.flatMap occOf)
    (physical : g.observedVisits (WritesAt host m live stride rp ra) stride.val root prior O Lr
      out.val.length top.val stack.val.length (T.drop out.val.length))
    (trace : Lemma.Machine.History (occBody rp ra) (fun q _ => OccPending rp ra T q)
      (out,(),stack,top) (.Ok (),v,())) :
    let history := prior ++ g.visits stride.val root out.val.length top.val stack.val.length
      (T.drop out.val.length)
    ∃ next, (walk_stack_loop (RootBuffer.Blanket host) rp ra out state stack top =
        ok (.Ok (),v,next) ∧ live next history ∧ Passed m history) ∨
      ∃ old bytes, walk_stack_loop (RootBuffer.Blanket host) rp ra out state stack top =
        ok (.Err .Refused,old,next) ∧
        ∀ rest, ResourceFailureAt m (history ++ rest) (.refused bytes) := by
  dsimp only
  have pending : OccPending rp ra T (out,(),stack,top) := by
    cases trace with
    | stop _ cost => exact cost
    | more _ cost _ => exact cost
  obtain ⟨_,_,_,_,_,htl,hsl⟩ := pending
  dsimp only at htl hsl
  have hOl := hO.length_eq
  have len := hS.length_eq
  rw [List.length_take] at len
  rw [walk_unfold]
  by_cases active : top > 0#usize
  · obtain ⟨top1,sub,htop1⟩ := usize_sub_ok (x := top) (y := 1#usize) (by scalar_tac)
    have htop0 : 0 < top.val := by scalar_tac
    have hlt1 : top1.val < stack.val.length := by scalar_tac
    have hs2 : stack.val[top1.val]? = some stack.val[top1.val] := List.getElem?_eq_getElem hlt1
    have hLrlen : Lr.length = top.val := by omega
    obtain ⟨Lr0, it, rfl⟩ : ∃ Lr0 it, Lr = Lr0 ++ [it] :=
      ⟨Lr.dropLast, Lr.getLast (by intro h; rw [h] at hLrlen; simp at hLrlen; omega),
        (List.dropLast_append_getLast _).symm⟩
    have hLr0 : Lr0.length = top1.val := by
      simp only [List.length_append, List.length_singleton] at hLrlen; scalar_tac
    have htk : stack.val.take top.val = stack.val.take top1.val ++ [stack.val[top1.val]] := by
      have : top.val = top1.val + 1 := by scalar_tac
      rw [this, List.take_add_one, List.getElem?_eq_getElem hlt1]
      simp
    rw [htk] at hS
    obtain ⟨hS0, hSo⟩ := forall₂_concat_inv hS
    obtain ⟨e', b', a'⟩ := it
    obtain ⟨hE, hb, hX⟩ := hSo
    simp only at hE hb hX
    have hit : (e', b', a') ∈ T := mem_of_mem_pending hT (by simp)
    have hHE : P.HasExpr e' := has _ hit
    have hpl := hasExpr_parts_of_counted hin.2.2.2.2.1.2.2.1 hHE
    obtain ⟨node,count,kv,get,cnt,_,hkrel,limit,view⟩ := children_view (rp := rp) hin.2.2.2.1
      stack.val[top1.val] e' a' hE hX hpl
    have lookup : rp.exprs.nodes.val[stack.val[top1.val].expr.val]? = some node := get
    rw [hb] at hkrel
    have hkl := hkrel.length_eq
    let tail := (kidsOf b' a' e' ++ Lr0.reverse).flatMap occOf
    have split : T = O ++ (e',b',a') :: tail := by
      rw [hT,List.reverse_append,List.reverse_singleton,List.singleton_append,List.flatMap_cons,
        occOf_cons,List.cons_append]
      simp only [tail,List.flatMap_append]
    have left := flatMap_occOf_length (kidsOf b' a' e' ++ Lr0.reverse)
    change _ ≤ tail.length at left
    rw [List.length_append,List.length_reverse] at left
    have total : T.length = O.length + (tail.length + 1) := by
      rw [split,List.length_append,List.length_cons]
    have bound : top1.val + kv.val.length < Usize.max := by omega
    obtain ⟨r,kids,⟨stack1,top2⟩,rfl,h2,h3,h4⟩ := spec_imp_exists
      (push_kids_spec kv stack top1 count (by omega) limit view bound)
    dsimp only at h2 h3 h4
    have drop : T.drop out.val.length = (e',b',a') :: tail := by
      rw [hOl,split,List.drop_left]
    have countEq : (Expr.children b' a' e').length = kv.val.length := by
      simp [hkl,kidsOf]
    have topEq : top.val - 1 = top1.val := by scalar_tac
    rw [drop,WalkGrowth.observedVisits,countEq,topEq,List.dropLast_concat] at physical
    rw [drop,WalkGrowth.visits,countEq,topEq,← List.append_assoc,← List.append_assoc]
    simp only [walk_stack_loop.body,active,↓reduceIte,sub,vec_index_ok hs2,bind_ok]
    obtain ⟨s,write⟩ := checked_write (value := stack.val[top1.val]) (physical.1 here passed out rfl hO)
      here passed width (by omega) (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) room)
    rcases write with ⟨out1,ordinary,written,alive,success⟩ | ⟨refused,failure⟩
    · simp only [written,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        vec_index_ok lookup,push_children,cnt]
      obtain ⟨w,wd,len1⟩ := direct_write false out stack.val[top1.val] (by omega)
      rw [ordinary,ok.injEq,Prod.mk.injEq,Prod.mk.injEq] at wd
      have eq := wd.2.2
      subst w
      have nextTrace : Lemma.Machine.History (occBody rp ra) (fun q _ => OccPending rp ra T q)
          (out1,(),stack1,top2) (.Ok (),v,()) := by
        cases trace with
        | stop call cost =>
          simp only [↓reduceIte,occBody,walk_stack_loop.body,active,sub,vec_index_ok hs2,bind_ok,
            ordinary,uncurry,core.result.Result.Insts.CoreOpsTry.branch,vec_index_ok lookup,push_children,cnt,kids] at call
          cases ok_injective call
        | more call cost path =>
          simp only [occBody,walk_stack_loop.body,active,↓reduceIte,sub,vec_index_ok hs2,bind_ok,
            ordinary,uncurry,core.result.Result.Insts.CoreOpsTry.branch,vec_index_ok lookup,push_children,cnt,kids,
            ok.injEq,ControlFlow.cont.injEq] at call
          rwa [← call] at path
      obtain ⟨next,children⟩ := checked_children (g := g.stack root) width alive success stack top1 count view
        hlt1.le (by omega) (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) room)
        (items := Lr0 ++ (kidsOf b' a' e').reverse)
        (by rw [List.take_of_length_le limit]; exact List.rel_append hS0 (List.rel_reverse hkrel))
        (by rw [min_eq_right limit]; exact physical.2.1) stack1 top2 kids
      rw [min_eq_right limit] at children
      rcases children with ⟨checked,funded,complete⟩ | ⟨old,bytes,err,fail⟩
      · simp only [checked,bind_ok,uncurry]
        have nextLength : out1.val.length = out.val.length + 1 := by simp [len1]
        have nextDrop : T.drop out1.val.length = tail := by
          rw [nextLength,← List.drop_drop,drop,List.drop_one,List.tail_cons]
        have stopped := checked_visits root width funded complete hin has small room
          out1 stack1 top2 v (O ++ [(e',b',a')]) (Lr0 ++ (kidsOf b' a' e').reverse)
          (by rw [len1]; exact List.rel_append hO (.cons ⟨hE,hb,hX⟩ .nil))
          (by rw [h3]; exact List.rel_append hS0 (List.rel_reverse hkrel))
          (by rw [split,List.reverse_append,List.reverse_reverse,List.append_assoc]; rfl)
          (by rw [nextDrop,nextLength,h2,h4]; exact physical.2.2) nextTrace
        rw [nextLength] at nextDrop
        simpa only [nextDrop,nextLength,h2,h4] using stopped
      · refine ⟨next,.inr ⟨out1,bytes,?_,?_⟩⟩
        · simp [err,uncurry,bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        · intro rest
          rw [List.append_assoc]
          exact fail _
    · refine ⟨s,.inr ⟨out,(out.val.length+1)*stride.val,?_,?_⟩⟩
      · simp [refused,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · intro rest
        rw [List.append_assoc,List.append_assoc]
        exact failure _
  · have zero : top.val = 0 := by scalar_tac
    have nil : Lr = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [nil,List.reverse_nil,List.flatMap_nil,List.append_nil] at hT
    have last : T.drop out.val.length = [] := List.drop_eq_nil_of_le (by rw [hOl,hT])
    have same : out = v := by
      cases trace with
      | stop call cost => simpa [occBody,walk_stack_loop.body,active] using call
      | more call cost path => simp [occBody,walk_stack_loop.body,active] at call
    refine ⟨state,.inl ⟨?_,?_,?_⟩⟩
    · simp [walk_stack_loop.body,active,same,bind_ok]
    · simpa [last,WalkGrowth.visits] using here
    · simpa [last,WalkGrowth.visits] using passed
termination_by T.length - out.val.length
decreasing_by omega

theorem checked_walk {state : M} {prior : List Event} {expr : Usize} {a e x}
    (root : Nat)
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    (hin : WalkInputs rp ra P A) (hHE : P.HasExpr e)
    (hE : ExprRep rp.exprs.nodes.val expr.val e) (hX : AnnRefRep ra a x)
    (out : alloc.vec.Vec Occurrence) (O : List (Expr × Bool × Ann))
    (start : WritesAt host m live stride rp ra true (g.stack root) prior 0 [])
    (physical : g.observedVisits (WritesAt host m live stride rp ra) stride.val root
      (prior ++ (g.stack root).push stride.val 0) O [(e,false,x)] O.length 1 1 (Expr.occ x e))
    (prefixRep : List.Forall₂ (OccurrenceRep rp ra) out.val O)
    (prefixHas : ∀ it ∈ O, P.HasExpr it.1)
    (small : (O ++ Expr.occ x e).length ≤ Usize.max)
    (room : (O ++ Expr.occ x e).length * stride.val < 2 ^ (m.bits - 1)) :
    let history := prior ++ (g.stack root).push stride.val 0 ++
      g.visits stride.val root O.length 1 1 (Expr.occ x e)
    ∃ v, walk directRoots rp ra expr a out () = ok (.Ok (),v,()) ∧
      List.Forall₂ (OccurrenceRep rp ra) v.val (O ++ Expr.occ x e) ∧
      ∃ next, (walk (RootBuffer.Blanket host) rp ra expr a out state =
        ok (.Ok (),v,next) ∧ live next history ∧ Passed m history) ∨
      ∃ old bytes, walk (RootBuffer.Blanket host) rp ra expr a out state =
        ok (.Err .Refused,old,next) ∧
        ∀ rest, ResourceFailureAt m (history ++ rest) (.refused bytes) := by
  obtain ⟨v,run,rep,stack,init,path⟩ :=
    walk_history hin hHE hE hX out O prefixRep prefixHas small
  refine ⟨v,run,rep,?_⟩
  have full : 1 ≤ (O ++ Expr.occ x e).length := by
    rw [List.length_append,Expr.occ_eq,occB_unfold]
    simp; omega
  let first : Occurrence := ⟨expr,false,a⟩
  let empty := alloc.vec.Vec.new Occurrence
  have emptyLength : empty.val.length = 0 := rfl
  have one : empty.val.length + 1 = 1 := rfl
  have fits := lt_of_le_of_lt (Nat.mul_le_mul_right stride.val full) room
  have available : empty.val.length < Usize.max := by omega
  obtain ⟨s,result⟩ := checked_write (value := first) (start here passed empty rfl .nil) here passed width
    available (by rw [one];exact fits)
  unfold walk
  rcases result with ⟨w,direct,call,alive,success⟩ | ⟨call,failure⟩
  · have eq : w = stack := by
      simp only [Direct.Insts.Lemma_irPlanOccurrencesRootBuffer.write,first,empty,init,bind_ok,
        ok.injEq,Prod.mk.injEq] at direct
      exact direct.2.2.symm
    subst w
    have stackVal : stack.val = [first] := by
      obtain ⟨u,push,len⟩ := spec_imp_exists (alloc.vec.Vec.push_spec empty first available)
      change empty.push first = ok stack at init
      rw [init,ok.injEq] at push
      subst u
      exact len
    have length : stack.val.length = 1 := by rw [stackVal]; rfl
    have has : ∀ it ∈ O ++ Expr.occ x e, P.HasExpr it.1 := by
      intro it hit
      exact (List.mem_append.mp hit).elim (prefixHas it)
        (fun h => hasExpr_of_sub hHE (occ_sub x e it h))
    have visits := checked_visits (g := g) root width alive success hin has small room
      out stack 1#usize v O [(e,false,x)] prefixRep
      (by rw [stackVal]; exact .cons ⟨hE,rfl,hX⟩ .nil)
      (by simp [Expr.occ,occOf,occB])
      (by simpa only [emptyLength,prefixRep.length_eq,List.drop_left,length,
        show (1#usize).val = 1 by rfl] using physical) path
    dsimp only [empty,first] at call
    simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,walk_stack]
    simpa only [show (1#usize).val = 1 by rfl,emptyLength,prefixRep.length_eq,List.drop_left,length] using visits
  · refine ⟨s,.inr ⟨out,(empty.val.length+1)*stride.val,?_,?_⟩⟩
    dsimp only [empty,first] at call
    · simp [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · intro rest
      rw [List.append_assoc]
      exact failure _

end Lemma.Link.PlanRoom
