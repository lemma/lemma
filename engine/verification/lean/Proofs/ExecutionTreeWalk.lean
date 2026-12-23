module
public import Proofs.ExecutionTreeItems

/-! The tree walk consumes a supplied value and leaves its immediate
parts pending. Their combined cost is strictly smaller. A successful
walk and a size stop both match the original step exactly. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Cursor Lemma.Machine
open Lemma.Link.Encode (directSearch)

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {limit : Nat} {rq : request.Request} {h : heap.Heap}
    {result : core.result.Result Unit storage.Stop} {prior : List Event}

def TreeCheck (m : Machine) (live : M → List Event → Prop)
    (prior : List Event) (limit : Nat) (result : core.result.Result Unit storage.Stop)
    (attempt : Result (core.result.Result Unit storage.Stop × M)) : Prop :=
  ∃ writes, TreeWrites limit writes ∧ ∃ next,
    (attempt = ok (result,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
    ∃ reason, attempt = ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason

variable {attempt : Result (core.result.Result Unit storage.Stop × M)}

private theorem TreeCheck.prepend {writes} (cost : TreeWrites limit writes)
    (tail : TreeCheck m live (prior ++ writes) limit result attempt) :
    TreeCheck m live prior limit result attempt := by
  obtain ⟨_,charge,next,call⟩ := tail
  refine ⟨_,cost.append charge,next,?_⟩
  rwa [← List.append_assoc]

private theorem TreeCheck.returned {state : M}
    (here : live state prior) (paid : Passed m prior) :
    TreeCheck m live prior limit result (ok (result,state)) :=
  ⟨_,.empty,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩

private theorem TreeCheck.denied {state : M} {reason writes}
    (cost : TreeWrites limit writes) (stop : GrowthStop m (prior ++ writes) reason) :
    TreeCheck m live prior limit result (ok (.Err reason,state)) :=
  ⟨_,cost,state,.inr ⟨reason,rfl,stop⟩⟩

private theorem StrictHost.tree_loop {state : M} {prior : List Event} {w : stacks.IdStack} {ys : List ReqVal}
    (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (active : IdStackOk w (heapRoom + 2))
    (seen : StackVals rq.values.val h w ys) (budget : ReqVal.costs ys ≤ limit)
    (ordinary : request.Request.walk_values_loop directSearch rq w () = ok (result,())) :
    TreeCheck m live prior limit result
      (request.Request.walk_values_loop (context.SearchBuffer.Blanket host) rq w state) := by
  generalize eqSize : ReqVal.costs ys = n
  induction n using Nat.strong_induction_on generalizing state prior w ys with
  | ind n ih =>
    unfold request.Request.walk_values_loop at ordinary ⊢
    rw [cursor_loop_eq] at ordinary ⊢
    obtain ⟨empty,check,correct⟩ := spec_imp_exists (idstack_is_empty w)
    dsimp only at ordinary ⊢
    rw [request.Request.walk_values_loop.body] at ordinary ⊢
    simp only [check,bind_ok] at ordinary ⊢
    cases empty with
    | true =>
      simp only [ite_true,bind_ok] at ordinary ⊢
      cases ok_injective ordinary
      exact .returned here paid
    | false =>
      have nonempty : w.top.val ≠ 0 := by intro eq; simp [eq] at correct
      obtain ⟨⟨id,left⟩,pop,good,_,top,ids⟩ := spec_imp_exists (idstack_pop w _ active nonempty)
      dsimp only at good top ids
      unfold StackVals at seen
      rw [ids,List.reverse_append,List.reverse_singleton,List.singleton_append] at seen
      cases seen with
      | cons rep rest =>
        rename_i z tail
        have count : tail.length = left.top.val := by
          simpa [List.length_reverse,idsOf_length good] using (List.Forall₂.length_eq rest).symm
        have length := length_le_costs tail
        have total : z.cost + ReqVal.costs tail ≤ limit := budget
        obtain ⟨v,node⟩ := reqValRep_node rep
        obtain ⟨r,room,own⟩ := spec_imp_exists (value_room_spec rep node)
        clear own
        simp only [Bool.false_eq_true,ite_false,pop,vec_index_ok node,
          room,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at ordinary ⊢
        cases r with
        | Err reason =>
          simp only [WorldId.from_err,bind_ok] at ordinary ⊢
          cases ok_injective ordinary
          exact .returned here paid
        | Ok u =>
          have positive := Lemma.Link.QueryWorld.cost_pos z
          have parts := costs_parts z
          have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
          cases rep with
          | range eq first last =>
            rename_i a d lo hi
            rw [eq] at node
            cases node
            obtain ⟨decision,roomLeft,bound⟩ := spec_imp_exists (room_spec left.top)
            simp only [stacks.IdStack.len,roomLeft,bind_ok] at ordinary ⊢
            cases decision with
            | Err reason =>
              simp only [WorldId.from_err,bind_ok] at ordinary ⊢
              cases ok_injective ordinary
              exact .returned here paid
            | Ok =>
              have safe : left.top.val ≤ heapRoom := bound
              obtain ⟨low,push,lowOk,lowTop,lowIds⟩ := spec_imp_exists
                (idstack_push_fits left (heapRoom + 2) a good (by omega) (by omega))
              obtain ⟨high,push',highOk,_,highIds⟩ := spec_imp_exists
                (idstack_push_fits low (heapRoom + 2) d lowOk (by omega) (by omega))
              simp only [Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalContextSearchBuffer.push,
                push,push',bind_ok,uncurry] at ordinary
              have enough : left.top.val + 2 ≤ limit := by
                simp only [ReqVal.cost] at total
                omega
              obtain ⟨_,cost,next,run⟩ := b.tree_push (limit := limit) width here paid good (Nat.lt_of_succ_lt enough) push
              rcases run with ⟨grant,alive,pass⟩ | ⟨reason,deny,stop⟩
              case inr =>
                simp only [deny,bind_ok,uncurry,
                  WorldId.from_err]
                exact .denied cost stop
              apply TreeCheck.prepend cost
              obtain ⟨_,cost',t,run'⟩ := b.tree_push (limit := limit) width alive pass lowOk (by omega) push'
              rcases run' with ⟨grant',alive',pass'⟩ | ⟨reason,deny,stop⟩
              case inr =>
                simp only [grant,deny,bind_ok,uncurry,
                  WorldId.from_err]
                exact .denied cost' stop
              have nextVals : StackVals rq.values.val h high (hi :: lo :: tail) := by
                unfold StackVals
                rw [highIds,lowIds,List.reverse_append,List.reverse_append]
                exact List.Forall₂.cons last (List.Forall₂.cons first rest)
              have less : ReqVal.costs (hi :: lo :: tail) < ReqVal.costs (.range lo hi :: tail) := by
                simp only [ReqVal.costs,ReqVal.cost]
                omega
              simp only [grant,grant',bind_ok,uncurry]
              exact TreeCheck.prepend cost' (ih _ (less.trans_eq eqSize) alive' pass' highOk nextVals
                (le_trans less.le budget) ordinary rfl)
          | list eq entries =>
            rename_i vi items
            rw [eq] at node
            cases node
            obtain ⟨⟨decision,t,u⟩,call,status⟩ := spec_imp_exists (push_items_spec left (alloc.vec.Vec.deref vi) good)
            have listed : List.Forall₂ (fun (i : Usize) y => ReqValRep rq.values.val h i.val y)
                vi.val items := List.forall₂_map_left_iff.mp entries
            have size := List.Forall₂.length_eq listed
            have bound : left.top.val + ((alloc.vec.Vec.deref vi).val.length - (0#usize : Usize).val) ≤ limit := by
              simp only [deref_val]
              have := length_le_costs items
              simp only [ReqVal.cost] at total
              omega
            obtain ⟨_,charge,next,run⟩ := b.tree_items width here paid good bound call
            rcases run with ⟨grant,alive,pass⟩ | ⟨reason,partialStack,deny,stop⟩
            case inr =>
              simp only [request.push_items,deny,bind_ok,uncurry,
                WorldId.from_err]
              exact .denied charge stop
            apply TreeCheck.prepend charge
            simp only [call,bind_ok,uncurry] at ordinary
            simp only [request.push_items,grant,bind_ok,uncurry]
            cases decision with
            | Err reason =>
              simp only [WorldId.from_err,bind_ok] at ordinary ⊢
              cases ok_injective ordinary
              exact .returned alive pass
            | Ok =>
              obtain ⟨current,sequence⟩ : IdStackOk t (heapRoom + 2) ∧ idsOf t = idsOf left ++ vi.val := by
                simpa [deref_val] using status
              have nextVals : StackVals rq.values.val h t (items.reverse ++ tail) := by
                unfold StackVals
                rw [sequence,List.reverse_append]
                exact List.rel_append (List.rel_reverse listed) rest
              have less : ReqVal.costs (items.reverse ++ tail) < ReqVal.costs (.list items :: tail) := by
                rw [costs_append,costs_reverse]
                simp only [ReqVal.costs,ReqVal.cost]
                omega
              simp only [bind_ok] at ordinary ⊢
              exact ih _ (less.trans_eq eqSize) alive pass current nextVals (le_trans less.le budget) ordinary rfl
          | bool eq | num eq _ _ | text eq _ | ratio eq _ _ | amount eq _ _ _ | rows eq _ =>
            rw [eq] at node
            cases node
            simp only [bind_ok] at ordinary ⊢
            have lt : ReqVal.costs tail < n := by
              simp only [ReqVal.costs] at eqSize
              omega
            exact ih _ lt here paid good (ys := tail) rest (by omega) ordinary rfl

private theorem StrictHost.nested_room {state : M} {v : Usize} {rv : ReqVal}
    (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (rep : ReqValRep rq.values.val h v.val rv) (budget : rv.cost ≤ limit)
    (ordinary : request.Request.nested_room directSearch rq v () = ok (result,())) :
    TreeCheck m live prior limit result
      (request.Request.nested_room (context.SearchBuffer.Blanket host) rq v state) := by
  obtain ⟨w,init,empty,top,length⟩ := spec_imp_exists idstack_new
  have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have active : IdStackOk w (heapRoom + 2) := ⟨by rw [top,length]; simp,by rw [length]; simp⟩
  obtain ⟨t,push,valid,_,ids⟩ := spec_imp_exists
    (idstack_push_fits w (heapRoom + 2) v active (by omega) (by omega))
  have positive := Lemma.Link.QueryWorld.cost_pos rv
  obtain ⟨_,cost,next,run⟩ := b.tree_push (limit := limit) width here paid active (by omega) push
  rcases run with ⟨grant,alive,pass⟩ | ⟨reason,deny,stop⟩
  case inr =>
    simp only [request.Request.nested_room,init,deny,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err]
    exact .denied cost stop
  have single : StackVals rq.values.val h t [rv] := by
    unfold StackVals
    rw [ids,empty]
    exact List.Forall₂.cons rep List.Forall₂.nil
  simp only [request.Request.nested_room,init,Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalContextSearchBuffer.push,
    push,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
  simp only [request.Request.nested_room,init,grant,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  exact TreeCheck.prepend cost (b.tree_loop width alive pass valid single
    (by simpa [ReqVal.costs] using budget) ordinary)

theorem StrictHost.tree_room {state : M} {v : Usize} {rv : ReqVal}
    (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (rep : ReqValRep rq.values.val h v.val rv) (budget : rv.cost ≤ limit)
    (ordinary : rq.tree_room v = ok result) :
    TreeCheck m live prior limit result
      (rq.try_tree_room (context.SearchBuffer.Blanket host) v state) := by
  unfold request.Request.tree_room at ordinary
  obtain ⟨⟨r,u⟩,call,eq⟩ := (bind_eq_ok ..).mp ordinary
  cases ok_injective eq
  obtain ⟨val,node⟩ := reqValRep_node rep
  simp only [request.Request.try_tree_room,vec_index_ok node,bind_ok] at call ⊢
  cases val with
  | List _ | Range _ _ => exact b.nested_room width here paid rep budget call
  | _ =>
    obtain ⟨r,check,call⟩ := (bind_eq_ok ..).mp call
    cases ok_injective call
    simp only [check,bind_ok]
    exact .returned here paid

end Lemma.Ir.Execution
