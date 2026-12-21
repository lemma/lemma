module
public import Proofs.Plan.SuccessorLayout
public import Proofs.Plan.CheckedLabels
public import Proofs.Plan.OccurrenceStorage
public import Proofs.Plan.AcyclicMain
public import Proofs.ExecutionWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Ir.Execution Lemma.Proofs

namespace Lemma.Link.PlanRoom
open plan.scope plan.occurrences HeapSpec ControlFlow

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event} {header word : Usize}
  {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}

open plan.premises

private theorem rows_unfold {T : Type} (inst : TableBuffer M T) (counts : Slice Usize)
    (out : RowTable T) (s : M) (i : Usize) :
    successor_rows_loop inst counts out s i = (do
      let action ← successor_rows_loop.body inst counts out s i
      match action with
      | .cont q => successor_rows_loop inst counts q.1 q.2.1 q.2.2
      | .done x => ok x) := by
  unfold successor_rows_loop
  rw [loop.eq_def]
  congr 1
  funext action
  cases action <;> rfl

theorem successor_rows_suffix {T : Type} {state : M} {prior : List Event}
    (physical : FreshHost T host m live word)
    (width : m.bits = Usize.numBits)
    (here : live state prior) (passed : Passed m prior)
    (n : Nat) (count : Nat → Nat)
    (layout : ∀ i, i < n → count i * word.val < 2 ^ (Usize.numBits - 1))
    (counts : Slice Usize) (size : counts.val.length = n)
    (exactRow : ∀ d, d < n →
      ∃ k, counts.val[d]? = some k ∧ k.val = count d)
    (out : RowTable T) (i : Usize) (remaining : List Nat)
    (suffix : (List.range n).drop i.val = remaining)
    {result : RowTable T}
    (direct : successor_rows_loop directTables counts out () i = ok (.Ok result,())) :
    Supplied m live (prior ++ remaining.flatMap (fun d => freshEvents (count d) word.val))
      (successor_rows_loop (TableBuffer.Blanket _ host) counts out state i) result := by
  rw [rows_unfold] at direct ⊢
  have length := congrArg List.length suffix
  rw [List.length_drop,List.length_range] at length
  cases remaining with
  | nil =>
    have last : ¬ i < Slice.len counts := by scalar_tac
    simp only [successor_rows_loop.body,last,↓reduceIte,bind_ok,ok.injEq,Prod.mk.injEq,
      core.result.Result.Ok.injEq] at direct
    simp only [successor_rows_loop.body,last,↓reduceIte,bind_ok,List.flatMap_nil,List.append_nil,direct.1]
    exact Supplied.done here passed
  | cons d rest =>
    rw [List.length_cons] at length
    have valid : i.val < n := by omega
    rw [List.drop_eq_getElem_cons (by rw [List.length_range]; exact valid),
      List.getElem_range,List.cons.injEq] at suffix
    obtain ⟨rfl,tail⟩ := suffix
    obtain ⟨amount,get,eq⟩ := exactRow i.val valid
    have active : i < Slice.len counts := by scalar_tac
    simp only [successor_rows_loop.body,active,↓reduceIte,slice_at i get,bind_ok,
      directTables,Direct.Insts.Lemma_irPlanPremisesTableBuffer,
      Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,TableBuffer.Blanket,Std.bind_assoc] at direct ⊢
    rw [List.flatMap_cons,← List.append_assoc,← eq]
    apply (supply_row physical here passed width amount
      (by rw [eq]; exact layout _ valid)).continueWith
    · intro next built alive good
      obtain ⟨more,pushed,r⟩ := (bind_eq_ok ..).mp direct
      obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize)
        (by have := counts.property; scalar_tac)
      simp only [inc,bind_ok] at r
      have succ : j.val = i.val + 1 := by scalar_tac
      simp only [built,bind_ok,pushed,inc]
      exact successor_rows_suffix physical width alive good n count layout counts size exactRow
        more j rest (by rw [succ]; exact tail) (by simpa using r)
    · intro next failed
      simp [failed,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
termination_by remaining.length
decreasing_by simp_all only [List.length_cons]; omega

theorem application_sources (rep : ProgramRep rp P) {apps : Slice Application}
    (rel : List.Forall₂ (ApplicationRep rp ra) apps.val (P.applications A)) :
    ∀ a ∈ apps.val, a.definition.val < rp.definitions.val.length := by
  intro a ha
  obtain ⟨x,hx,r⟩ := QuerySearch.forall₂_mem_left rel ha
  rw [rep.1.length_eq,r.1.1]
  exact ac_app_def_lt hx

theorem checked_successors (headers : FreshHost (alloc.vec.Vec Usize) host m live header)
    (words : FreshHost Usize host m live word)
    (width : m.bits = Usize.numBits) (small : header.val ≤ 24) (ws : word.val ≤ 8)
    (here : live state prior) (passed : Passed m prior)
    (input : PlanInputs rp ra P A) {apps : Slice Application}
    (rel : List.Forall₂ (ApplicationRep rp ra) apps.val (P.applications A))
    {rows : RowTable Usize}
    (direct : successors directTables directTables rp apps () =
      ok (.Ok (rows,alloc.vec.Vec.new Usize),())) :
    Supplied m live (prior ++ successorEvents P A header.val word.val)
      (successors (TableBuffer.Blanket _ host) (TableBuffer.Blanket _ host)
        rp apps state) (rows,alloc.vec.Vec.new Usize) := by
  let n := alloc.vec.Vec.len rp.definitions
  have hn : n.val = P.definitions.length := by simpa [n] using input.1.1.length_eq
  obtain ⟨zero,counts,init,built,hl,exactRow⟩ := ac_counts apps n (application_sources input.1 rel)
  obtain ⟨r,empty,initial,rfl,_,_⟩ := spec_imp_exists
    (ac_rows (T := Usize) counts.deref (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) (by simp))
  have countsOk : ∀ d, d < P.definitions.length →
      ∃ k, counts.deref.val[d]? = some k ∧ k.val = successorCount P A d := by
    intro d hd
    obtain ⟨k,get,eq⟩ := exactRow d (by omega)
    exact ⟨k,by rw [deref_val]; exact get,eq.trans (successor_count input.1 rel d)⟩
  rw [successorEvents,List.append_assoc,← List.append_assoc prior,← hn]
  apply (supply_row headers here passed width n
    (definition_layout input.1 input.2.2.2.2.1 small)).continueWith
  · intro next outer alive good
    rw [← List.append_assoc]
    apply (supply_row words alive good width n
      (definition_layout input.1 input.2.2.2.2.1 (by omega))).continueWith
    · intro start queue live' good'
      obtain ⟨last,h⟩ := successor_rows_suffix words width live' good' P.definitions.length
        (successorCount P A) (fun i _ => successor_row_layout input.2.2.2.2.1 input.2.2.2.2.2.1 ws i)
        counts.deref (by rw [deref_val,hl,hn]) countsOk
        (alloc.vec.Vec.new _) 0#usize (List.range n.val) (by simp [hn]) empty
      refine ⟨last,?_⟩
      unfold n at outer queue init built
      simp only [successors,TableBuffer.Blanket,outer,queue,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,init,built,successor_rows]
      rcases h with ⟨done,alive',passed'⟩ | ⟨stop,denied⟩
      · simp only [successors,directTables,Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
          bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,init,built,successor_rows,empty] at direct
        obtain ⟨q,clear,rest⟩ := (bind_eq_ok ..).mp direct
        obtain ⟨v,fill,same⟩ := (bind_eq_ok ..).mp rest
        simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at same
        exact .inl ⟨by simp [done,uncurry,clear,fill,same],alive',passed'⟩
      · exact .inr ⟨by simp [stop,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from],denied⟩
    · intro next denied
      unfold n at outer denied
      simp [successors,TableBuffer.Blanket,outer,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  · intro next denied
    unfold n at denied
    simp [successors,TableBuffer.Blanket,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end Lemma.Link.PlanRoom
