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
  {g : Growth}

def EdgeWrites (g : Growth) (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (stride : Usize) : Prop :=
  ∀ {s history}, live s history → Passed m history →
    ∀ cells : alloc.vec.Vec Usize, g.At host m live stride s history cells

private theorem edge_unfold (inst : EdgeBuffer M) (apps : Slice Application)
    (s : M) (n : Usize) (out : RowTable Usize) (i : Usize) :
    successors_loop1 inst apps s n out i = (do
      let action ← successors_loop1.body inst apps n s out i
      match action with
      | .cont q => successors_loop1 inst apps q.1 n q.2.1 q.2.2
      | .done x => ok x) := by
  unfold successors_loop1
  rw [loop.eq_def]
  congr 1
  funext action
  cases action <;> rfl

theorem edge_suffix {state : M} {prior : List Event}
    (physical : EdgeWrites g host m live word)
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    (apps : Slice Application) (n : Usize)
    (hdef : ∀ a ∈ apps.val, a.definition.val < n.val)
    (space : apps.val.length * word.val < 2 ^ (m.bits - 1))
    (remaining : List (Nat × Nat × List (Nat × Expr) × Bool × Ann))
    (out : RowTable Usize) (i : Usize)
    (rel : List.Forall₂ (ApplicationRep rp ra) (apps.val.drop i.val) remaining)
    (rows : AcSuccRep n.val (acSucc (apps.val.take i.val) n.val) out)
    {result : RowTable Usize}
    (direct : successors_loop1 directEdges apps () n out i = ok (.Ok result,())) :
    Supplied m live (prior ++ g.successorWrites n.val word.val
      (fun d => (acSucc (apps.val.take i.val) n.val d).length) remaining)
      (successors_loop1 (EdgeBuffer.Blanket host) apps state n out i) result := by
  rw [edge_unfold] at direct ⊢
  have length := rel.length_eq
  rw [List.length_drop] at length
  cases remaining with
  | nil =>
    have last : ¬ i < Slice.len apps := by scalar_tac
    simp only [successors_loop1.body,last,↓reduceIte,bind_ok,ok.injEq,Prod.mk.injEq,
      core.result.Result.Ok.injEq] at direct
    simp only [successors_loop1.body,last,↓reduceIte,bind_ok,Growth.successorWrites,
      List.append_nil,direct.1]
    exact Supplied.done here passed
  | cons item rest =>
    rw [List.length_cons] at length
    have valid : i.val < apps.val.length := by omega
    let a := apps.val[i.val]
    have get : apps.val[i.val]? = some a := List.getElem?_eq_getElem valid
    rw [List.drop_eq_getElem_cons valid] at rel
    obtain ⟨rep,remaining⟩ := List.forall₂_cons.mp rel
    have active : i < Slice.len apps := by scalar_tac
    obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize)
      (by have := apps.property; scalar_tac)
    have succ : j.val = i.val + 1 := by scalar_tac
    have taken : apps.val.take j.val = apps.val.take i.val ++ [a] := by
      rw [succ,List.take_add_one,get]; rfl
    have tail : List.Forall₂ (ApplicationRep rp ra) (apps.val.drop j.val) rest := by
      rw [succ]; exact remaining
    rw [successor_step (a := a) rep]
    simp only [successors_loop1.body,active,↓reduceIte,slice_at i get,bind_ok,inc] at direct ⊢
    by_cases target : a.applied < n
    · have lt : a.applied.val < n.val := by scalar_tac
      have hd := hdef a (List.mem_of_getElem? get)
      obtain ⟨row,atRow,values⟩ := rows.2 _ hd
      have size : (acSucc (apps.val.take i.val) n.val a.definition.val).length = row.val.length := by
        rw [← values,List.length_map]
      have h := ac_length_acSucc_le (apps.val.take i.val) n.val a.definition.val
      have fits : row.val.length + 1 ≤ apps.val.length := by
        rw [size,List.length_take] at h; omega
      have cap : row.val.length < Usize.max := by have := apps.property; omega
      obtain ⟨v,push,contents⟩ := spec_imp_exists (alloc.vec.Vec.push_spec row a.applied cap)
      have made := ac_insert rows hd lt atRow contents
      rw [← taken] at made
      simp only [lt,↓reduceIte,size,← List.append_assoc,← taken]
      simp only [target,↓reduceIte,alloc.vec.Vec.index_mut_slice_index,vec_idx_mut a.definition atRow,
        bind_ok,uncurry,directEdges,Direct.Insts.Lemma_irPlanScopeEdgeBuffer,
        Direct.Insts.Lemma_irPlanScopeEdgeBuffer.edge,push,
        core.result.Result.Insts.CoreOpsTry.branch] at direct
      obtain ⟨⟨decision,next,row'⟩,call,post⟩ := spec_imp_exists
        (Growth.append (physical here passed row) a.applied here passed width cap
          (lt_of_le_of_lt (Nat.mul_le_mul_right _ fits) space))
      simp only [target,↓reduceIte,alloc.vec.Vec.index_mut_slice_index,vec_idx_mut a.definition atRow,
        bind_ok,uncurry,EdgeBuffer.Blanket,EdgeBuffer.Blanket.edge,call]
      cases decision with
      | Err reason =>
        obtain ⟨rfl,rfl,fail⟩ := post
        refine ⟨next,.inr ⟨?_,_,fail _⟩⟩
        simp [core.result.Result.Insts.CoreOpsTry.branch,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok k =>
        obtain ⟨_,eq,alive,good,_⟩ := post
        rw [push,ok.injEq] at eq
        change v = row' at eq
        subst row'
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry]
        exact edge_suffix physical width alive good apps n hdef space rest _ j tail made direct
    · have nt : ¬ a.applied.val < n.val := fun h => target (by scalar_tac)
      have skipped := ac_skip (a := a) rows nt
      rw [← taken] at skipped
      simp only [target,↓reduceIte,bind_ok] at direct ⊢
      simp only [nt,↓reduceIte,List.nil_append,← taken]
      exact edge_suffix physical width here passed apps n hdef space rest _ j tail skipped direct
termination_by remaining.length
decreasing_by all_goals simp_all only [List.length_cons]; omega

theorem application_sources (rep : ProgramRep rp P) {apps : Slice Application}
    (rel : List.Forall₂ (ApplicationRep rp ra) apps.val (P.applications A)) :
    ∀ a ∈ apps.val, a.definition.val < rp.definitions.val.length := by
  intro a ha
  obtain ⟨x,hx,r⟩ := QuerySearch.forall₂_mem_left rel ha
  rw [rep.1.length_eq,r.1.1]
  exact ac_app_def_lt hx

theorem checked_successors (headers : FreshHost (alloc.vec.Vec Usize) host m live header)
    (physical : EdgeWrites g host m live word)
    (width : m.bits = Usize.numBits) (small : header.val ≤ 24) (ws : word.val ≤ 8)
    (here : live state prior) (passed : Passed m prior)
    (input : PlanInputs rp ra P A) {apps : Slice Application}
    (rel : List.Forall₂ (ApplicationRep rp ra) apps.val (P.applications A))
    {rows : RowTable Usize}
    (direct : successors directTables directEdges rp apps () = ok (.Ok rows,())) :
    Supplied m live (prior ++ successorEvents P A g header.val word.val)
      (successors (plan.premises.TableBuffer.Blanket _ host) (EdgeBuffer.Blanket host)
        rp apps state) rows := by
  have sources := application_sources input.1 rel
  have room : apps.val.length * word.val < 2 ^ (m.bits - 1) := by
    rw [width,rel.length_eq]
    have := apps_total_le P A
    have trees := input.2.2.2.2.2.1.2.1
    have lim := nodeLimit_room.1
    exact layout_of_room (by omega) (by omega)
  rw [successorEvents,← List.append_assoc,← input.1.1.length_eq]
  apply (supply_row headers here passed width (alloc.vec.Vec.len rp.definitions)
    (definition_layout input.1 input.2.2.2.2.1 small)).continueWith
  · intro next built alive good
    obtain ⟨initial,run,size,empty⟩ := spec_imp_exists (ac_loop0
      (alloc.vec.Vec.len rp.definitions) (alloc.vec.Vec.new _) 0#usize
      (by simp) (by simp) (by simp))
    have inv : AcSuccRep (alloc.vec.Vec.len rp.definitions).val
        (acSucc (apps.val.take (0#usize).val) (alloc.vec.Vec.len rp.definitions).val) initial := by
      refine ⟨size,fun d hd => ?_⟩
      obtain ⟨w,hw⟩ : ∃ w, initial.val[d]? = some w := ⟨_,List.getElem?_eq_getElem (by omega)⟩
      exact ⟨w,hw,by simp [empty w (List.mem_of_getElem? hw),acSucc]⟩
    simp only [successors,
      Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,run] at direct
    simp only [successors,built,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,run]
    have result := edge_suffix physical width alive good apps (alloc.vec.Vec.len rp.definitions)
      (by simpa using sources) room (P.applications A) initial 0#usize
      (by simpa using rel : List.Forall₂ (ApplicationRep rp ra)
        (apps.val.drop (0#usize).val) (P.applications A)) inv direct
    simpa [acSucc] using result
  · intro next failed
    simp [successors,failed,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end Lemma.Link.PlanRoom
