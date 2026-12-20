module
public import Proofs.Plan.CheckedTable
public import Proofs.Plan.PremisesGlue
public import Proofs.Plan.PremisesFacts

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Ir.Execution Lemma.Proofs

namespace Lemma.Link.PlanRoom
open plan.premises plan.occurrences HeapSpec ControlFlow

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event} {header word : Usize}
  {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}

abbrev RowTable (T : Type) := alloc.vec.Vec (alloc.vec.Vec T)

private theorem label_unfold (inst : TableBuffer M Usize) (rp : ir.program.Program)
    (apps : Slice Application) (out : RowTable Usize) (s : M) (i : Usize) :
    label_rows_loop inst rp apps out s i = (do
      let action ← label_rows_loop.body inst rp apps out s i
      match action with
      | .cont q => label_rows_loop inst rp apps q.1 q.2.1 q.2.2
      | .done x => ok x) := by
  unfold label_rows_loop
  rw [loop.eq_def]
  congr 1
  funext action
  cases action <;> rfl

theorem label_suffix {state : M} {prior : List Event} (physical : FreshHost Usize host m live word)
    (width : m.bits = Usize.numBits) (small : word.val ≤ 8)
    (here : live state prior) (passed : Passed m prior)
    (fit : P.Fits) (apps : Slice Application)
    (remaining : List (Nat × Nat × List (Nat × Expr) × Bool × Ann))
    (out : RowTable Usize) (i : Usize)
    (rel : List.Forall₂ (ApplicationRep rp ra) (apps.val.drop i.val) remaining)
    (sub : ∀ x ∈ remaining, x ∈ P.applications A)
    {result : RowTable Usize}
    (direct : label_rows_loop directTables rp apps out () i = ok (.Ok result,())) :
    Supplied m live (prior ++ remaining.flatMap (fun x => freshEvents x.2.2.1.length word.val))
      (label_rows_loop (TableBuffer.Blanket _ host) rp apps out state i) result := by
  rw [label_unfold] at direct ⊢
  have length := rel.length_eq
  rw [List.length_drop] at length
  cases remaining with
  | nil =>
    have last : ¬ i < Slice.len apps := by scalar_tac
    simp only [label_rows_loop.body,last,↓reduceIte,bind_ok,ok.injEq,Prod.mk.injEq,
      core.result.Result.Ok.injEq] at direct
    simp only [label_rows_loop.body,last,↓reduceIte,bind_ok,List.flatMap_nil,List.append_nil,direct.1]
    exact Supplied.done here passed
  | cons item rest =>
    rw [List.length_cons] at length
    have valid : i.val < apps.val.length := by omega
    have get : apps.val[i.val]? = some apps.val[i.val] := List.getElem?_eq_getElem valid
    rw [List.drop_eq_getElem_cons valid] at rel
    obtain ⟨rep,remaining⟩ := List.forall₂_cons.mp rel
    obtain ⟨f,n,args,node,argsRep,_⟩ := PremApp_node rep
    have count : (Slice.len (alloc.vec.Vec.deref args)).val = item.2.2.1.length := by
      simpa [alloc.vec.Vec.deref] using scopeA_args_length argsRep
    have call : arguments_of rp apps.val[i.val] = ok (alloc.vec.Vec.deref args) := by
      unfold arguments_of
      rw [vec_at _ node, bind_ok]
    have active : i < Slice.len apps := by scalar_tac
    simp only [label_rows_loop.body,active,↓reduceIte,slice_at i get,call,bind_ok,
      directTables,Direct.Insts.Lemma_irPlanPremisesTableBuffer,
      Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,TableBuffer.Blanket,Std.bind_assoc] at direct ⊢
    rw [List.flatMap_cons,← List.append_assoc,← count]
    apply (supply_row physical here passed width (Slice.len (alloc.vec.Vec.deref args))
      (by rw [count]; exact argument_layout fit (sub item (by simp)) small)).continueWith
    · intro next built alive good
      obtain ⟨row,written,r⟩ := (bind_eq_ok ..).mp direct
      obtain ⟨more,pushed,r⟩ := (bind_eq_ok ..).mp r
      obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize)
        (by have := apps.property; scalar_tac)
      simp only [inc,bind_ok] at r
      have succ : j.val = i.val + 1 := by scalar_tac
      simp only [built,bind_ok,written,pushed,inc]
      exact label_suffix physical width small alive good fit apps rest more j
        (by rw [succ]; exact remaining) (fun x hx => sub x (by simp [hx])) (by simpa using r)
    · intro next failed
      simp [failed,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
termination_by remaining.length
decreasing_by simp_all only [List.length_cons]; omega

theorem checked_labels (headers : FreshHost (alloc.vec.Vec Usize) host m live header)
    (words : FreshHost Usize host m live word)
    (width : m.bits = Usize.numBits) (small : header.val ≤ 24) (ws : word.val ≤ 8)
    (here : live state prior) (passed : Passed m prior)
    (input : PlanInputs rp ra P A) {apps : alloc.vec.Vec Application}
    (rel : List.Forall₂ (ApplicationRep rp ra) apps.val (P.applications A))
    {labels : RowTable Usize}
    (direct : label_table directTables directTables rp (alloc.vec.Vec.deref apps) () =
      ok (.Ok labels,())) :
    Supplied m live (prior ++ tableEvents (P.applications A) (fun x => x.2.2.1.length)
        header.val word.val)
      (label_table (TableBuffer.Blanket _ host) (TableBuffer.Blanket _ host)
        rp (alloc.vec.Vec.deref apps) state) labels := by
  let size := Slice.len (alloc.vec.Vec.deref apps)
  have length : size.val = (P.applications A).length := by simpa [size] using rel.length_eq
  have room : size.val * header.val < 2 ^ (Usize.numBits - 1) := by
    have := apps_total_le P A
    have trees := input.2.2.2.2.2.1.2.1
    have limit := nodeLimit_room.1
    exact layout_of_room (by omega) (by omega)
  rw [tableEvents,← List.append_assoc,← length]
  apply (supply_row headers here passed width size room).continueWith
  · intro next built alive good
    unfold size at built
    simp only [label_table,label_rows,directTables,Direct.Insts.Lemma_irPlanPremisesTableBuffer,
      Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch] at direct
    simp only [label_table,label_rows,TableBuffer.Blanket,built,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch]
    exact label_suffix words width ws alive good input.2.2.2.2.1 (alloc.vec.Vec.deref apps)
      (P.applications A) (alloc.vec.Vec.new _) 0#usize
      (by simpa [alloc.vec.Vec.deref] using rel) (fun _ h => h) direct
  · intro next failed
    unfold size at failed
    simp [label_table,TableBuffer.Blanket,failed,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end Lemma.Link.PlanRoom
