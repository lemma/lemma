module
public import Proofs.Query.WideColumnsChecked
public import Proofs.Query.ConditionFast

/-! The widening fast path skips guard construction only after checking
the made indices of the actual retained solve. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP ControlFlow Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.machine QueryContract RequiredLoop

variable {c : Ctx} {ctx : context.Ctx} {W : query.world.World} {h : heap.Heap}
  {ms : Requireds} {ps : List Place} {p : outcome.Place} {y : Place} {i j id : Usize}

theorem choice_step {places : Slice outcome.Place} {made : Slice Usize}
    (seen : made.val[i.val]? = some id) (loc : places.val[id.val]? = some p)
    (rep : PlaceRep ctx.program.exprs.nodes.val h p y) (inc : i + 1#usize = ok j) :
    ∃ choice, has_choice_loop.body ctx.program places made false i = ok (cont (choice,j)) ∧
      (choice = false → singleChoice y.expr = false) := by
  have lt := (slice_len_lt made i).mpr (List.getElem?_eq_some_iff.mp seen).1
  obtain ⟨node,cell⟩ := Lemma.Link.ExprRep.node rep.2
  simp only [has_choice_loop.body,lt,↓reduceIte,Bool.false_eq_true,slice_index_ok seen,
    slice_index_ok loc,vec_index_ok cell,bind_ok,inc]
  have expr := rep.2
  generalize y.expr = x at expr ⊢
  cases expr <;> (simp_all only [Option.some.injEq]; subst node)
  all_goals try exact ⟨false,by simp only [bind_ok],fun _ => rfl⟩
  rename_i d bs t x xs ty hd branches ht form
  refine ⟨decide (bs.len = 1#usize),by simp only [bind_ok],?_⟩
  intro off
  cases xs with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | cons => rfl
    | nil =>
      have one : bs.len = 1#usize := by
        apply UScalar.eq_of_val_eq
        exact s1_branches_length branches
      simp [one] at off

theorem WideRows.choice_loop {i : Usize} {found : Bool}
    (rows : WideRows c ctx.program.exprs.nodes.val W h ms ps)
    (plain : found = false → ∀ {y}, Visited ps ms i.val y → singleChoice y.expr = false) :
    has_choice_loop ctx.program W.table.places.slice ms.made.slice found i
      ⦃ r => r = false → ∀ {y}, rows.region.active y → singleChoice y.expr = false ⦄ := by
  unfold has_choice_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i < Slice.len ms.made.slice
  case neg =>
    simp only [has_choice_loop.body,lt,↓reduceIte,bind_ok,spec_ok]
    rintro off y ⟨k,get,finished⟩
    obtain ⟨idx,mem,eq⟩ := rows.made.all k finished
    obtain ⟨j,atIndex⟩ := List.mem_iff_getElem?.mp mem
    have last : ms.made.val.length ≤ i.val := le_of_not_gt (fun h => lt ((slice_len_lt _ _).mpr h))
    exact plain off ⟨j,lt_of_lt_of_le (List.getElem?_eq_some_iff.mp atIndex).1 last,
      idx,atIndex,by rwa [eq]⟩
  cases found
  case true => simp only [has_choice_loop.body,lt,↓reduceIte,bind_ok,spec_ok,Bool.true_eq_false,false_implies]
  have index : i.val < ms.made.val.length := (slice_len_lt _ _).mp lt
  have read := List.getElem?_eq_getElem index
  have loc := List.getElem?_eq_getElem ((rows.made.lt _ (List.mem_of_getElem? read)).trans_le rows.slots)
  obtain ⟨p,get,rep⟩ := Lemma.Link.forall₂_getElem?' rows.table.1 loc
  obtain ⟨j,inc,eq⟩ := ga_add_one i (by have := ms.made.property; omega)
  obtain ⟨next,call,step⟩ := choice_step (ctx := ctx) (made := ms.made.slice)
    (places := W.table.places.slice) (i := i) read get rep inc
  simp only [call,bind_ok]
  refine rows.choice_loop (i := j) (found := next) ?_
  rintro off y ⟨k,earlier,z,seen,atY⟩
  by_cases before : k < i.val
  · exact plain rfl ⟨k,before,z,seen,atY⟩
  have same : k = i.val := by omega
  subst k
  rw [read] at seen
  cases seen
  rw [loc] at atY
  cases atY
  exact step off
termination_by ms.made.val.length - i.val
decreasing_by omega

theorem WideRows.has_choice_spec (rows : WideRows c ctx.program.exprs.nodes.val W h ms ps) :
    has_choice ctx W.table.places.slice ms.made.slice
      ⦃ r => r = false → ∀ {y}, rows.region.active y → singleChoice y.expr = false ⦄ :=
  rows.choice_loop (ctx := ctx) (i := 0#usize) (found := false) (by simp [Visited])

end Lemma.Ir.Execution.Conditions
