import LemmaVerified.Checker

/-! Non-vacuity of proof 2 (`core/VERIFIED.md`): a program built through the translated
constructors that the translated checker accepts. It has one definition `d` with a
parameter `x : number` and a result `r : number := x`. The checker is evaluated stage by
stage (`exA`: binder lists; `exT`: the term pass; `exC`: the member pass; `exP`, `exSh`:
no pass-through globals; `exH`: heights; `exRe`, `exPR`: the terms each context
reaches; `exK`: ranking, two passes), `exCheck` composes the stages, and `ex_sound`
applies `check_sound`. -/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr
namespace LemmaVerified.CheckerExample

theorem usize_add_eq (x y : Usize) (h : x.val + y.val ≤ Usize.max) : x + y = ok (usizeOf (x.val + y.val)) := by
  obtain ⟨z, hz, hv⟩ := usize_add_ok x y h
  rw [hz]
  congr 1
  apply (usize_eq_iff _ _).2
  rw [hv, usizeOf_val _ h]

theorem slice_from_getElem {α : Type} (l : List α) (h : l.length ≤ Usize.max) (i : Nat)
    (hi : i < (Slice.from l h).val.length) : (Slice.from l h)[i] = l[i]'(by simpa using hi) := by
  show (Slice.from l h).val[i] = _
  exact List.getElem_of_eq (Slice.from_val l h) _

theorem slice_from_val_getElem {α : Type} (l : List α) (h : l.length ≤ Usize.max) (i : Nat)
    (hi : i < (Slice.from l h).val.length) : (Slice.from l h).val[i] = l[i]'(by simpa using hi) :=
  List.getElem_of_eq (Slice.from_val l h) _

theorem into_iter_bind {X β : Type} (v : alloc.vec.Vec X) (f : alloc.vec.into_iter.IntoIter X → Result β) :
    Aeneas.Std.bind (alloc.vec.IntoIteratorVec.into_iter v) f = f v := bind_ok _ _

theorem vec_push_eq {X : Type} (v : alloc.vec.Vec X) (x : X) (h : v.val.length < Usize.max) :
    alloc.vec.Vec.push v x = ok (alloc.vec.Vec.from (v.val ++ [x]) (by simp; omega)) := by
  obtain ⟨r, hr, hv⟩ := push_eq v x h
  rw [hr]
  congr 1
  exact (alloc.vec.Vec.eq_iff _ _).2 (by rw [hv]; simp)

theorem into_next_new (X : Type) :
    alloc.vec.into_iter.IteratorIntoIter.next (alloc.vec.Vec.new X) = ok (none, alloc.vec.Vec.new X) :=
  into_next_nil _ rfl

theorem into_next_new_bind (X β : Type)
    (f : Option X × alloc.vec.into_iter.IntoIter X → Result β) :
    Aeneas.Std.bind (alloc.vec.into_iter.IteratorIntoIter.next (alloc.vec.Vec.new X)) f =
      f (none, alloc.vec.Vec.new X) := by
  rw [into_next_new]; exact bind_ok _ _

theorem scope_term_loop_nil (t : Usize) (scopes : Slice check.Scope)
    (acc : core.result.Result check.Scope check.Rejection) :
    check.scope_term_loop (alloc.vec.Vec.new _) t scopes acc = ok acc := by
  unfold check.scope_term_loop
  rw [loop]
  simp only [check.scope_term_loop.body]
  erw [into_next_nil (alloc.vec.Vec.new (Usize × Option Usize)) rfl]
  erw [bind_ok]
  show Aeneas.Std.bind (ok (done acc)) _ = ok acc
  erw [bind_ok]

def exInst : program.Scalar Unit where
  kind _ := ok .Number
  op_type _ _ := ok none

def vecOf {T : Type} (l : List T) (h : l.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec T :=
  alloc.vec.Vec.from l h

def numberT : program.Ty := ⟨0#usize, .Scalar .Number⟩

def exProgram : program.Program Unit where
  terms := vecOf [.Param 0#usize 0#usize]
  defs := vecOf [⟨0#usize, vecOf [⟨1#usize, .Scalar, numberT, none, vecOf []⟩],
    vecOf [⟨2#usize, numberT, 0#usize⟩], vecOf []⟩]
  implicits := vecOf []
  binders := vecOf []
  names := vecOf ["d", "x", "r"]

theorem usize_zero_val : (0#usize).val = 0 := rfl

theorem usizeOf_one : usizeOf 1 = 1#usize :=
  (usize_eq_iff _ _).2 (by rw [usizeOf_val 1 (by scalar_tac)]; rfl)

theorem exP_terms : exProgram.terms = vecOf [.Param 0#usize 0#usize] := rfl
theorem exP_defs : exProgram.defs = vecOf [⟨0#usize, vecOf [⟨1#usize, .Scalar, numberT, none, vecOf []⟩],
    vecOf [⟨2#usize, numberT, 0#usize⟩], vecOf []⟩] := rfl
theorem exP_implicits : exProgram.implicits = vecOf [] := rfl
theorem exP_binders : exProgram.binders = vecOf [] := rfl
theorem exP_names : exProgram.names = vecOf ["d", "x", "r"] := rfl
theorem exI_kind (s : Unit) : exInst.kind s = ok .Number := rfl
theorem exI_op (o : program.Op) (a : Slice program.Ty) : exInst.op_type o a = ok none := rfl

def exScopes : alloc.vec.Vec check.Scope := vecOf [⟨some 0#usize, vecOf []⟩]
def exSyns : alloc.vec.Vec check.Syn := vecOf [⟨0#usize, .Exact (.Scalar .Number)⟩]
theorem exS_val : exScopes.val = [⟨some 0#usize, vecOf []⟩] := by simp [exScopes, vecOf]
theorem exY_val : exSyns.val = [⟨0#usize, .Exact (.Scalar .Number)⟩] := by simp [exSyns, vecOf]

macro "eval_loops" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| repeat (first
    | (rw [loop]; simp (config := {maxSteps := 10000000}) (disch := first | (simp; scalar_tac) | simp | scalar_tac)
        [usize_add_eq, usizeOf_val, usizeOf_one, exP_terms, exP_defs, exP_implicits, exP_binders, exP_names, exI_kind,
        exI_op, exS_val, exY_val, vecOf, numberT, vec_push_eq,
        alloc.vec.Vec.index_usize, lift, next_lt, next_ge, deref_val, Slice.index_usize,
        into_iter_bind, slice_from_getElem, slice_from_val_getElem,
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, $ls,*])
    | (simp (config := {maxSteps := 10000000}) (disch := first | (simp; scalar_tac) | simp | scalar_tac)
        [usize_add_eq, usizeOf_val, usizeOf_one, exP_terms, exP_defs, exP_implicits, exP_binders, exP_names, exI_kind,
        exI_op, exS_val, exY_val, vecOf, numberT, vec_push_eq,
        alloc.vec.Vec.index_usize, lift, next_lt, next_ge, deref_val, Slice.index_usize,
        into_iter_bind, slice_from_getElem, slice_from_val_getElem,
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, $ls,*])))

theorem exA : check.binder_lists exProgram = ok (vecOf []) := by
  simp only [check.binder_lists, check.binder_lists_loop0, check.binder_lists_loop1]
  eval_loops [check.binder_lists_loop0.body, check.binder_lists_loop1.body, check.note_binder]

set_option maxHeartbeats 0 in
theorem exT : check.check_loop exInst exProgram (vecOf []) (.Ok (alloc.vec.Vec.new _, alloc.vec.Vec.new _)) 0#usize =
    ok (exProgram.terms, exProgram.defs, exProgram.implicits, exProgram.binders, exProgram.names,
      .Ok (vecOf [⟨some 0#usize, vecOf []⟩], vecOf [⟨0#usize, .Exact (.Scalar .Number)⟩])) := by
  simp only [check.check_loop]
  eval_loops [check.check_loop.body, check.term_step, check.scope_term, check.children, check.base_scope,
    scope_term_loop_nil,
    check.type_term, check.param_decl, check.syn_of_ty, clone_ty]

theorem exC1 : check.check_param exProgram 0#usize 0#usize (alloc.vec.Vec.deref exScopes)
    (alloc.vec.Vec.deref exSyns) = ok (.Ok ()) := by
  simp only [check.check_param]
  eval_loops [check.kind_ok, check.check_preds, check.check_preds_loop,
    check.check_preds_loop.body]

theorem exC2 : check.check_result exProgram 0#usize 0#usize (alloc.vec.Vec.deref exScopes)
    (alloc.vec.Vec.deref exSyns) = ok (.Ok ()) := by
  simp only [check.check_result]
  eval_loops [check.member_term, check.member_scope, check.fits, check.base_eq,
    program.ScalarKind.same, program.ScalarKind.code, alloc.vec.Vec.is_empty]

theorem exC3 : check.check_def exProgram 0#usize (alloc.vec.Vec.deref exScopes) (alloc.vec.Vec.deref exSyns) =
    ok (.Ok ()) := by
  simp only [check.check_def, check.check_params, check.check_params_loop, check.check_results,
    check.check_results_loop, check.check_providers, check.check_providers_loop]
  eval_loops [exC1, exC2, check.check_params_loop.body, check.check_results_loop.body,
    check.check_providers_loop.body]

theorem exC : check.check_members exProgram (alloc.vec.Vec.deref exScopes) (alloc.vec.Vec.deref exSyns) =
    ok (.Ok ()) := by
  simp only [check.check_members, check.check_members_loop, check.check_implicits, check.check_implicits_loop]
  eval_loops [exC3, check.check_members_loop.body, check.check_implicits_loop.body]


def R0 : check.Ranks := ⟨vecOf [vecOf [0#usize]], vecOf [vecOf [0#usize]], vecOf []⟩
def R1 : check.Ranks := ⟨vecOf [vecOf [0#usize]], vecOf [vecOf [1#usize]], vecOf []⟩
def N1 : alloc.vec.Vec Usize := vecOf [1#usize]
def H0 : alloc.vec.Vec Usize := vecOf [0#usize]

theorem exD1 : check.zero_ranks exProgram = ok R0 := by
  simp only [check.zero_ranks, check.zero_ranks_loop]
  eval_loops [check.zero_ranks_loop.body, check.zeros, alloc.vec.from_elem, list_clone_eq clone_usize_lawful]
  rfl

theorem exP : check.passes_of exProgram = ok (vecOf []) := by
  simp only [check.passes_of, check.passes_of_loop]
  eval_loops [check.passes_of_loop.body]

theorem exSh : check.shapes exProgram (alloc.vec.Vec.deref (vecOf [])) = ok (.Ok ()) := by
  simp only [check.shapes, check.shapes_loop0, check.shapes_loop1]
  eval_loops [check.shapes_loop0.body, check.shapes_loop1.body, check.binding_shape, check.binding_shape_loop,
    check.binding_shape_loop.body, check.term_shape]

theorem exAh : check.aheights_of exProgram (alloc.vec.Vec.deref H0) = ok (.Ok H0) := by
  simp only [check.aheights_of, check.aheights_of_loop]
  eval_loops [H0, check.aheights_of_loop.body, check.aheight_step, check.aheight_term, check.children,
    check.aheight_kids, check.aheight_kids_loop, check.aheight_kids_loop.body]

set_option maxHeartbeats 3000000 in
theorem exLift : check.lift_all exProgram (alloc.vec.Vec.deref H0) (alloc.vec.Vec.deref H0) = ok ⟨H0, none⟩ := by
  simp only [check.lift_all, check.lift_all_loop]
  eval_loops [H0, check.lift_all_loop.body, check.zeros, alloc.vec.from_elem, list_clone_eq clone_usize_lawful,
    check.lift_params, check.lift_params_loop, check.lift_params_loop.body, check.lift_preds,
    check.lift_preds_loop, check.lift_preds_loop.body, check.lift_results, check.lift_results_loop,
    check.lift_results_loop.body, check.lift_providers, check.lift_providers_loop, check.lift_providers_loop.body,
    check.lift, check.larger, vec_index_mut_usize]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp

theorem exZ : check.zeros (alloc.vec.Vec.len exProgram.defs) = ok H0 := by
  simp only [check.zeros, alloc.vec.from_elem]
  eval_loops [H0, list_clone_eq clone_usize_lawful]


theorem exHs : check.height_step (.Trying H0) exProgram = ok (.Done (.Ok (H0, H0))) := by
  simp only [check.height_step, exAh, bind_ok, exLift]

theorem exH : check.heights_of exProgram = ok (.Ok (H0, H0)) := by
  unfold check.heights_of check.heights_of_loop
  simp only [exZ, bind_ok]
  rw [loop]
  have h1 : (0#usize) < alloc.vec.Vec.len exProgram.defs := by simp [exP_defs, vecOf]
  simp only [check.heights_of_loop.body, h1, ↓reduceIte]
  have e : program.Program.mk exProgram.terms exProgram.defs exProgram.implicits exProgram.binders
      exProgram.names = exProgram := rfl
  have h2 : (0#usize) + 1#usize = ok 1#usize := by
    rw [usize_add_eq _ _ (by scalar_tac)]; congr 1; simpa using usizeOf_one
  have h3 : ¬ (1#usize < alloc.vec.Vec.len exProgram.defs) := by simp [exP_defs, vecOf]
  simp only [e, exHs, h2, bind_ok]
  rw [loop]
  simp only [h3, ↓reduceIte, bind_ok]

theorem usize_sub_eq (x y : Usize) (h : y.val ≤ x.val) : x - y = ok (usizeOf (x.val - y.val)) := by
  obtain ⟨z, hz, hv⟩ := usize_sub_ok x y h
  rw [hz]
  congr 1
  apply (usize_eq_iff _ _).2
  rw [hv, usizeOf_val _ (by scalar_tac)]

set_option maxHeartbeats 0 in
theorem exRoots : check.roots_of exProgram (alloc.vec.Vec.deref (vecOf [])) none = ok (vecOf [true]) := by
  simp only [check.roots_of, check.roots_of_loop0, check.roots_of_loop1, check.roots_of_loop2]
  eval_loops [alloc.vec.from_elem, list_clone_eq (show LawfulClone core.clone.CloneBool from fun _ => rfl),
    check.roots_of_loop0.body, check.roots_of_loop1.body, check.roots_of_loop2.body, check.same_ctx,
    check.mark_params, check.mark_params_loop, check.mark_params_loop.body, check.mark_results,
    check.mark_results_loop, check.mark_results_loop.body, check.mark_bindings, check.mark_bindings_loop,
    check.mark_bindings_loop.body, check.mark, vec_index_mut_usize, check.mark_preds, check.mark_preds_loop,
    check.mark_preds_loop.body]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp

theorem exMc : check.mark_children (vecOf [true]) (program.Term.Param 0#usize 0#usize : program.Term Unit) 0#usize =
    ok (.Ok (vecOf [true])) := by
  simp only [check.mark_children, check.is_apply, check.children, check.mark_children_loop1]
  eval_loops [check.mark_children_loop1.body]

theorem exRe : check.reach_of exProgram (alloc.vec.Vec.deref (vecOf [])) none = ok (.Ok (vecOf [true])) := by
  unfold check.reach_of check.reach_of_loop
  simp only [exRoots, bind_ok]
  have e : program.Program.mk exProgram.terms exProgram.defs exProgram.implicits exProgram.binders
      exProgram.names = exProgram := rfl
  have hlen : alloc.vec.Vec.len exProgram.terms = 1#usize := by
    apply (usize_eq_iff _ _).2; simp [exP_terms, vecOf]
  have hs : (1#usize) - 1#usize = ok 0#usize := by
    rw [usize_sub_eq _ _ (by scalar_tac)]; congr 1
    apply (usize_eq_iff _ _).2; rw [usizeOf_val _ (by scalar_tac)]; rfl
  have hstep : check.reach_step (.Ok (vecOf [true])) exProgram 0#usize = ok (.Ok (vecOf [true])) := by
    simp only [check.reach_step, branch_ok, bind_ok]
    have h0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) (vecOf [true]) 0#usize = ok true :=
      vec_index_of (by simp [vecOf])
    have h1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Term Unit)) exProgram.terms 0#usize =
        ok (.Param 0#usize 0#usize) := vec_index_of (by simp [exP_terms, vecOf])
    simp only [h0, h1, bind_ok, ↓reduceIte, exMc]
  have hp : (1#usize) > 0#usize := by scalar_tac
  have hz : ¬ ((0#usize) > 0#usize) := by scalar_tac
  rw [hlen, loop]
  simp only [check.reach_of_loop.body, e, hs, hstep, bind_ok, hp, ↓reduceIte]
  rw [loop]
  simp only [hz, ↓reduceIte, bind_ok]

theorem exPR : check.pass_reaches exProgram (alloc.vec.Vec.deref (vecOf [])) = ok (.Ok (vecOf [])) := by
  simp only [check.pass_reaches, check.pass_reaches_loop]
  eval_loops [check.pass_reaches_loop.body]

theorem exI : check.insts_of (alloc.vec.Vec.deref exSyns) = ok (vecOf [none]) := by
  simp only [check.insts_of, check.insts_of_loop]
  eval_loops [check.insts_of_loop.body, check.inst_defs, next_lt (alloc.vec.Vec.deref exSyns) 0 (by simp [exY_val]),
    next_ge (alloc.vec.Vec.deref exSyns) 1 (by simp [exY_val])]

/-- The facts of the example: no binders, no pass-through globals, the one term reached
in the strict context. -/
def exF : check.Facts := ⟨vecOf [], vecOf [], vecOf [none], ⟨vecOf [true], vecOf []⟩⟩
def B1 : check.Bounds := ⟨N1, alloc.vec.Vec.new _⟩

set_option maxHeartbeats 0 in
theorem exD2 (R : check.Ranks) (hR : R.params = vecOf [vecOf [0#usize]]) (strict : Slice Usize) :
    check.needs_of exProgram exF none strict R = ok (.Ok N1) := by
  simp only [check.needs_of, check.needs_of_loop]
  eval_loops [hR, check.needs_of_loop.body, check.need_step, check.need_term, check.succ]
  rfl

theorem exB (R : check.Ranks) (hR : R.params = vecOf [vecOf [0#usize]]) :
    check.bounds_of exProgram exF R = ok (.Ok B1) := by
  unfold check.bounds_of check.bounds_of_loop
  simp only [exD2 R hR, bind_ok, branch_ok]
  rw [loop]
  have h : ¬ ((0#usize) < alloc.vec.Vec.len exProgram.implicits) := by simp [exP_implicits, vecOf]
  simp only [check.bounds_of_loop.body, h, ↓reduceIte, bind_ok, branch_ok]
  rfl

theorem exR1 (st : check.Raise) (R : check.Ranks) :
    check.raise_params st exProgram 0#usize (alloc.vec.Vec.deref N1) R = ok st := by
  simp only [check.raise_params, check.raise_params_loop]
  eval_loops [check.raise_params_loop.body, check.raise_preds, check.raise_preds_loop,
    check.raise_preds_loop.body]

theorem exR2 (st : check.Raise) (R : check.Ranks) (bs : Slice (Usize × Usize)) (h : bs.val = [])
    (passes : Slice (Option Usize)) (pn : Slice (alloc.vec.Vec Usize)) :
    check.raise_bindings st bs passes (alloc.vec.Vec.deref N1) pn R = ok st := by
  simp only [check.raise_bindings, check.raise_bindings_loop]
  eval_loops [h, check.raise_bindings_loop.body]

set_option maxHeartbeats 3000000 in
theorem exR3a : check.raise_results ⟨R0, none⟩ exProgram 0#usize (alloc.vec.Vec.deref N1) R0 =
    ok ⟨R1, some (.Result 0#usize 0#usize)⟩ := by
  simp only [check.raise_results, check.raise_results_loop]
  eval_loops [R0, R1, N1, check.raise_results_loop.body, check.raise_result, check.note, check.larger,
    vec_index_mut_usize]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp only [set_val, alloc.vec.Vec.from_val]
  simp only [usize_zero_val, List.set_cons_zero, List.cons.injEq, and_true]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp

set_option maxHeartbeats 3000000 in
theorem exR3b : check.raise_results ⟨R0, none⟩ exProgram 0#usize (alloc.vec.Vec.deref N1) R1 =
    ok ⟨R1, none⟩ := by
  simp only [check.raise_results, check.raise_results_loop]
  eval_loops [R0, R1, N1, check.raise_results_loop.body, check.raise_result, check.note, check.larger,
    vec_index_mut_usize]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp only [set_val, alloc.vec.Vec.from_val]
  simp only [usize_zero_val, List.set_cons_zero, List.cons.injEq, and_true]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp

theorem exL1 (st : check.Raise) (R : check.Ranks) (needs : Slice Usize) :
    check.raise_all_loop1 exProgram.implicits R needs st 0#usize = ok st := by
  simp only [check.raise_all_loop1]
  eval_loops [check.raise_all_loop1.body]

theorem exL2 (st : check.Raise) (R : check.Ranks) (needs : Slice Usize) :
    check.raise_all_loop2 exProgram.terms exProgram.defs exProgram.implicits exProgram.binders exProgram.names
      B1.needs B1.pass_needs R (alloc.vec.Vec.deref exF.passes) exF.reaches needs
      (alloc.vec.Vec.deref B1.pass_needs) st 0#usize = ok st := by
  simp only [check.raise_all_loop2]
  eval_loops [check.raise_all_loop2.body]

set_option maxHeartbeats 3000000 in
theorem exL0a : check.raise_all_loop0 exProgram R0 (alloc.vec.Vec.deref exF.passes) (alloc.vec.Vec.deref B1.needs)
    (alloc.vec.Vec.deref B1.pass_needs) ⟨R0, none⟩ 0#usize =
    ok (exProgram.terms, exProgram.defs, exProgram.implicits, exProgram.binders, exProgram.names,
      ⟨R1, some (.Result 0#usize 0#usize)⟩) := by
  simp only [check.raise_all_loop0, B1]
  eval_loops [exR1, exR3a, exR2, check.raise_all_loop0.body]

set_option maxHeartbeats 3000000 in
theorem exL0b : check.raise_all_loop0 exProgram R1 (alloc.vec.Vec.deref exF.passes) (alloc.vec.Vec.deref B1.needs)
    (alloc.vec.Vec.deref B1.pass_needs) ⟨R0, none⟩ 0#usize =
    ok (exProgram.terms, exProgram.defs, exProgram.implicits, exProgram.binders, exProgram.names, ⟨R1, none⟩) := by
  simp only [check.raise_all_loop0, B1]
  eval_loops [exR1, exR3b, exR2, check.raise_all_loop0.body]

theorem exD3 : check.raise_all exProgram exF B1 R0 = ok ⟨R1, some (.Result 0#usize 0#usize)⟩ := by
  simp only [check.raise_all, exD1, bind_ok, exL0a]
  change (do
    let st1 ← check.raise_all_loop1 exProgram.implicits R0 (alloc.vec.Vec.deref B1.needs) ⟨R1, some (.Result 0#usize 0#usize)⟩ 0#usize
    check.raise_all_loop2 exProgram.terms exProgram.defs exProgram.implicits exProgram.binders exProgram.names
      B1.needs B1.pass_needs R0 (alloc.vec.Vec.deref exF.passes) exF.reaches (alloc.vec.Vec.deref B1.needs)
      (alloc.vec.Vec.deref B1.pass_needs) st1 0#usize) = _
  rw [exL1]
  exact (bind_ok _ _).trans (exL2 _ _ _)

theorem exD4 : check.raise_all exProgram exF B1 R1 = ok ⟨R1, none⟩ := by
  simp only [check.raise_all, exD1, bind_ok, exL0b]
  change (do
    let st1 ← check.raise_all_loop1 exProgram.implicits R1 (alloc.vec.Vec.deref B1.needs) ⟨R1, none⟩ 0#usize
    check.raise_all_loop2 exProgram.terms exProgram.defs exProgram.implicits exProgram.binders exProgram.names
      B1.needs B1.pass_needs R1 (alloc.vec.Vec.deref exF.passes) exF.reaches (alloc.vec.Vec.deref B1.needs)
      (alloc.vec.Vec.deref B1.pass_needs) st1 0#usize) = _
  rw [exL1]
  exact (bind_ok _ _).trans (exL2 _ _ _)

theorem exK1 : check.rank_step (.Trying R0) exProgram exF = ok (.Trying R1) := by
  rw [check.rank_step]
  simp only [exB R0 rfl, bind_ok, exD3]

theorem exK2 : check.rank_step (.Trying R1) exProgram exF = ok (.Done (.Ok (B1, R1))) := by
  rw [check.rank_step]
  simp only [exB R1 rfl, bind_ok, exD4]

theorem exKl : check.rank_loop exProgram exF (.Trying R0) 0#usize =
    ok (exProgram.terms, exProgram.defs, exProgram.implicits, exProgram.binders, exProgram.names,
      .Trying R1) := by
  simp only [check.rank_loop]
  eval_loops [check.rank_loop.body, exK1]

theorem exK : check.rank exProgram exF = ok (.Ok (B1, R1)) := by
  rw [check.rank]
  simp only [exD1, bind_ok, exKl]
  change (do
      let r1 ← check.bounds_of exProgram exF R1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => do
        let raised ← check.raise_all exProgram exF val R1
        match raised.failed with
        | none => ok (core.result.Result.Ok (val, R1))
        | some site => check.reject (check.Bounds × check.Ranks) site check.Reason.Cycle
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (check.Bounds × check.Ranks) (core.convert.FromSame check.Rejection) residual) = _
  rw [exB R1 rfl]
  refine (bind_ok _ _).trans ?_
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  refine (bind_ok _ _).trans ?_
  simp only []
  rw [exD4]
  exact (bind_ok _ _).trans rfl

theorem exE : program.Program.mk exProgram.terms exProgram.defs exProgram.implicits exProgram.binders
    exProgram.names = exProgram := rfl

theorem exCheck : check.check exInst exProgram = ok (.Ok ⟨exSyns, N1, R1, H0, H0⟩) := by
  rw [check.check, exA]
  refine (bind_ok _ _).trans ?_
  rw [exT]
  refine (bind_ok _ _).trans ?_
  change (do
    let cf ← core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok (exScopes, exSyns) :
        core.result.Result (alloc.vec.Vec check.Scope × alloc.vec.Vec check.Syn) check.Rejection)
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (scopes, syns) := val
      do
      let r ← check.check_members exProgram (alloc.vec.Vec.deref scopes) (alloc.vec.Vec.deref syns)
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ => do
        let passes ← check.passes_of exProgram
        let r1 ← check.shapes exProgram (alloc.vec.Vec.deref passes)
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ => do
          let r2 ← check.heights_of exProgram
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (aheights, heights) := val1
            do
            let r3 ← check.reach_of exProgram (alloc.vec.Vec.deref passes) none
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val2 => do
              let r4 ← check.pass_reaches exProgram (alloc.vec.Vec.deref passes)
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r4
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val3 => do
                let v5 ← check.insts_of (alloc.vec.Vec.deref syns)
                let r5 ← check.rank exProgram
                  ⟨vecOf ([] : List (Option Usize)), passes, v5, ⟨val2, val3⟩⟩
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r5
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue val4 =>
                  let (bounds, ranks) := val4
                  ok (core.result.Result.Ok
                    (⟨syns, bounds.needs, ranks, heights, aheights⟩ : check.Checked))
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    check.Checked (core.convert.FromSame check.Rejection) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  check.Checked (core.convert.FromSame check.Rejection) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                check.Checked (core.convert.FromSame check.Rejection) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              check.Checked (core.convert.FromSame check.Rejection) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            check.Checked (core.convert.FromSame check.Rejection) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          check.Checked (core.convert.FromSame check.Rejection) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        check.Checked (core.convert.FromSame check.Rejection) residual) = _
  simp only [bind_tc_ok, branch_ok, exC, exP, exSh, exH, exRe, exPR, exI]
  rw [show (⟨vecOf ([] : List (Option Usize)), vecOf [], vecOf [none], ⟨vecOf [true], vecOf []⟩⟩ : check.Facts) = exF
    from rfl, exK]
  simp only [bind_tc_ok, branch_ok]
  rfl

/-- A primitive interface for the example's one scalar. -/
def exPrim : LemmaCore.Prim Unit program.ScalarKind where
  apply _ _ := .computation
  compare _ _ := none
  equal _ _ := none
  place s _ := s
  ofNat _ := ()
  toNat _ := none
  fits _ _ := true
  addS _ _ := none
  mulS _ _ := none
  divS _ _ := none
  pos _ := false
  number _ := true

theorem exKinds : LawfulKinds exInst exPrim :=
  ⟨⟨fun _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩⟩, fun _ _ _ => rfl⟩

theorem exNodup : exProgram.names.val.Nodup := by
  simp [exProgram, vecOf]

/-- Non-vacuity: proof 2 applies to the example, which is well typed and ranked. -/
theorem ex_sound :
    (∀ root, root < exProgram.defs.val.length →
      LemmaCore.WTProgram (absProgram exProgram) exPrim (typingOf exInst) root) ∧
      ∀ L, LemmaCore.Ranked (absProgram exProgram) (cfgOf exProgram ⟨exSyns, N1, R1, H0, H0⟩ L) :=
  check_sound exInst exPrim exKinds exProgram exNodup ⟨exSyns, N1, R1, H0, H0⟩ exCheck

end LemmaVerified.CheckerExample
