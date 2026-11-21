import LemmaVerified.Checker

/-! Non-vacuity of proof 2 (`core/VERIFIED.md`): a program built through the translated
constructors that the translated checker accepts. It has one definition `d` with a
parameter `x : number` and a result `r : number := x`. The checker is evaluated stage by
stage (`exA`: binder lists; `exT`: the term pass; `exC`: the member pass; `exK`: ranking,
two passes), `exCheck` composes the stages, and `ex_sound` applies `check_sound`. -/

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

theorem exD1 : check.zero_ranks exProgram = ok R0 := by
  simp only [check.zero_ranks, check.zero_ranks_loop]
  eval_loops [check.zero_ranks_loop.body, check.zeros, alloc.vec.from_elem, list_clone_eq clone_usize_lawful]
  rfl

set_option maxHeartbeats 0 in
theorem exD2 (R : check.Ranks) (hR : R.params = vecOf [vecOf [0#usize]]) (L : alloc.vec.Vec (Option Usize)) :
    check.needs_of exProgram (alloc.vec.Vec.deref exSyns) (alloc.vec.Vec.deref L) R = ok (.Ok N1) := by
  simp only [check.needs_of, check.needs_of_loop]
  eval_loops [hR, check.needs_of_loop.body, check.need_step, check.need_term, check.succ]
  rfl

theorem exR1 (st : check.Raise) (R : check.Ranks) :
    check.raise_params st exProgram 0#usize (alloc.vec.Vec.deref N1) R = ok st := by
  simp only [check.raise_params, check.raise_params_loop]
  eval_loops [check.raise_params_loop.body, check.raise_preds, check.raise_preds_loop,
    check.raise_preds_loop.body]

theorem exR2 (st : check.Raise) (R : check.Ranks) (bs : Slice (Usize × Usize)) (h : bs.val = []) :
    check.raise_bindings st bs (alloc.vec.Vec.deref N1) R = ok st := by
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

theorem exL1 (st : check.Raise) (R : check.Ranks) :
    check.raise_all_loop1 exProgram.implicits (alloc.vec.Vec.deref N1) R st 0#usize = ok st := by
  simp only [check.raise_all_loop1]
  eval_loops [check.raise_all_loop1.body]

theorem exL2 (st : check.Raise) (R : check.Ranks) :
    check.raise_all_loop2 ⟨alloc.vec.Vec.deref exProgram.terms, 0⟩ (alloc.vec.Vec.deref N1) R st = ok st := by
  simp only [check.raise_all_loop2]
  eval_loops [check.raise_all_loop2.body]

set_option maxHeartbeats 3000000 in
theorem exL0a : check.raise_all_loop0 exProgram (alloc.vec.Vec.deref N1) R0 ⟨R0, none⟩ 0#usize =
    ok (exProgram.terms, exProgram.implicits, ⟨R1, some (.Result 0#usize 0#usize)⟩) := by
  simp only [check.raise_all_loop0]
  eval_loops [exR1, exR3a, exR2, check.raise_all_loop0.body]

set_option maxHeartbeats 3000000 in
theorem exL0b : check.raise_all_loop0 exProgram (alloc.vec.Vec.deref N1) R1 ⟨R0, none⟩ 0#usize =
    ok (exProgram.terms, exProgram.implicits, ⟨R1, none⟩) := by
  simp only [check.raise_all_loop0]
  eval_loops [exR1, exR3b, exR2, check.raise_all_loop0.body]

theorem exD3 : check.raise_all exProgram (alloc.vec.Vec.deref N1) R0 = ok ⟨R1, some (.Result 0#usize 0#usize)⟩ := by
  simp only [check.raise_all, exD1, bind_ok, exL0a]
  change (do
    let st1' ← check.raise_all_loop1 exProgram.implicits (alloc.vec.Vec.deref N1) R0 ⟨R1, some (.Result 0#usize 0#usize)⟩ 0#usize
    let iter ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
      (alloc.vec.Vec.deref exProgram.terms)
    check.raise_all_loop2 iter (alloc.vec.Vec.deref N1) R0 st1') = _
  simp only [exL1, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact (bind_ok _ _).trans ((bind_ok _ _).trans (exL2 _ _))

theorem exD4 : check.raise_all exProgram (alloc.vec.Vec.deref N1) R1 = ok ⟨R1, none⟩ := by
  simp only [check.raise_all, exD1, bind_ok, exL0b]
  change (do
    let st1' ← check.raise_all_loop1 exProgram.implicits (alloc.vec.Vec.deref N1) R1 ⟨R1, none⟩ 0#usize
    let iter ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
      (alloc.vec.Vec.deref exProgram.terms)
    check.raise_all_loop2 iter (alloc.vec.Vec.deref N1) R1 st1') = _
  simp only [exL1, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact (bind_ok _ _).trans ((bind_ok _ _).trans (exL2 _ _))

theorem exK1 (L : alloc.vec.Vec (Option Usize)) :
    check.rank_step (.Trying R0) exProgram (alloc.vec.Vec.deref exSyns) (alloc.vec.Vec.deref L) =
      ok (.Trying R1) := by
  rw [check.rank_step]
  simp only [exD2 R0 rfl L, bind_ok, exD3]

theorem exK2 (L : alloc.vec.Vec (Option Usize)) :
    check.rank_step (.Trying R1) exProgram (alloc.vec.Vec.deref exSyns) (alloc.vec.Vec.deref L) =
      ok (.Done (.Ok (N1, R1))) := by
  rw [check.rank_step]
  simp only [exD2 R1 rfl L, bind_ok, exD4]

theorem exKl (L : alloc.vec.Vec (Option Usize)) :
    check.rank_loop exProgram (alloc.vec.Vec.deref exSyns) (alloc.vec.Vec.deref L) (.Trying R0) 0#usize =
      ok (exProgram.terms, exProgram.defs, exProgram.implicits, exProgram.binders, exProgram.names,
        .Trying R1) := by
  simp only [check.rank_loop]
  eval_loops [check.rank_loop.body, exK1]

theorem exK (L : alloc.vec.Vec (Option Usize)) :
    check.rank exProgram (alloc.vec.Vec.deref exSyns) (alloc.vec.Vec.deref L) = ok (.Ok (N1, R1)) := by
  rw [check.rank]
  simp only [exD1, bind_ok, exKl]
  change (do
      let r1 ← check.needs_of exProgram (alloc.vec.Vec.deref exSyns) (alloc.vec.Vec.deref L) R1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
        | core.ops.control_flow.ControlFlow.Continue val => do
          let raised ← check.raise_all exProgram (alloc.vec.Vec.deref val) R1
          match raised.failed with
            | none => ok (core.result.Result.Ok (val, R1))
            | some site => check.reject (alloc.vec.Vec Usize × check.Ranks) site check.Reason.Cycle
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (alloc.vec.Vec Usize × check.Ranks) (core.convert.FromSame check.Rejection) residual) = _
  rw [exD2 R1 rfl L]
  refine (bind_ok _ _).trans ?_
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  refine (bind_ok _ _).trans ?_
  simp only []
  rw [exD4]
  exact (bind_ok _ _).trans rfl

theorem exCheck : check.check exInst exProgram = ok (.Ok ⟨exSyns, N1, R1⟩) := by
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
            let r1 ← check.rank exProgram (alloc.vec.Vec.deref syns)
              (alloc.vec.Vec.deref (vecOf ([] : List (Option Usize))))
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let (needs, ranks) := val1
                ok (core.result.Result.Ok ({ syns := syns, needs, ranks } : check.Checked))
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  check.Checked (core.convert.FromSame check.Rejection) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              check.Checked (core.convert.FromSame check.Rejection) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          check.Checked (core.convert.FromSame check.Rejection) residual) = _
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  refine (bind_ok _ _).trans ?_
  simp only []
  rw [exC]
  refine (bind_ok _ _).trans ?_
  simp only
  refine (bind_ok _ _).trans ?_
  simp only []
  rw [exK]
  refine (bind_ok _ _).trans ?_
  simp only
  exact (bind_ok _ _).trans rfl

/-- A primitive interface for the example's one scalar. -/
def exPrim : LemmaCore.Prim Unit program.ScalarKind where
  apply _ _ := .computation
  compare _ _ := none
  equal _ _ := none
  place s _ := s
  ofNat _ := ()
  toNat _ := none
  fits _ _ := true

theorem exKinds : LawfulKinds exInst exPrim :=
  ⟨⟨fun _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩⟩, fun _ _ _ => rfl⟩

theorem exNodup : exProgram.names.val.Nodup := by
  simp [exProgram, vecOf]

/-- Non-vacuity: proof 2 applies to the example, which is well typed and ranked. -/
theorem ex_sound :
    (∀ root, root < exProgram.defs.val.length →
      LemmaCore.WTProgram (absProgram exProgram) exPrim (typingOf exInst) root) ∧
      LemmaCore.Ranked (absProgram exProgram) (rankOf R1) (width exProgram) :=
  check_sound exInst exPrim exKinds exProgram exNodup ⟨exSyns, N1, R1⟩ exCheck

end LemmaVerified.CheckerExample
