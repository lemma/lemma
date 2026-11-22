import LemmaVerified.Checker

/-! Non-vacuity of proof 2 (`core/VERIFIED.md`): a program built through the translated
constructors that the translated checker accepts. It has one definition `d` with a
parameter `x : number`, a measure family owned by `d` whose one unit is dynamic (its scale
is the term `x`), and a result `r : measure` that is a literal in that unit sized by `d`'s
own instance. The checker is evaluated stage by stage (`exA`: binder lists; `exT`: the
term pass; `exC`: the member pass, the family's scale term among the members; `exP`,
`exSh`: no pass-through globals; `exH`: heights; `exRe`, `exPR`: the terms each context
reaches; `exK`: ranking, three passes: `x` at 0, the scale at 1, `r` at 2), `exCheck`
composes the stages, and `ex_sound` applies `check_sound`. -/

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
def measT : program.Ty := ⟨0#usize, .Measure 0#usize true⟩

def exTerms : alloc.vec.Vec (program.Term Unit) :=
  vecOf [.Param 0#usize 0#usize, .MeasLit () 0#usize 0#usize .Frame none]
def exDefs : alloc.vec.Vec program.Def :=
  vecOf [⟨0#usize, vecOf [⟨1#usize, .Scalar, numberT, none, vecOf [], none⟩],
    vecOf [⟨2#usize, measT, 1#usize⟩], vecOf []⟩]
def exFams : alloc.vec.Vec (program.Family Unit) := vecOf [⟨0#usize, vecOf [.Term 0#usize]⟩]

def exProgram : program.Program Unit where
  terms := exTerms
  defs := exDefs
  implicits := vecOf []
  binders := vecOf []
  names := vecOf ["d", "x", "r"]
  families := exFams

theorem usize_zero_val : (0#usize).val = 0 := rfl

theorem usizeOf_one : usizeOf 1 = 1#usize :=
  (usize_eq_iff _ _).2 (by rw [usizeOf_val 1 (by scalar_tac)]; rfl)

theorem usizeOf_two : usizeOf 2 = 2#usize :=
  (usize_eq_iff _ _).2 (by rw [usizeOf_val 2 (by scalar_tac)]; rfl)

theorem exP_terms : exProgram.terms = exTerms := rfl
theorem exP_defs : exProgram.defs = exDefs := rfl
theorem exP_implicits : exProgram.implicits = vecOf [] := rfl
theorem exP_binders : exProgram.binders = vecOf [] := rfl
theorem exP_names : exProgram.names = vecOf ["d", "x", "r"] := rfl
theorem exP_fams : exProgram.families = exFams := rfl
theorem exI_kind (s : Unit) : exInst.kind s = ok .Number := rfl
theorem exI_op (o : program.Op) (a : Slice program.Ty) : exInst.op_type o a = ok none := rfl

def exScopes : alloc.vec.Vec check.Scope := vecOf [⟨some 0#usize, vecOf []⟩, ⟨some 0#usize, vecOf []⟩]
def exSyns : alloc.vec.Vec check.Syn :=
  vecOf [⟨0#usize, .Exact (.Scalar .Number)⟩, ⟨0#usize, .Exact (.Measure 0#usize true)⟩]
theorem exS_val : exScopes.val = [⟨some 0#usize, vecOf []⟩, ⟨some 0#usize, vecOf []⟩] := by
  simp [exScopes, vecOf]
theorem exY_val : exSyns.val = [⟨0#usize, .Exact (.Scalar .Number)⟩, ⟨0#usize, .Exact (.Measure 0#usize true)⟩] := by
  simp [exSyns, vecOf]

macro "eval_loops" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| repeat (first
    | (rw [loop]; simp (config := {maxSteps := 10000000}) (disch := first | (simp; scalar_tac) | simp | scalar_tac)
        [usize_add_eq, usizeOf_val, usizeOf_one, usizeOf_two, exP_terms, exP_defs, exP_implicits, exP_binders,
        exP_names, exP_fams, exTerms, exDefs, exFams, exI_kind,
        exI_op, exS_val, exY_val, vecOf, numberT, measT, vec_push_eq,
        alloc.vec.Vec.index_usize, lift, next_lt, next_ge, deref_val, Slice.index_usize,
        into_iter_bind, slice_from_getElem, slice_from_val_getElem,
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, $ls,*])
    | (simp (config := {maxSteps := 10000000}) (disch := first | (simp; scalar_tac) | simp | scalar_tac)
        [usize_add_eq, usizeOf_val, usizeOf_one, usizeOf_two, exP_terms, exP_defs, exP_implicits, exP_binders,
        exP_names, exP_fams, exTerms, exDefs, exFams, exI_kind,
        exI_op, exS_val, exY_val, vecOf, numberT, measT, vec_push_eq,
        alloc.vec.Vec.index_usize, lift, next_lt, next_ge, deref_val, Slice.index_usize,
        into_iter_bind, slice_from_getElem, slice_from_val_getElem,
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, $ls,*])))

theorem exA : check.binder_lists exProgram = ok (vecOf []) := by
  simp only [check.binder_lists, check.binder_lists_loop0, check.binder_lists_loop1]
  eval_loops [check.binder_lists_loop0.body, check.binder_lists_loop1.body, check.note_binder]

set_option maxHeartbeats 0 in
theorem exT : check.check_loop exInst exProgram (vecOf []) (.Ok (alloc.vec.Vec.new _, alloc.vec.Vec.new _)) 0#usize =
    ok (exProgram.terms, exProgram.defs, exProgram.implicits, exProgram.binders, exProgram.names,
      exProgram.families, .Ok (exScopes, exSyns)) := by
  simp only [check.check_loop]
  eval_loops [check.check_loop.body, check.term_step, check.scope_term, check.children, check.base_scope,
    check.frame_owner, check.family_owner, check.kids_opt, scope_term_loop_nil,
    check.type_term, check.param_decl, check.syn_of_ty, clone_ty, check.unit_of, check.family_of,
    check.require_number, program.ScalarKind.same, program.ScalarKind.code, check.owner_ok, check.is_none_term,
    check.measure_syn]
  simp [exScopes, exSyns, vecOf]

theorem exE : (⟨exProgram.terms, exProgram.defs, exProgram.implicits, exProgram.binders,
    exProgram.names, exProgram.families⟩ : program.Program Unit) = exProgram := rfl

set_option maxHeartbeats 0 in
theorem exC1 : check.check_param exProgram 0#usize 0#usize (alloc.vec.Vec.deref exScopes)
    (alloc.vec.Vec.deref exSyns) = ok (.Ok ()) := by
  simp only [check.check_param]
  eval_loops [check.kind_ok, check.check_preds, check.check_preds_loop,
    check.check_preds_loop.body, check.origin_reason, check.measure_of]

set_option maxHeartbeats 0 in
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

set_option maxHeartbeats 0 in
theorem exCF : check.check_families exInst exProgram (alloc.vec.Vec.deref exScopes) (alloc.vec.Vec.deref exSyns) =
    ok (.Ok ()) := by
  simp only [check.check_families, check.check_families_loop]
  eval_loops [check.check_families_loop.body, check.check_family, check.check_family_loop,
    check.check_family_loop.body, check.check_scale,
    check.scale_reason, check.number_ty, check.scalar_ty, check.member_term, check.member_scope, check.fits,
    check.base_eq, program.ScalarKind.same, program.ScalarKind.code, alloc.vec.Vec.is_empty]

theorem exCI : check.check_implicits exProgram (alloc.vec.Vec.deref exScopes) (alloc.vec.Vec.deref exSyns) =
    ok (.Ok ()) := by
  simp only [check.check_implicits, check.check_implicits_loop]
  eval_loops [check.check_implicits_loop.body]

theorem exCM : check.check_members_loop exProgram (alloc.vec.Vec.deref exScopes) (alloc.vec.Vec.deref exSyns)
    (.Ok ()) 0#usize = ok (exProgram.terms, exProgram.defs, exProgram.implicits, exProgram.binders,
      exProgram.names, exProgram.families, .Ok ()) := by
  simp only [check.check_members_loop]
  eval_loops [exC3, check.check_members_loop.body]

theorem exC : check.check_members exInst exProgram (alloc.vec.Vec.deref exScopes) (alloc.vec.Vec.deref exSyns) =
    ok (.Ok ()) := by
  rw [check.check_members, exCM]
  simp [exE, exCI, exCF]

def R0 : check.Ranks := ⟨vecOf [vecOf [0#usize]], vecOf [vecOf [0#usize]], vecOf [], vecOf [vecOf [0#usize]]⟩
def R1 : check.Ranks := ⟨vecOf [vecOf [0#usize]], vecOf [vecOf [1#usize]], vecOf [], vecOf [vecOf [1#usize]]⟩
def R2 : check.Ranks := ⟨vecOf [vecOf [0#usize]], vecOf [vecOf [2#usize]], vecOf [], vecOf [vecOf [1#usize]]⟩
def N11 : alloc.vec.Vec Usize := vecOf [1#usize, 1#usize]
def N12 : alloc.vec.Vec Usize := vecOf [1#usize, 2#usize]
def H0 : alloc.vec.Vec Usize := vecOf [0#usize]
def AH0 : alloc.vec.Vec Usize := vecOf [0#usize, 0#usize]

set_option maxHeartbeats 0 in
theorem exD1 : check.zero_ranks exProgram = ok R0 := by
  simp only [check.zero_ranks, check.zero_ranks_loop0, check.zero_ranks_loop1]
  eval_loops [check.zero_ranks_loop0.body, check.zero_ranks_loop1.body, check.zeros, alloc.vec.from_elem,
    list_clone_eq clone_usize_lawful]
  rfl

set_option maxHeartbeats 0 in
theorem exP : check.passes_of exProgram = ok (vecOf []) := by
  simp only [check.passes_of, check.passes_of_loop]
  eval_loops [check.passes_of_loop.body]

set_option maxHeartbeats 0 in
theorem exSh : check.shapes exProgram (alloc.vec.Vec.deref (vecOf [])) = ok (.Ok ()) := by
  simp only [check.shapes, check.shapes_loop0, check.shapes_loop1]
  eval_loops [check.shapes_loop0.body, check.shapes_loop1.body, check.binding_shape, check.binding_shape_loop,
    check.binding_shape_loop.body, check.term_shape]

set_option maxHeartbeats 0 in
theorem exAh : check.aheights_of exProgram (alloc.vec.Vec.deref H0) = ok (.Ok AH0) := by
  simp only [check.aheights_of, check.aheights_of_loop]
  eval_loops [H0, AH0, check.aheights_of_loop.body, check.aheight_step, check.aheight_term, check.children,
    check.kids_opt, check.aheight_kids, check.aheight_kids_loop, check.aheight_kids_loop.body]

set_option maxHeartbeats 0 in
theorem exLift : check.lift_all exProgram (alloc.vec.Vec.deref AH0) (alloc.vec.Vec.deref H0) = ok ⟨H0, none⟩ := by
  simp only [check.lift_all, check.lift_all_loop0, check.lift_all_loop1]
  eval_loops [H0, AH0, check.lift_all_loop0.body, check.lift_all_loop1.body, check.zeros, alloc.vec.from_elem,
    list_clone_eq clone_usize_lawful,
    check.lift_params, check.lift_params_loop, check.lift_params_loop.body, check.lift_preds,
    check.lift_preds_loop, check.lift_preds_loop.body, check.lift_results, check.lift_results_loop,
    check.lift_results_loop.body, check.lift_providers, check.lift_providers_loop, check.lift_providers_loop.body,
    check.lift_scales, check.lift_scales_loop, check.lift_scales_loop.body,
    check.lift, check.larger, vec_index_mut_usize]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp

set_option maxHeartbeats 0 in
theorem exZ : check.zeros (alloc.vec.Vec.len exProgram.defs) = ok H0 := by
  simp only [check.zeros, alloc.vec.from_elem]
  eval_loops [H0, list_clone_eq clone_usize_lawful]

set_option maxHeartbeats 0 in
theorem exHs : check.height_step (.Trying H0) exProgram = ok (.Done (.Ok (AH0, H0))) := by
  simp only [check.height_step, exAh, bind_ok, exLift]

set_option maxHeartbeats 0 in
theorem exH : check.heights_of exProgram = ok (.Ok (AH0, H0)) := by
  unfold check.heights_of check.heights_of_loop
  simp only [exZ, bind_ok]
  rw [loop]
  have h1 : (0#usize) < alloc.vec.Vec.len exProgram.defs := by simp [exP_defs, exDefs, vecOf]
  simp only [check.heights_of_loop.body, h1, ↓reduceIte]
  have h2 : (0#usize) + 1#usize = ok 1#usize := by
    rw [usize_add_eq _ _ (by scalar_tac)]; congr 1; simpa using usizeOf_one
  have h3 : ¬ (1#usize < alloc.vec.Vec.len exProgram.defs) := by simp [exP_defs, exDefs, vecOf]
  simp only [exE, exHs, h2, bind_ok]
  rw [loop]
  simp only [h3, ↓reduceIte, bind_ok]

theorem usize_sub_eq (x y : Usize) (h : y.val ≤ x.val) : x - y = ok (usizeOf (x.val - y.val)) := by
  obtain ⟨z, hz, hv⟩ := usize_sub_ok x y h
  rw [hz]
  congr 1
  apply (usize_eq_iff _ _).2
  rw [hv, usizeOf_val _ (by scalar_tac)]

set_option maxHeartbeats 0 in
theorem exRoots : check.roots_of exProgram (alloc.vec.Vec.deref (vecOf [])) none = ok (vecOf [true, true]) := by
  simp only [check.roots_of, check.roots_of_loop0, check.roots_of_loop1, check.roots_of_loop2, check.roots_of_loop3]
  eval_loops [alloc.vec.from_elem, list_clone_eq (show LawfulClone core.clone.CloneBool from fun _ => rfl),
    check.roots_of_loop0.body, check.roots_of_loop1.body, check.roots_of_loop2.body, check.roots_of_loop3.body,
    check.same_ctx,
    check.mark_params, check.mark_params_loop, check.mark_params_loop.body, check.mark_results,
    check.mark_results_loop, check.mark_results_loop.body, check.mark_bindings, check.mark_bindings_loop,
    check.mark_bindings_loop.body, check.mark, vec_index_mut_usize, check.mark_preds, check.mark_preds_loop,
    check.mark_preds_loop.body, check.mark_scales, check.mark_scales_loop, check.mark_scales_loop.body]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp

set_option maxHeartbeats 0 in
theorem exRe : check.reach_of exProgram (alloc.vec.Vec.deref (vecOf [])) none = ok (.Ok (vecOf [true, true])) := by
  unfold check.reach_of check.reach_of_loop
  simp only [exRoots, bind_ok]
  have hlen : alloc.vec.Vec.len exProgram.terms = 2#usize := by
    apply (usize_eq_iff _ _).2; simp [exP_terms, exTerms, vecOf]
  have hs1 : (2#usize) - 1#usize = ok 1#usize := by
    rw [usize_sub_eq _ _ (by scalar_tac)]; congr 1
    apply (usize_eq_iff _ _).2; rw [usizeOf_val _ (by scalar_tac)]; rfl
  have hs0 : (1#usize) - 1#usize = ok 0#usize := by
    rw [usize_sub_eq _ _ (by scalar_tac)]; congr 1
    apply (usize_eq_iff _ _).2; rw [usizeOf_val _ (by scalar_tac)]; rfl
  have hstep : ∀ (t : Usize) (tm : program.Term Unit), t.val < 2 →
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Term Unit)) exProgram.terms t = ok tm →
      check.is_apply tm = ok false → check.children tm t = ok (.Ok (alloc.vec.Vec.new _)) →
      check.reach_step (.Ok (vecOf [true, true])) exProgram t = ok (.Ok (vecOf [true, true])) := by
    intro t tm ht h1 hia hch
    simp only [check.reach_step, branch_ok, bind_ok]
    have h0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) (vecOf [true, true]) t = ok true := by
      apply vec_index_of
      have : t.val = 0 ∨ t.val = 1 := by omega
      rcases this with h | h <;> simp [vecOf, h]
    simp only [h0, h1, bind_ok, ↓reduceIte]
    simp only [check.mark_children, hia, hch, bind_ok, branch_ok, Bool.false_eq_true, ↓reduceIte,
      check.mark_children_loop1]
    eval_loops [check.mark_children_loop1.body]
  have hs1' := hstep 1#usize (.MeasLit () 0#usize 0#usize .Frame none) (by simp)
    (vec_index_of (by simp [exP_terms, exTerms, vecOf])) rfl (by simp [check.children, check.kids_opt])
  have hs0' := hstep 0#usize (.Param 0#usize 0#usize) (by simp)
    (vec_index_of (by simp [exP_terms, exTerms, vecOf])) rfl (by simp [check.children])
  have hp2 : (2#usize) > 0#usize := by scalar_tac
  have hp1 : (1#usize) > 0#usize := by scalar_tac
  have hz : ¬ ((0#usize) > 0#usize) := by scalar_tac
  rw [hlen, loop]
  simp only [check.reach_of_loop.body, exE, hs1, hs1', bind_ok, hp2, ↓reduceIte]
  rw [loop]
  simp only [hs0, hs0', bind_ok, hp1, ↓reduceIte]
  rw [loop]
  simp only [hz, ↓reduceIte, bind_ok]

set_option maxHeartbeats 0 in
theorem exPR : check.pass_reaches exProgram (alloc.vec.Vec.deref (vecOf [])) = ok (.Ok (vecOf [])) := by
  simp only [check.pass_reaches, check.pass_reaches_loop]
  eval_loops [check.pass_reaches_loop.body]

set_option maxHeartbeats 0 in
theorem exI : check.insts_of (alloc.vec.Vec.deref exSyns) = ok (vecOf [none, none]) := by
  simp only [check.insts_of, check.insts_of_loop]
  eval_loops [check.insts_of_loop.body, check.inst_defs, next_lt (alloc.vec.Vec.deref exSyns) 0 (by simp [exY_val]),
    next_lt (alloc.vec.Vec.deref exSyns) 1 (by simp [exY_val]),
    next_ge (alloc.vec.Vec.deref exSyns) 2 (by simp [exY_val])]

/-- The facts of the example: no binders, no pass-through globals, both terms reached in
the strict context. -/
def exF : check.Facts := ⟨vecOf [], vecOf [], vecOf [none, none], ⟨vecOf [true, true], vecOf []⟩⟩
def B11 : check.Bounds := ⟨N11, alloc.vec.Vec.new _⟩
def B12 : check.Bounds := ⟨N12, alloc.vec.Vec.new _⟩

set_option maxHeartbeats 0 in
theorem exD2a (R : check.Ranks) (hp : R.params = vecOf [vecOf [0#usize]]) (hs : R.scales = vecOf [vecOf [0#usize]])
    (strict : Slice Usize) : check.needs_of exProgram exF none strict R = ok (.Ok N11) := by
  simp only [check.needs_of, check.needs_of_loop]
  eval_loops [hp, hs, N11, check.needs_of_loop.body, check.need_step, check.need_term, check.succ, check.scale_need,
    check.dynamic_unit, check.is_term_scale, check.opt_need, check.larger]

set_option maxHeartbeats 0 in
theorem exD2b (R : check.Ranks) (hp : R.params = vecOf [vecOf [0#usize]]) (hs : R.scales = vecOf [vecOf [1#usize]])
    (strict : Slice Usize) : check.needs_of exProgram exF none strict R = ok (.Ok N12) := by
  simp only [check.needs_of, check.needs_of_loop]
  eval_loops [hp, hs, N12, check.needs_of_loop.body, check.need_step, check.need_term, check.succ, check.scale_need,
    check.dynamic_unit, check.is_term_scale, check.opt_need, check.larger]

theorem exBnd (R : check.Ranks) (N : alloc.vec.Vec Usize)
    (hN : check.needs_of exProgram exF none (alloc.vec.Vec.deref (alloc.vec.Vec.new Usize)) R = ok (.Ok N)) :
    check.bounds_of exProgram exF R = ok (.Ok ⟨N, alloc.vec.Vec.new _⟩) := by
  unfold check.bounds_of check.bounds_of_loop
  simp only [hN, bind_ok, branch_ok]
  rw [loop]
  have h : ¬ ((0#usize) < alloc.vec.Vec.len exProgram.implicits) := by simp [exP_implicits, vecOf]
  simp only [check.bounds_of_loop.body, h, ↓reduceIte, bind_ok, branch_ok]

theorem exB0 : check.bounds_of exProgram exF R0 = ok (.Ok B11) := exBnd R0 N11 (exD2a R0 rfl rfl _)
theorem exB1 : check.bounds_of exProgram exF R1 = ok (.Ok B12) := exBnd R1 N12 (exD2b R1 rfl rfl _)
theorem exB2 : check.bounds_of exProgram exF R2 = ok (.Ok B12) := exBnd R2 N12 (exD2b R2 rfl rfl _)

def RA : check.Ranks := ⟨vecOf [vecOf [0#usize]], vecOf [vecOf [1#usize]], vecOf [], vecOf [vecOf [0#usize]]⟩
def RB : check.Ranks := ⟨vecOf [vecOf [0#usize]], vecOf [vecOf [2#usize]], vecOf [], vecOf [vecOf [0#usize]]⟩

set_option maxHeartbeats 0 in
theorem exRP (st : check.Raise) (R : check.Ranks) (needs : Slice Usize) :
    check.raise_params st exProgram 0#usize needs R = ok st := by
  simp only [check.raise_params, check.raise_params_loop]
  eval_loops [check.raise_params_loop.body, check.raise_preds, check.raise_preds_loop,
    check.raise_preds_loop.body, check.raise_measure, check.measure_of]

theorem exRB (st : check.Raise) (R : check.Ranks) (bs : Slice (Usize × Usize)) (h : bs.val = [])
    (passes : Slice (Option Usize)) (needs : Slice Usize) (pn : Slice (alloc.vec.Vec Usize)) :
    check.raise_bindings st bs passes needs pn R = ok st := by
  simp only [check.raise_bindings, check.raise_bindings_loop]
  eval_loops [h, check.raise_bindings_loop.body]

set_option maxHeartbeats 0 in
theorem exRRa : check.raise_results ⟨R0, none⟩ exProgram 0#usize (alloc.vec.Vec.deref N11) R0 =
    ok ⟨RA, some (.Result 0#usize 0#usize)⟩ := by
  simp only [check.raise_results, check.raise_results_loop]
  eval_loops [R0, RA, N11, check.raise_results_loop.body, check.raise_result, check.note, check.larger,
    vec_index_mut_usize]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp only [set_val, alloc.vec.Vec.from_val]
  simp only [usize_zero_val, List.set_cons_zero, List.cons.injEq, and_true]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp

set_option maxHeartbeats 0 in
theorem exRRb (R : check.Ranks) (hR : R.results = vecOf [vecOf [1#usize]]) :
    check.raise_results ⟨R0, none⟩ exProgram 0#usize (alloc.vec.Vec.deref N12) R =
    ok ⟨RB, some (.Result 0#usize 0#usize)⟩ := by
  simp only [check.raise_results, check.raise_results_loop]
  eval_loops [hR, R0, RB, N12, check.raise_results_loop.body, check.raise_result, check.note, check.larger,
    vec_index_mut_usize]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp only [set_val, alloc.vec.Vec.from_val]
  simp only [usize_zero_val, List.set_cons_zero, List.cons.injEq, and_true]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp

set_option maxHeartbeats 0 in
theorem exRRc : check.raise_results ⟨R0, none⟩ exProgram 0#usize (alloc.vec.Vec.deref N12) R2 =
    ok ⟨RB, none⟩ := by
  simp only [check.raise_results, check.raise_results_loop]
  eval_loops [R0, RB, R2, N12, check.raise_results_loop.body, check.raise_result, check.note, check.larger,
    vec_index_mut_usize]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp only [set_val, alloc.vec.Vec.from_val]
  simp only [usize_zero_val, List.set_cons_zero, List.cons.injEq, and_true]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp

set_option maxHeartbeats 0 in
theorem exL0a : check.raise_all_loop0 exProgram R0 (alloc.vec.Vec.deref exF.passes) (alloc.vec.Vec.deref B11.needs)
    (alloc.vec.Vec.deref B11.pass_needs) ⟨R0, none⟩ 0#usize =
    ok (exProgram.terms, exProgram.defs, exProgram.implicits, exProgram.binders, exProgram.names,
      exProgram.families, ⟨RA, some (.Result 0#usize 0#usize)⟩) := by
  simp only [check.raise_all_loop0, B11]
  eval_loops [exRP, exRRa, exRB, check.raise_all_loop0.body]

set_option maxHeartbeats 0 in
theorem exL0b : check.raise_all_loop0 exProgram R1 (alloc.vec.Vec.deref exF.passes) (alloc.vec.Vec.deref B12.needs)
    (alloc.vec.Vec.deref B12.pass_needs) ⟨R0, none⟩ 0#usize =
    ok (exProgram.terms, exProgram.defs, exProgram.implicits, exProgram.binders, exProgram.names,
      exProgram.families, ⟨RB, some (.Result 0#usize 0#usize)⟩) := by
  simp only [check.raise_all_loop0, B12]
  eval_loops [exRP, exRRb R1 rfl, exRB, check.raise_all_loop0.body]

set_option maxHeartbeats 0 in
theorem exL0c : check.raise_all_loop0 exProgram R2 (alloc.vec.Vec.deref exF.passes) (alloc.vec.Vec.deref B12.needs)
    (alloc.vec.Vec.deref B12.pass_needs) ⟨R0, none⟩ 0#usize =
    ok (exProgram.terms, exProgram.defs, exProgram.implicits, exProgram.binders, exProgram.names,
      exProgram.families, ⟨RB, none⟩) := by
  simp only [check.raise_all_loop0, B12]
  eval_loops [exRP, exRRc, exRB, check.raise_all_loop0.body]

set_option maxHeartbeats 0 in
theorem exL1a : check.raise_all_loop1 exProgram.terms exProgram.defs exProgram.implicits exProgram.binders
    exProgram.names exProgram.families R0 (alloc.vec.Vec.deref B11.needs) ⟨RA, some (.Result 0#usize 0#usize)⟩
    0#usize = ok ⟨R1, some (.Result 0#usize 0#usize)⟩ := by
  simp only [check.raise_all_loop1, B11]
  eval_loops [R0, RA, R1, N11, check.raise_all_loop1.body, check.raise_family, check.raise_family_loop,
    check.raise_family_loop.body, check.raise_unit, check.raise_scale, check.note, check.larger, vec_index_mut_usize]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp only [set_val, alloc.vec.Vec.from_val]
  simp only [usize_zero_val, List.set_cons_zero, List.cons.injEq, and_true]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp

set_option maxHeartbeats 0 in
theorem exL1b : check.raise_all_loop1 exProgram.terms exProgram.defs exProgram.implicits exProgram.binders
    exProgram.names exProgram.families R1 (alloc.vec.Vec.deref B12.needs) ⟨RB, some (.Result 0#usize 0#usize)⟩
    0#usize = ok ⟨R2, some (.Result 0#usize 0#usize)⟩ := by
  simp only [check.raise_all_loop1, B12]
  eval_loops [R1, RB, R2, N12, check.raise_all_loop1.body, check.raise_family, check.raise_family_loop,
    check.raise_family_loop.body, check.raise_unit, check.raise_scale, check.note, check.larger, vec_index_mut_usize]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp only [set_val, alloc.vec.Vec.from_val]
  simp only [usize_zero_val, List.set_cons_zero, List.cons.injEq, and_true]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp

set_option maxHeartbeats 0 in
theorem exL1c : check.raise_all_loop1 exProgram.terms exProgram.defs exProgram.implicits exProgram.binders
    exProgram.names exProgram.families R2 (alloc.vec.Vec.deref B12.needs) ⟨RB, none⟩
    0#usize = ok ⟨R2, none⟩ := by
  simp only [check.raise_all_loop1, B12]
  eval_loops [R2, RB, N12, check.raise_all_loop1.body, check.raise_family, check.raise_family_loop,
    check.raise_family_loop.body, check.raise_unit, check.raise_scale, check.note, check.larger, vec_index_mut_usize]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp only [set_val, alloc.vec.Vec.from_val]
  simp only [usize_zero_val, List.set_cons_zero, List.cons.injEq, and_true]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp

theorem exL2 (st : check.Raise) (R : check.Ranks) (needs : Slice Usize) :
    check.raise_all_loop2 exProgram.implicits R needs st 0#usize = ok st := by
  simp only [check.raise_all_loop2]
  eval_loops [check.raise_all_loop2.body]

set_option maxHeartbeats 0 in
theorem exL3 (st : check.Raise) (R : check.Ranks) (B : check.Bounds) (needs : Slice Usize) :
    check.raise_all_loop3 exProgram.terms exProgram.defs exProgram.implicits exProgram.binders exProgram.names
      exProgram.families B.needs B.pass_needs R (alloc.vec.Vec.deref exF.passes) exF.reaches needs
      (alloc.vec.Vec.deref B.pass_needs) st 0#usize = ok st := by
  simp only [check.raise_all_loop3]
  eval_loops [check.raise_all_loop3.body]

theorem exD3a : check.raise_all exProgram exF B11 R0 = ok ⟨R1, some (.Result 0#usize 0#usize)⟩ := by
  simp [check.raise_all, exD1, exL0a, exL1a, exL2, exL3]

theorem exD3b : check.raise_all exProgram exF B12 R1 = ok ⟨R2, some (.Result 0#usize 0#usize)⟩ := by
  simp [check.raise_all, exD1, exL0b, exL1b, exL2, exL3]

theorem exD3c : check.raise_all exProgram exF B12 R2 = ok ⟨R2, none⟩ := by
  simp [check.raise_all, exD1, exL0c, exL1c, exL2, exL3]

theorem exK1 : check.rank_step (.Trying R0) exProgram exF = ok (.Trying R1) := by
  rw [check.rank_step]
  simp only [exB0, bind_ok, exD3a]

theorem exK2 : check.rank_step (.Trying R1) exProgram exF = ok (.Trying R2) := by
  rw [check.rank_step]
  simp only [exB1, bind_ok, exD3b]

set_option maxHeartbeats 0 in
theorem exKl : check.rank_loop exProgram exF (.Trying R0) 0#usize =
    ok (exProgram.terms, exProgram.defs, exProgram.implicits, exProgram.binders, exProgram.names,
      exProgram.families, .Trying R2) := by
  simp only [check.rank_loop]
  eval_loops [check.rank_loop.body, exK1, exK2]

theorem exK : check.rank exProgram exF = ok (.Ok (B12, R2)) := by
  rw [check.rank, exD1, bind_ok, exKl]
  simp [exE, exB2, exD3c]

theorem exCheck : check.check exInst exProgram = ok (.Ok ⟨exSyns, N12, R2, H0, AH0⟩) := by
  rw [check.check, exA, bind_ok, exT]
  simp only [bind_ok]
  simp [exE, exC, exP, exSh, exH, exRe, exPR, exI]
  rw [show (⟨vecOf ([] : List (Option Usize)), vecOf [], vecOf [none, none], ⟨vecOf [true, true], vecOf []⟩⟩ :
    check.Facts) = exF from rfl, exK]
  simp [B12]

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
      ∀ L, LemmaCore.Ranked (absProgram exProgram) (cfgOf exProgram ⟨exSyns, N12, R2, H0, AH0⟩ L) :=
  check_sound exInst exPrim exKinds exProgram exNodup ⟨exSyns, N12, R2, H0, AH0⟩ exCheck

end LemmaVerified.CheckerExample
