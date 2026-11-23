import LemmaVerified.CheckerOg

/-! Non-vacuity of proof 2 (`core/VERIFIED.md`): a program built through the translated
constructors that the translated checker accepts. It has one definition `d` with a
parameter `x : number`, a measure family owned by `d` whose one unit is dynamic (its scale
is the term `x`), and a result `r : measure` that is a literal in that unit sized by `d`'s
own instance. The checker is evaluated stage by stage (`exA`: binder lists; `exT`: the
term pass; `exC`: the member pass, the family's scale term among the members; `exP`,
`exSh`: no pass-through globals; `exH`: heights; `exRe`, `exPR`: the terms each context
reaches; `exK`: ranking, a pass per member, the third accepting the ranks `x` at 0, the
scale at 1, `r` at 2; `exPa`, `exO`, `exOD`: the origin pass, `x` of origin several and
`r` of origin `self`), `exCheck` composes the stages, `ex_sound` applies `check_sound`, and
`ex_origins` applies `check_origins`, from which `ex_root_owner` reads, by
`LemmaCore.origin_root`, that the value of `r` is owned by the root's own instance. A stage runs its loops (`run_loops`) on lemmas about the program's parts
(`exDef0`, `exPar0`, `exRes0`, `exFam0`, the terms `exTm0` and `exTm1`) and about the
steps it repeats, so no simplification unfolds the whole program. -/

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
  is_one _ := ok false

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

theorem usizeOf_three : usizeOf 3 = 3#usize :=
  (usize_eq_iff _ _).2 (by rw [usizeOf_val 3 (by scalar_tac)]; rfl)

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

/-- `eval_loops` without unfolding the program: the steps are lemmas about its parts. -/
macro "run_loops" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| repeat (first
    | (rw [loop]; simp (disch := first | (simp; scalar_tac) | simp | scalar_tac)
        [usize_add_eq, usizeOf_val, usizeOf_one, usizeOf_two, vec_push_eq, lift, next_lt, next_ge, deref_val,
        into_iter_bind, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, $ls,*])
    | (simp (disch := first | (simp; scalar_tac) | simp | scalar_tac)
        [usize_add_eq, usizeOf_val, usizeOf_one, usizeOf_two, vec_push_eq, lift, next_lt, next_ge, deref_val,
        into_iter_bind, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, $ls,*])))

theorem exA : check.binder_lists exProgram = ok (vecOf []) := by
  simp only [check.binder_lists, check.binder_lists_loop0, check.binder_lists_loop1]
  eval_loops [check.binder_lists_loop0.body, check.binder_lists_loop1.body, check.note_binder]

def exTm0 : program.Term Unit := .Param 0#usize 0#usize
def exTm1 : program.Term Unit := .MeasLit () 0#usize 0#usize .Frame none
def exSc : check.Scope := ⟨some 0#usize, vecOf []⟩
def exSy0 : check.Syn := ⟨0#usize, .Exact (.Scalar .Number)⟩
def exSy1 : check.Syn := ⟨0#usize, .Exact (.Measure 0#usize true)⟩

theorem exIx0 : exProgram.terms.index_usize 0#usize = ok exTm0 := by
  simp [alloc.vec.Vec.index_usize, exP_terms, exTerms, vecOf, exTm0]
theorem exIx1 : exProgram.terms.index_usize 1#usize = ok exTm1 := by
  simp [alloc.vec.Vec.index_usize, exP_terms, exTerms, vecOf, exTm1]

theorem exLenT : alloc.vec.Vec.len exProgram.terms = 2#usize := by
  apply (usize_eq_iff _ _).2; simp [exP_terms, exTerms, vecOf]

theorem exSc0 (s : Slice check.Scope) : check.scope_term exProgram exTm0 0#usize s = ok (.Ok exSc) := by
  simp [check.scope_term, exTm0, check.children, check.base_scope, into_iter_bind, scope_term_loop_nil, exSc, vecOf]

theorem exSc1 (s : Slice check.Scope) : check.scope_term exProgram exTm1 1#usize s = ok (.Ok exSc) := by
  simp only [check.scope_term, exTm1]
  eval_loops [check.children, check.kids_opt, check.base_scope, check.frame_owner, check.family_owner,
    scope_term_loop_nil, exSc]

theorem exTy0 (syns : Slice check.Syn) (lists : Slice (Option Usize)) :
    check.type_term exInst exProgram exTm0 0#usize syns lists = ok (.Ok exSy0) := by
  simp only [check.type_term, exTm0]
  eval_loops [check.param_decl, check.syn_of_ty, clone_ty, exSy0]

theorem exTy1 (syns : Slice check.Syn) (lists : Slice (Option Usize)) :
    check.type_term exInst exProgram exTm1 1#usize syns lists = ok (.Ok exSy1) := by
  simp only [check.type_term, exTm1]
  eval_loops [check.unit_of, check.family_of, check.require_number, program.ScalarKind.same,
    program.ScalarKind.code, check.is_loose_lit, check.owner_ok, check.is_none_term, check.measure_syn, exSy1]

theorem exT : check.check_loop exInst exProgram (vecOf []) (.Ok (alloc.vec.Vec.new _, alloc.vec.Vec.new _)) 0#usize =
    ok (exProgram.terms, exProgram.defs, exProgram.implicits, exProgram.binders, exProgram.names,
      exProgram.families, .Ok (exScopes, exSyns)) := by
  simp only [check.check_loop]
  run_loops [check.check_loop.body, exLenT, check.term_step, exIx0, exIx1, exSc0, exSc1, exTy0, exTy1]
  simp [exScopes, exSyns, vecOf, exSc, exSy0, exSy1]

theorem exE : (⟨exProgram.terms, exProgram.defs, exProgram.implicits, exProgram.binders,
    exProgram.names, exProgram.families⟩ : program.Program Unit) = exProgram := rfl

def exPar0 : program.ParamDecl := ⟨1#usize, .Scalar, numberT, none, vecOf [], none⟩
def exRes0 : program.ResultDecl := ⟨2#usize, measT, 1#usize⟩
def exDef0 : program.Def := ⟨0#usize, vecOf [exPar0], vecOf [exRes0], vecOf []⟩
def exFam0 : program.Family Unit := ⟨0#usize, vecOf [.Term 0#usize]⟩

theorem exIxD : exProgram.defs.index_usize 0#usize = ok exDef0 := by
  simp [alloc.vec.Vec.index_usize, exP_defs, exDefs, vecOf, exDef0, exPar0, exRes0]
theorem exIxP : exDef0.params.index_usize 0#usize = ok exPar0 := by
  simp [alloc.vec.Vec.index_usize, exDef0, vecOf]
theorem exIxR : exDef0.results.index_usize 0#usize = ok exRes0 := by
  simp [alloc.vec.Vec.index_usize, exDef0, vecOf]
theorem exIxF : exProgram.families.index_usize 0#usize = ok exFam0 := by
  simp [alloc.vec.Vec.index_usize, exP_fams, exFams, vecOf, exFam0]
theorem exFamO : exFam0.owner = 0#usize := rfl
theorem exIxU : exFam0.units.index_usize 0#usize = ok (.Term 0#usize) := by
  simp [alloc.vec.Vec.index_usize, exFam0, vecOf]
theorem exLenN : alloc.vec.Vec.len exProgram.names = 3#usize := by
  apply (usize_eq_iff _ _).2; simp [exP_names, vecOf]
theorem exLenD : alloc.vec.Vec.len exProgram.defs = 1#usize := by
  apply (usize_eq_iff _ _).2; simp [exP_defs, exDefs, vecOf]
theorem exLenF : alloc.vec.Vec.len exProgram.families = 1#usize := by
  apply (usize_eq_iff _ _).2; simp [exP_fams, exFams, vecOf]
theorem exLenU' : exFam0.units.val.length = 1 := by simp [exFam0, vecOf]
theorem exLenU : alloc.vec.Vec.len exFam0.units = 1#usize := by
  apply (usize_eq_iff _ _).2; simp [exFam0, vecOf]
theorem exLenR : alloc.vec.Vec.len exDef0.results = 1#usize := by
  apply (usize_eq_iff _ _).2; simp [exDef0, vecOf]
theorem exLenP : alloc.vec.Vec.len exDef0.params = 1#usize := by
  apply (usize_eq_iff _ _).2; simp [exDef0, vecOf]

/-- The result `r` and the scale: members of `d` of their declared types. -/
theorem exMT1 : check.member_term 1#usize (some 0#usize) (some measT) (alloc.vec.Vec.deref exScopes)
    (alloc.vec.Vec.deref exSyns) = ok none := by
  simp [check.member_term, check.member_scope, check.fits, check.base_eq, exS_val, exY_val, Slice.index_usize,
    measT, vecOf, alloc.vec.Vec.is_empty]
theorem exMT0 : check.member_term 0#usize (some 0#usize) (some numberTy) (alloc.vec.Vec.deref exScopes)
    (alloc.vec.Vec.deref exSyns) = ok none := by
  simp [check.member_term, check.member_scope, check.fits, check.base_eq, exS_val, exY_val, Slice.index_usize,
    numberTy, vecOf, alloc.vec.Vec.is_empty, program.ScalarKind.same, program.ScalarKind.code]

theorem exPar0n : exPar0.name = 1#usize := rfl
theorem exPar0k : exPar0.kind = .Scalar := rfl
theorem exPar0d : exPar0.default = none := rfl
theorem exPar0t : exPar0.ty = numberT := rfl
theorem exPar0o : exPar0.origin = none := rfl
theorem exPreds (d : Usize) (s : Slice check.Scope) (y : Slice check.Syn) :
    check.check_preds (alloc.vec.Vec.deref exPar0.preds) d s y = ok none := by
  simp only [check.check_preds, check.check_preds_loop]
  run_loops [check.check_preds_loop.body, exPar0, vecOf]

theorem exC1 : check.check_param exProgram 0#usize 0#usize (alloc.vec.Vec.deref exScopes)
    (alloc.vec.Vec.deref exSyns) = ok (.Ok ()) := by
  simp [check.check_param, exIxD, exIxP, exLenN, exPar0n, exPar0k, exPar0d, exPar0t, exPar0o, check.kind_ok,
    check.origin_reason, check.elem_measure_of, numberT, exPreds]

theorem exFK : check.family_known exProgram measT = ok true := by
  simp [check.family_known, check.elem_measure_of, measT, exLenF]

theorem exC2 : check.check_result exProgram 0#usize 0#usize (alloc.vec.Vec.deref exScopes)
    (alloc.vec.Vec.deref exSyns) = ok (.Ok ()) := by
  simp [check.check_result, exIxD, exIxR, exLenN, exRes0, exMT1, exFK]

theorem exC3 : check.check_def exProgram 0#usize (alloc.vec.Vec.deref exScopes) (alloc.vec.Vec.deref exSyns) =
    ok (.Ok ()) := by
  simp only [check.check_def, check.check_params, check.check_params_loop, check.check_results,
    check.check_results_loop, check.check_providers, check.check_providers_loop]
  run_loops [exC1, exC2, check.check_params_loop.body, check.check_results_loop.body,
    check.check_providers_loop.body, exIxD, exLenP, exLenR, exDef0, vecOf]

theorem exCF : check.check_families exInst exProgram (alloc.vec.Vec.deref exScopes) (alloc.vec.Vec.deref exSyns) =
    ok (.Ok ()) := by
  simp only [check.check_families, check.check_families_loop]
  run_loops [check.check_families_loop.body, exLenF, check.check_family, exIxF, exLenD,
    check.check_family_loop, check.check_family_loop.body, exE, exFamO, exLenU, exLenU', check.check_scale, exIxU, check.scale_reason,
    exMT0]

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

theorem exD1 : check.zero_ranks exProgram = ok R0 := by
  simp only [check.zero_ranks, check.zero_ranks_loop0, check.zero_ranks_loop1]
  eval_loops [check.zero_ranks_loop0.body, check.zero_ranks_loop1.body, check.zeros, alloc.vec.from_elem,
    list_clone_eq clone_usize_lawful]
  rfl

theorem exP : check.passes_of exProgram = ok (vecOf []) := by
  simp only [check.passes_of, check.passes_of_loop]
  eval_loops [check.passes_of_loop.body]

theorem exLenT' : exProgram.terms.val.length = 2 := by simp [exP_terms, exTerms, vecOf]
theorem exLenD' : exProgram.defs.val.length = 1 := by simp [exP_defs, exDefs, vecOf]
theorem exLenF' : exProgram.families.val.length = 1 := by simp [exP_fams, exFams, vecOf]

theorem exBS (bs : alloc.vec.Vec (Usize × Usize)) (hb : bs.val = []) (passes : Slice (Option Usize)) (t : Usize) :
    check.binding_shape exProgram (alloc.vec.Vec.deref bs) passes t = ok (.Ok ()) := by
  simp only [check.binding_shape, check.binding_shape_loop]
  run_loops [check.binding_shape_loop.body, hb]

theorem exTS0 (passes : Slice (Option Usize)) : check.term_shape exProgram 0#usize passes = ok (.Ok ()) := by
  simp [check.term_shape, exIx0, exTm0]
theorem exTS1 (passes : Slice (Option Usize)) : check.term_shape exProgram 1#usize passes = ok (.Ok ()) := by
  simp [check.term_shape, exIx1, exTm1]

theorem exSh : check.shapes exProgram (alloc.vec.Vec.deref (vecOf [])) = ok (.Ok ()) := by
  simp only [check.shapes, check.shapes_loop0, check.shapes_loop1]
  run_loops [check.shapes_loop0.body, check.shapes_loop1.body, exLenD, exIxD, exBS exDef0.providers rfl, exE,
    exLenT', exTS0, exTS1]

theorem exKids0 (t : Usize) : check.children exTm0 t = ok (.Ok (alloc.vec.Vec.new _)) := by
  simp [check.children, exTm0]
theorem exKids1 (t : Usize) : check.children exTm1 t = ok (.Ok (alloc.vec.Vec.new _)) := by
  simp [check.children, exTm1, check.kids_opt]
theorem exAHK (acc : Usize) (ah : Slice Usize) :
    check.aheight_kids acc (alloc.vec.Vec.deref (alloc.vec.Vec.new _)) ah = ok acc := by
  simp only [check.aheight_kids, check.aheight_kids_loop]
  run_loops [check.aheight_kids_loop.body]
theorem exAH0 (ah h : Slice Usize) : check.aheight_term exTm0 0#usize ah h = ok (.Ok 0#usize) := by
  simp only [check.aheight_term, exKids0, bind_ok, branch_ok]
  simp [exAHK, exTm0]
theorem exAH1 (ah h : Slice Usize) : check.aheight_term exTm1 1#usize ah h = ok (.Ok 0#usize) := by
  simp only [check.aheight_term, exKids1, bind_ok, branch_ok]
  simp [exAHK, exTm1]

theorem exAh : check.aheights_of exProgram (alloc.vec.Vec.deref H0) = ok (.Ok AH0) := by
  simp only [check.aheights_of, check.aheights_of_loop]
  run_loops [check.aheights_of_loop.body, exLenT, check.aheight_step, exIx0, exIx1, exAH0, exAH1]
  simp [AH0, vecOf]

/-- Lifting the heights `H0` by a need of 0 changes nothing. -/
theorem exLift0 (st : check.Lift) (hs : st = ⟨H0, none⟩) :
    check.lift_height st 0#usize 0#usize (alloc.vec.Vec.deref H0) = ok st := by
  subst hs
  simp [check.lift_height, H0, vecOf, check.larger, vec_index_mut_usize, alloc.vec.Vec.index_usize, Slice.index_usize]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp

theorem exAHv (i : Usize) (hi : i.val < 2) : (alloc.vec.Vec.deref AH0).index_usize i = ok 0#usize := by
  have : i.val = 0 ∨ i.val = 1 := by omega
  rcases this with h | h <;> simp [Slice.index_usize, AH0, vecOf, h]

theorem exDef0p : exDef0.params = vecOf [exPar0] := rfl
theorem exDef0r : exDef0.results = vecOf [exRes0] := rfl
theorem exDef0v : exDef0.providers = vecOf [] := rfl
theorem exFam0u : exFam0.units = vecOf [.Term 0#usize] := rfl
theorem exRes0b : exRes0.body = 1#usize := rfl

theorem exLP : check.lift_params ⟨H0, none⟩ 0#usize (alloc.vec.Vec.deref exDef0.params) (alloc.vec.Vec.deref AH0)
    (alloc.vec.Vec.deref H0) = ok ⟨H0, none⟩ := by
  simp only [check.lift_params, check.lift_params_loop, exDef0p]
  run_loops [check.lift_params_loop.body, exPar0d, exPar0o, check.lift_preds, check.lift_preds_loop,
    check.lift_preds_loop.body, exPar0, vecOf]

theorem exLR : check.lift_results ⟨H0, none⟩ 0#usize (alloc.vec.Vec.deref exDef0.results) (alloc.vec.Vec.deref AH0)
    (alloc.vec.Vec.deref H0) = ok ⟨H0, none⟩ := by
  simp only [check.lift_results, check.lift_results_loop, exDef0r]
  run_loops [check.lift_results_loop.body, exRes0b, exAHv, exLift0, vecOf]

theorem exLV : check.lift_providers ⟨H0, none⟩ 0#usize (alloc.vec.Vec.deref exDef0.providers)
    (alloc.vec.Vec.deref AH0) (alloc.vec.Vec.deref H0) = ok ⟨H0, none⟩ := by
  simp only [check.lift_providers, check.lift_providers_loop, exDef0v]
  run_loops [check.lift_providers_loop.body, vecOf]

theorem exLS : check.lift_scales ⟨H0, none⟩ 0#usize (alloc.vec.Vec.deref exFam0.units) (alloc.vec.Vec.deref AH0)
    (alloc.vec.Vec.deref H0) = ok ⟨H0, none⟩ := by
  simp only [check.lift_scales, check.lift_scales_loop, exFam0u]
  run_loops [check.lift_scales_loop.body, exAHv, exLift0, vecOf]

theorem exZ : check.zeros (alloc.vec.Vec.len exProgram.defs) = ok H0 := by
  simp only [check.zeros, alloc.vec.from_elem]
  eval_loops [H0, list_clone_eq clone_usize_lawful]

theorem exLift : check.lift_all exProgram (alloc.vec.Vec.deref AH0) (alloc.vec.Vec.deref H0) = ok ⟨H0, none⟩ := by
  simp only [check.lift_all, check.lift_all_loop0, check.lift_all_loop1, exZ, bind_ok]
  run_loops [check.lift_all_loop0.body, check.lift_all_loop1.body, exLenD, exLenF, exIxD, exIxF, exFamO, exLP,
    exLR, exLV, exLS]

theorem exHs : check.height_step (.Trying H0) exProgram = ok (.Done (.Ok (AH0, H0))) := by
  simp only [check.height_step, exAh, bind_ok, exLift]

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

theorem exDefsV : exProgram.defs.val = [exDef0] := by
  simp [exP_defs, exDefs, vecOf, exDef0, exPar0, exRes0]
theorem exFamsV : exProgram.families.val = [exFam0] := by
  simp [exP_fams, exFams, vecOf, exFam0]
theorem exTermsV : exProgram.terms.val = [exTm0, exTm1] := by
  simp [exP_terms, exTerms, vecOf, exTm0, exTm1]
theorem exImpV : exProgram.implicits.val = [] := by
  simp [exP_implicits, vecOf]

theorem exMP (r : alloc.vec.Vec Bool) : check.mark_params r (alloc.vec.Vec.deref exDef0.params) = ok r := by
  simp only [check.mark_params, check.mark_params_loop, exDef0p]
  run_loops [check.mark_params_loop.body, exPar0d, exPar0o, check.mark_preds, check.mark_preds_loop,
    check.mark_preds_loop.body, exPar0, vecOf]

theorem exMR : check.mark_results (vecOf [false, false]) (alloc.vec.Vec.deref exDef0.results) =
    ok (vecOf [false, true]) := by
  simp only [check.mark_results, check.mark_results_loop, exDef0r]
  run_loops [check.mark_results_loop.body, exRes0b, check.mark, vec_index_mut_usize, vecOf]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp

theorem exMS : check.mark_scales (vecOf [false, true]) (alloc.vec.Vec.deref exFam0.units) =
    ok (vecOf [true, true]) := by
  simp only [check.mark_scales, check.mark_scales_loop, exFam0u]
  run_loops [check.mark_scales_loop.body, check.mark, vec_index_mut_usize, vecOf]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp

theorem exMB (r : alloc.vec.Vec Bool) (bs : alloc.vec.Vec (Usize × Usize)) (hb : bs.val = [])
    (passes : Slice (Option Usize)) (c : Option Usize) :
    check.mark_bindings r (alloc.vec.Vec.deref bs) passes c = ok r := by
  simp only [check.mark_bindings, check.mark_bindings_loop]
  run_loops [check.mark_bindings_loop.body, hb]

theorem exFalse2 : alloc.vec.from_elem core.clone.CloneBool false (alloc.vec.Vec.len exProgram.terms) =
    ok (vecOf [false, false]) := by
  simp only [alloc.vec.from_elem]
  eval_loops [list_clone_eq (show LawfulClone core.clone.CloneBool from fun _ => rfl)]

theorem exRoots : check.roots_of exProgram (alloc.vec.Vec.deref (vecOf [])) none = ok (vecOf [true, true]) := by
  simp only [check.roots_of, check.roots_of_loop0, check.roots_of_loop1, check.roots_of_loop2, check.roots_of_loop3,
    exFalse2, bind_ok]
  run_loops [check.roots_of_loop0.body, check.roots_of_loop1.body, check.roots_of_loop2.body,
    check.roots_of_loop3.body, check.same_ctx, exMP, exMR, exMS, exMB _ exDef0.providers rfl,
    next_lt (alloc.vec.Vec.deref exProgram.defs) 0 (by simp [exLenD']),
    next_ge (alloc.vec.Vec.deref exProgram.defs) 1 (by simp [exLenD']),
    next_ge (alloc.vec.Vec.deref exProgram.implicits) 0 (by simp [exImpV]),
    next_lt (alloc.vec.Vec.deref exProgram.families) 0 (by simp [exLenF']),
    next_ge (alloc.vec.Vec.deref exProgram.families) 1 (by simp [exLenF']),
    next_lt (alloc.vec.Vec.deref exProgram.terms) 0 (by simp [exLenT']),
    next_lt (alloc.vec.Vec.deref exProgram.terms) 1 (by simp [exLenT']),
    next_ge (alloc.vec.Vec.deref exProgram.terms) 2 (by simp [exLenT']), exDefsV, exFamsV, exTermsV, exTm0, exTm1]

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

theorem exPR : check.pass_reaches exProgram (alloc.vec.Vec.deref (vecOf [])) = ok (.Ok (vecOf [])) := by
  simp only [check.pass_reaches, check.pass_reaches_loop]
  eval_loops [check.pass_reaches_loop.body]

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

theorem exIx0' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Term Unit)) exProgram.terms
    0#usize = ok exTm0 := by simp [exIx0]
theorem exIx1' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Term Unit)) exProgram.terms
    1#usize = ok exTm1 := by simp [exIx1]

theorem exNT0 (R : check.Ranks) (hp : R.params = vecOf [vecOf [0#usize]]) (needs strict : Slice Usize) :
    check.need_term exProgram exF none 0#usize needs strict R = ok (.Ok 1#usize) := by
  have h0 : (0#usize) ≠ core.num.Usize.MAX := by scalar_tac
  have h1 : (0#usize) + 1#usize = ok 1#usize := by
    rw [usize_add_eq _ _ (by scalar_tac)]; congr 1; simpa using usizeOf_one
  simp only [check.need_term, exIx0', bind_ok, exTm0]
  simp [hp, check.succ, alloc.vec.Vec.index_usize, vecOf, h0, h1]

theorem exNT1 (R : check.Ranks) (k : Usize) (hk : k.val < 2) (hs : R.scales = vecOf [vecOf [k]])
    (needs strict : Slice Usize) :
    check.need_term exProgram exF none 1#usize needs strict R = ok (.Ok (usizeOf (k.val + 1))) := by
  have hm : k ≠ core.num.Usize.MAX := by intro h; rw [h] at hk; simp at hk; scalar_tac
  have hF : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Family Unit)) exProgram.families
      0#usize = ok exFam0 := by simp [exIxF]
  have hU : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Scale Unit)) exFam0.units
      0#usize = ok (.Term 0#usize) := by simp [exIxU]
  simp only [check.need_term, exIx1', bind_ok, exTm1, check.scale_need, hF, check.dynamic_unit, hU,
    check.is_term_scale]
  simp [hs, check.succ, hm, check.opt_need, check.larger, alloc.vec.Vec.index_usize, vecOf, usize_add_eq,
    show k.val + 1 ≤ Usize.max by scalar_tac]

theorem exD2a (R : check.Ranks) (hp : R.params = vecOf [vecOf [0#usize]]) (hs : R.scales = vecOf [vecOf [0#usize]])
    (strict : Slice Usize) : check.needs_of exProgram exF none strict R = ok (.Ok N11) := by
  simp only [check.needs_of, check.needs_of_loop]
  run_loops [check.needs_of_loop.body, exLenT, check.need_step, exNT0 R hp, exNT1 R 0#usize (by simp) hs]
  simp [N11, vecOf]

theorem exD2b (R : check.Ranks) (hp : R.params = vecOf [vecOf [0#usize]]) (hs : R.scales = vecOf [vecOf [1#usize]])
    (strict : Slice Usize) : check.needs_of exProgram exF none strict R = ok (.Ok N12) := by
  simp only [check.needs_of, check.needs_of_loop]
  run_loops [check.needs_of_loop.body, exLenT, check.need_step, exNT0 R hp, exNT1 R 1#usize (by simp) hs]
  simp [N12, vecOf]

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

theorem exLenP' : exDef0.params.val.length = 1 := by simp [exDef0, vecOf]
theorem exLenR' : exDef0.results.val.length = 1 := by simp [exDef0, vecOf]

theorem exRPr (st : check.Raise) (d i : Usize) (needs : Slice Usize) (R : check.Ranks) :
    check.raise_preds st d i (alloc.vec.Vec.deref exPar0.preds) needs R = ok st := by
  simp only [check.raise_preds, check.raise_preds_loop]
  run_loops [check.raise_preds_loop.body, exPar0, vecOf]

theorem exRM (st : check.Raise) (R : check.Ranks) : check.raise_measure st exProgram 0#usize 0#usize R = ok st := by
  simp [check.raise_measure, exIxD, exIxP, exPar0t, check.measure_of, numberT]

theorem exRP (st : check.Raise) (R : check.Ranks) (needs : Slice Usize) :
    check.raise_params st exProgram 0#usize needs R = ok st := by
  simp only [check.raise_params, check.raise_params_loop]
  run_loops [check.raise_params_loop.body, exIxD, exLenP, exLenP', exIxP, exPar0d, exPar0o, exRPr, exRM]

theorem exRB (st : check.Raise) (R : check.Ranks) (bs : Slice (Usize × Usize)) (h : bs.val = [])
    (passes : Slice (Option Usize)) (needs : Slice Usize) (pn : Slice (alloc.vec.Vec Usize)) :
    check.raise_bindings st bs passes needs pn R = ok st := by
  simp only [check.raise_bindings, check.raise_bindings_loop]
  run_loops [h, check.raise_bindings_loop.body]

theorem exRBd (st : check.Raise) (R : check.Ranks) (passes : Slice (Option Usize)) (needs : Slice Usize)
    (pn : Slice (alloc.vec.Vec Usize)) :
    check.raise_bindings st (alloc.vec.Vec.deref exDef0.providers) passes needs pn R = ok st :=
  exRB st R _ (by simp [exDef0v, vecOf]) passes needs pn

theorem exN11i0 : (alloc.vec.Vec.deref N11).index_usize 0#usize = ok 1#usize := by
  simp [Slice.index_usize, N11, vecOf]
theorem exN11i1 : (alloc.vec.Vec.deref N11).index_usize 1#usize = ok 1#usize := by
  simp [Slice.index_usize, N11, vecOf]
theorem exN12i0 : (alloc.vec.Vec.deref N12).index_usize 0#usize = ok 1#usize := by
  simp [Slice.index_usize, N12, vecOf]
theorem exN12i1 : (alloc.vec.Vec.deref N12).index_usize 1#usize = ok 2#usize := by
  simp [Slice.index_usize, N12, vecOf]

/-- The ranks after a result's or a scale's raise: the vectors are set in place. -/
macro "eval_raise" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp [check.note, check.larger, vec_index_mut_usize, alloc.vec.Vec.index_usize, vecOf, $ls,*]
    <;> apply (alloc.vec.Vec.eq_iff _ _).2
    <;> simp only [set_val, alloc.vec.Vec.from_val]
    <;> simp only [usize_zero_val, List.set_cons_zero, List.cons.injEq, and_true]
    <;> apply (alloc.vec.Vec.eq_iff _ _).2
    <;> simp))

theorem exRR1a : check.raise_result ⟨R0, none⟩ 0#usize 0#usize 1#usize R0 = ok ⟨RA, some (.Result 0#usize 0#usize)⟩ := by
  eval_raise [check.raise_result, R0, RA]

theorem exRR1b (R : check.Ranks) (hR : R.results = vecOf [vecOf [1#usize]]) :
    check.raise_result ⟨R0, none⟩ 0#usize 0#usize 2#usize R = ok ⟨RB, some (.Result 0#usize 0#usize)⟩ := by
  eval_raise [check.raise_result, hR, R0, RB]

theorem exRR1c : check.raise_result ⟨R0, none⟩ 0#usize 0#usize 2#usize R2 = ok ⟨RB, none⟩ := by
  eval_raise [check.raise_result, R0, RB, R2]

theorem exRRa : check.raise_results ⟨R0, none⟩ exProgram 0#usize (alloc.vec.Vec.deref N11) R0 =
    ok ⟨RA, some (.Result 0#usize 0#usize)⟩ := by
  simp only [check.raise_results, check.raise_results_loop]
  run_loops [check.raise_results_loop.body, exIxD, exLenR, exLenR', exIxR, exRes0b, exN11i1, exRR1a]

theorem exRRb (R : check.Ranks) (hR : R.results = vecOf [vecOf [1#usize]]) :
    check.raise_results ⟨R0, none⟩ exProgram 0#usize (alloc.vec.Vec.deref N12) R =
    ok ⟨RB, some (.Result 0#usize 0#usize)⟩ := by
  simp only [check.raise_results, check.raise_results_loop]
  run_loops [check.raise_results_loop.body, exIxD, exLenR, exLenR', exIxR, exRes0b, exN12i1, exRR1b R hR]

theorem exRRc : check.raise_results ⟨R0, none⟩ exProgram 0#usize (alloc.vec.Vec.deref N12) R2 =
    ok ⟨RB, none⟩ := by
  simp only [check.raise_results, check.raise_results_loop]
  run_loops [check.raise_results_loop.body, exIxD, exLenR, exLenR', exIxR, exRes0b, exN12i1, exRR1c]

theorem exL0a : check.raise_all_loop0 exProgram R0 (alloc.vec.Vec.deref exF.passes) (alloc.vec.Vec.deref B11.needs)
    (alloc.vec.Vec.deref B11.pass_needs) ⟨R0, none⟩ 0#usize =
    ok (exProgram.terms, exProgram.defs, exProgram.implicits, exProgram.binders, exProgram.names,
      exProgram.families, ⟨RA, some (.Result 0#usize 0#usize)⟩) := by
  simp only [check.raise_all_loop0, B11]
  run_loops [check.raise_all_loop0.body, exLenD, exIxD, exRP, exRRa, exRBd]

theorem exL0b : check.raise_all_loop0 exProgram R1 (alloc.vec.Vec.deref exF.passes) (alloc.vec.Vec.deref B12.needs)
    (alloc.vec.Vec.deref B12.pass_needs) ⟨R0, none⟩ 0#usize =
    ok (exProgram.terms, exProgram.defs, exProgram.implicits, exProgram.binders, exProgram.names,
      exProgram.families, ⟨RB, some (.Result 0#usize 0#usize)⟩) := by
  simp only [check.raise_all_loop0, B12]
  run_loops [check.raise_all_loop0.body, exLenD, exIxD, exRP, exRRb R1 rfl, exRBd]

theorem exL0c : check.raise_all_loop0 exProgram R2 (alloc.vec.Vec.deref exF.passes) (alloc.vec.Vec.deref B12.needs)
    (alloc.vec.Vec.deref B12.pass_needs) ⟨R0, none⟩ 0#usize =
    ok (exProgram.terms, exProgram.defs, exProgram.implicits, exProgram.binders, exProgram.names,
      exProgram.families, ⟨RB, none⟩) := by
  simp only [check.raise_all_loop0, B12]
  run_loops [check.raise_all_loop0.body, exLenD, exIxD, exRP, exRRc, exRBd]

theorem exRSa : check.raise_scale ⟨RA, some (.Result 0#usize 0#usize)⟩ 0#usize 0#usize 1#usize R0 =
    ok ⟨R1, some (.Result 0#usize 0#usize)⟩ := by
  eval_raise [check.raise_scale, R0, RA, R1]

theorem exRSb : check.raise_scale ⟨RB, some (.Result 0#usize 0#usize)⟩ 0#usize 0#usize 1#usize R1 =
    ok ⟨R2, some (.Result 0#usize 0#usize)⟩ := by
  eval_raise [check.raise_scale, R1, RB, R2]

theorem exRSc : check.raise_scale ⟨RB, none⟩ 0#usize 0#usize 1#usize R2 = ok ⟨R2, none⟩ := by
  eval_raise [check.raise_scale, RB, R2]

theorem exL1a : check.raise_all_loop1 exProgram.terms exProgram.defs exProgram.implicits exProgram.binders
    exProgram.names exProgram.families R0 (alloc.vec.Vec.deref B11.needs) ⟨RA, some (.Result 0#usize 0#usize)⟩
    0#usize = ok ⟨R1, some (.Result 0#usize 0#usize)⟩ := by
  simp only [check.raise_all_loop1, B11]
  run_loops [check.raise_all_loop1.body, exLenF, exE, check.raise_family, check.raise_family_loop,
    check.raise_family_loop.body, exIxF, exLenU, exLenU', exIxU, check.raise_unit, exN11i0, exRSa]

theorem exL1b : check.raise_all_loop1 exProgram.terms exProgram.defs exProgram.implicits exProgram.binders
    exProgram.names exProgram.families R1 (alloc.vec.Vec.deref B12.needs) ⟨RB, some (.Result 0#usize 0#usize)⟩
    0#usize = ok ⟨R2, some (.Result 0#usize 0#usize)⟩ := by
  simp only [check.raise_all_loop1, B12]
  run_loops [check.raise_all_loop1.body, exLenF, exE, check.raise_family, check.raise_family_loop,
    check.raise_family_loop.body, exIxF, exLenU, exLenU', exIxU, check.raise_unit, exN12i0, exRSb]

theorem exL1c : check.raise_all_loop1 exProgram.terms exProgram.defs exProgram.implicits exProgram.binders
    exProgram.names exProgram.families R2 (alloc.vec.Vec.deref B12.needs) ⟨RB, none⟩
    0#usize = ok ⟨R2, none⟩ := by
  simp only [check.raise_all_loop1, B12]
  run_loops [check.raise_all_loop1.body, exLenF, exE, check.raise_family, check.raise_family_loop,
    check.raise_family_loop.body, exIxF, exLenU, exLenU', exIxU, check.raise_unit, exN12i0, exRSc]

theorem exLenI : alloc.vec.Vec.len exProgram.implicits = 0#usize := by
  apply (usize_eq_iff _ _).2; simp [exP_implicits, vecOf]

theorem exL2 (st : check.Raise) (R : check.Ranks) (needs : Slice Usize) :
    check.raise_all_loop2 exProgram.implicits R needs st 0#usize = ok st := by
  simp only [check.raise_all_loop2]
  run_loops [check.raise_all_loop2.body, exLenI]

theorem exL3 (st : check.Raise) (R : check.Ranks) (B : check.Bounds) (needs : Slice Usize) :
    check.raise_all_loop3 exProgram.terms exProgram.defs exProgram.implicits exProgram.binders exProgram.names
      exProgram.families B.needs B.pass_needs R (alloc.vec.Vec.deref exF.passes) exF.reaches needs
      (alloc.vec.Vec.deref B.pass_needs) st 0#usize = ok st := by
  simp only [check.raise_all_loop3]
  run_loops [check.raise_all_loop3.body, exLenT, exLenT', exIx0, exIx1, exTm0, exTm1]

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

theorem exK3 : check.rank_step (.Trying R2) exProgram exF = ok (.Done (.Ok (B12, R2))) := by
  rw [check.rank_step]
  simp only [exB2, bind_ok, exD3c]

theorem add_or_max_small (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    check.add_or_max a b = ok (usizeOf (a.val + b.val)) := by
  unfold check.add_or_max
  rw [usize_sub_eq core.num.Usize.MAX b (by scalar_tac)]
  simp only [bind_ok]
  have : a ≤ usizeOf (core.num.Usize.MAX.val - b.val) := by
    show a.val ≤ (usizeOf _).val
    rw [usizeOf_val _ (by scalar_tac)]; scalar_tac
  simp only [this, ↓reduceIte]
  exact usize_add_eq a b h

theorem exMC : check.member_count exProgram = ok 3#usize := by
  simp only [check.member_count, check.member_count_loop0, check.member_count_loop1]
  run_loops [check.member_count_loop0.body, check.member_count_loop1.body, exLenI, exLenP', exLenR', exLenU',
    next_lt (alloc.vec.Vec.deref exProgram.defs) 0 (by simp [exLenD']),
    next_ge (alloc.vec.Vec.deref exProgram.defs) 1 (by simp [exLenD']),
    next_lt (alloc.vec.Vec.deref exProgram.families) 0 (by simp [exLenF']),
    next_ge (alloc.vec.Vec.deref exProgram.families) 1 (by simp [exLenF']), exDefsV, exFamsV,
    add_or_max_small, usizeOf_three]

theorem exKl : check.rank_loop exProgram exF (.Trying R0) 3#usize 0#usize = ok (.Done (.Ok (B12, R2))) := by
  simp only [check.rank_loop]
  eval_loops [check.rank_loop.body, exK1, exK2, exK3]

theorem exK : check.rank exProgram exF = ok (.Ok (B12, R2)) := by
  rw [check.rank, exD1, bind_ok, exMC, bind_ok, exKl]
  simp only [bind_ok]

theorem push_checked_small {X : Type} (v : alloc.vec.Vec X) (x : X) (t : Usize) (h : v.val.length < Usize.max) :
    check.push_checked v x t = ok (.Ok (alloc.vec.Vec.from (v.val ++ [x]) (by simp; omega))) := by
  unfold check.push_checked
  have hne : ¬ (alloc.vec.Vec.len v = core.num.Usize.MAX) := by
    intro he
    have := congrArg UScalar.val he
    simp [core.num.Usize.MAX] at this
    scalar_tac
  simp only [hne, ↓reduceIte, vec_push_eq _ _ h, bind_ok]

def exPath0 : check.Path := ⟨0#usize, .ParamOf 0#usize 0#usize, vecOf []⟩
def exPath1 : check.Path := ⟨1#usize, .Other, vecOf []⟩
def PA : alloc.vec.Vec check.Path := vecOf [exPath0, exPath1]
def OR : alloc.vec.Vec check.Origin := vecOf [.Several, .One .Frame]

theorem exPa : check.paths_of exProgram = ok (.Ok PA) := by
  simp only [check.paths_of, check.paths_of_loop]
  run_loops [check.paths_of_loop.body, exLenT, check.path_step, exIx0, exIx1, check.path_of, check.root_of,
    exTm0, exTm1, push_checked_small]
  simp [PA, vecOf, exPath0, exPath1]

theorem exOT0 (syns : Slice check.Syn) (lists : Slice (Option Usize)) (paths : Slice check.Path)
    (origs : Slice check.Origin) :
    check.origin_term exProgram exTm0 0#usize syns lists paths origs = ok (.Ok .Several) := by
  simp [check.origin_term, exTm0, check.param_origin, exIxD, exIxP, check.decl_origin, exPar0t, numberT]

theorem exOT1 (syns : Slice check.Syn) (lists : Slice (Option Usize)) (paths : Slice check.Path)
    (origs : Slice check.Origin) :
    check.origin_term exProgram exTm1 1#usize syns lists paths origs = ok (.Ok (.One .Frame)) := by
  simp [check.origin_term, exTm1, check.lit_origin, check.owner_origin]

theorem exCO0 (lists : Slice (Option Usize)) (paths : Slice check.Path) (origs : Slice check.Origin) :
    check.checked_origin exProgram 0#usize (alloc.vec.Vec.deref exSyns) lists paths origs = ok (.Ok .Several) := by
  simp [check.checked_origin, exIx0, exOT0, check.several_ok, check.is_several, check.is_owned_several,
    check.syn_elem_family, exY_val, Slice.index_usize]

theorem exCO1 (lists : Slice (Option Usize)) (paths : Slice check.Path) (origs : Slice check.Origin) :
    check.checked_origin exProgram 1#usize (alloc.vec.Vec.deref exSyns) lists paths origs =
      ok (.Ok (.One .Frame)) := by
  simp [check.checked_origin, exIx1, exOT1, check.several_ok, check.is_several, check.is_owned_several, exY_val,
    Slice.index_usize]

def OR0 : alloc.vec.Vec check.Origin := vecOf [.Any, .Any]
def OR1 : alloc.vec.Vec check.Origin := vecOf [.Several, .Any]

theorem exSet0 : check.settle ⟨OR0, none, none⟩ .Several 0#usize = ok ⟨OR1, some 0#usize, none⟩ := by
  unfold check.settle
  rw [vec_index _ _ (by simp [OR0, vecOf]), vec_index_mut _ _ (by simp [OR0, vecOf])]
  simp only [same_origin_eq, bind_ok]
  have h : alloc.vec.Vec.set OR0 0#usize .Several = OR1 := by
    apply (alloc.vec.Vec.eq_iff _ _).2
    simp [OR0, OR1, vecOf]
  have hv : OR0.val[0] = .Any := by simp [OR0, vecOf]
  simp [hv, sameB, h]

theorem exSet1 : check.settle ⟨OR1, some 0#usize, none⟩ (.One .Frame) 1#usize = ok ⟨OR, some 0#usize, none⟩ := by
  unfold check.settle
  rw [vec_index _ _ (by simp [OR1, vecOf]), vec_index_mut _ _ (by simp [OR1, vecOf])]
  simp only [same_origin_eq, bind_ok]
  have h : alloc.vec.Vec.set OR1 1#usize (.One .Frame) = OR := by
    apply (alloc.vec.Vec.eq_iff _ _).2
    simp [OR1, OR, vecOf]
  have hv : OR1.val[1] = .Any := by simp [OR1, vecOf]
  simp [hv, sameB, h]

theorem exKeep0 : check.settle ⟨OR, none, none⟩ .Several 0#usize = ok ⟨OR, none, none⟩ := by
  unfold check.settle
  rw [vec_index _ _ (by simp [OR, vecOf])]
  simp [same_origin_eq, OR, vecOf, sameB]

theorem exKeep1 : check.settle ⟨OR, none, none⟩ (.One .Frame) 1#usize = ok ⟨OR, none, none⟩ := by
  unfold check.settle
  rw [vec_index _ _ (by simp [OR, vecOf])]
  simp [same_origin_eq, OR, vecOf, sameB, sameSizerB]

/-- The first pass, from every term of every origin: both origins change. -/
theorem exPass1 (lists : Slice (Option Usize)) (paths : Slice check.Path) :
    check.origin_pass exProgram (alloc.vec.Vec.deref exSyns) lists paths OR0 =
      ok ⟨OR, some 0#usize, none⟩ := by
  simp only [check.origin_pass, check.origin_pass_loop]
  run_loops [check.origin_pass_loop.body, exLenT, check.origin_step, exCO0, exCO1, exSet0, exSet1]

/-- The second pass changes nothing: the origins are a fixed point. -/
theorem exPass2 (lists : Slice (Option Usize)) (paths : Slice check.Path) :
    check.origin_pass exProgram (alloc.vec.Vec.deref exSyns) lists paths OR = ok ⟨OR, none, none⟩ := by
  simp only [check.origin_pass, check.origin_pass_loop]
  run_loops [check.origin_pass_loop.body, exLenT, check.origin_step, exCO0, exCO1, exKeep0, exKeep1]

theorem exAny : alloc.vec.from_elem check.Origin.Insts.CoreCloneClone check.Origin.Any 2#usize = ok OR0 := by
  have hc : LawfulClone check.Origin.Insts.CoreCloneClone := fun o => clone_origin o
  unfold alloc.vec.from_elem
  simp [list_clone_eq hc]
  apply (alloc.vec.Vec.eq_iff _ _).2
  simp [OR0, vecOf]

theorem exO : check.origins_of exProgram (alloc.vec.Vec.deref exSyns) (alloc.vec.Vec.deref (vecOf []))
    (alloc.vec.Vec.deref PA) = ok (.Ok OR) := by
  simp only [check.origins_of, exLenT, exAny, bind_ok, exPass1, exPass2]
  unfold check.origins_of_loop
  rw [loop]
  simp [check.origins_of_loop.body, check.again, exLenT]

theorem exOP : check.origin_params exProgram 0#usize (alloc.vec.Vec.deref PA) (alloc.vec.Vec.deref OR) =
    ok (.Ok ()) := by
  simp only [check.origin_params, check.origin_params_loop]
  run_loops [check.origin_params_loop.body, exIxD, exLenP, exLenP', check.origin_param, exIxP, exPar0o, exPar0d]

theorem exLenV : alloc.vec.Vec.len exDef0.providers = 0#usize := by
  apply (usize_eq_iff _ _).2; simp [exDef0, vecOf]
theorem exLenV' : exDef0.providers.val.length = 0 := by simp [exDef0, vecOf]

theorem exOPr : check.origin_providers exProgram 0#usize (alloc.vec.Vec.deref OR) = ok (.Ok ()) := by
  simp only [check.origin_providers, check.origin_providers_loop]
  run_loops [check.origin_providers_loop.body, exIxD, exLenV, exLenV']

theorem exR0ty : exRes0.ty.base = .Measure 0#usize true := rfl
theorem exR0body : exRes0.body = 1#usize := rfl
theorem exORi : Slice.index_usize (alloc.vec.Vec.deref OR) 1#usize = ok (.One .Frame) := by
  simp [Slice.index_usize, OR, vecOf]

theorem exORs : check.origin_results exProgram 0#usize (alloc.vec.Vec.deref OR) = ok (.Ok ()) := by
  simp only [check.origin_results, check.origin_results_loop]
  run_loops [check.origin_results_loop.body, exIxD, exLenR, exLenR', check.origin_result, exIxR, exR0ty,
    exR0body, exORi, check.outside, check.is_owned_several]

theorem exOD : check.origin_defs exProgram (alloc.vec.Vec.deref PA) (alloc.vec.Vec.deref OR) = ok (.Ok ()) := by
  simp only [check.origin_defs, check.origin_defs_loop]
  run_loops [check.origin_defs_loop.body, exLenD, check.origin_def, exOP, exORs, exOPr]

theorem exOG : check.origin_globals exProgram (alloc.vec.Vec.deref OR) = ok (.Ok ()) := by
  simp only [check.origin_globals, check.origin_globals_loop]
  run_loops [check.origin_globals_loop.body, exLenI]

theorem exCheck : check.check exInst exProgram = ok (.Ok ⟨exSyns, N12, R2, H0, AH0, PA, OR⟩) := by
  rw [check.check, exA, bind_ok, exT]
  simp only [bind_ok]
  simp [exE, exC, exPa, exO, exOD, exOG, exP, exSh, exH, exRe, exPR, exI]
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
  ⟨⟨fun _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩, fun _ _ _ => rfl,
    fun _ _ h => by
      have hb := h
      simp only [exInst, ok.injEq] at hb
      subst hb
      rfl⟩

theorem exNodup : exProgram.names.val.Nodup := by
  simp [exProgram, vecOf]

/-- Non-vacuity: proof 2 applies to the example, which is well typed and ranked. -/
theorem ex_sound :
    (∀ root, root < exProgram.defs.val.length →
      LemmaCore.WTProgram (absProgram exProgram) exPrim (typingOf exInst) root) ∧
      ∀ L, LemmaCore.Ranked (absProgram exProgram) (cfgOf exProgram ⟨exSyns, N12, R2, H0, AH0, PA, OR⟩ L) :=
  check_sound exInst exPrim exKinds exProgram exNodup ⟨exSyns, N12, R2, H0, AH0, PA, OR⟩ exCheck

/-- Non-vacuity of the origin theorem: the example's origins are judged, for every root. -/
theorem ex_origins (C : LemmaCore.Ctx Unit) :
    LemmaCore.OrigOK (absProgram exProgram) C (oassign exProgram ⟨exSyns, N12, R2, H0, AH0, PA, OR⟩) :=
  check_origins exInst exKinds.lawful exProgram exNodup _ exCheck C

theorem exFlat : LemmaCore.PrimFlat exPrim := fun _ _ _ h => by cases h

/-- The result `r = 5 u`, a literal in a unit `d` owns, has origin `one(self)`. -/
theorem exResOrig : (oassign exProgram ⟨exSyns, N12, R2, H0, AH0, PA, OR⟩).res 0 0 = .leaf (.one .self) := by
  simp [oassign, oassignL, exP_defs, exDefs, vecOf, OR, outsideL, oshape, measT, absTy, wrap, absBase, leafShape,
    absSizer]

/-- Origin soundness for the example: at every fuel above the termination bound, a value of
the root's result `r` is owned by the root's own instance. -/
theorem ex_root_owner (C : LemmaCore.Ctx Unit) (hC : C.root = 0) (σ : LemmaCore.Request Unit) (L : Nat)
    (hσ : ∀ k m, σ k = some (.rows m) → k.length ≤ L) {dd : LemmaCore.Def Unit program.ScalarKind}
    (hdd : (absProgram exProgram).defs[C.root]? = some dd) {r : LemmaCore.ResultDecl Unit program.ScalarKind}
    (hr : dd.results[0]? = some r) {n : Nat}
    (hn : (cfgOf exProgram ⟨exSyns, N12, R2, H0, AH0, PA, OR⟩ L).meas
      ((cfgOf exProgram ⟨exSyns, N12, R2, H0, AH0, PA, OR⟩ L).rank (.result C.root 0)) 0
      ((cfgOf exProgram ⟨exSyns, N12, R2, H0, AH0, PA, OR⟩ L).hgt []) r.body.size + 1 ≤ n)
    {q : Unit} {F u : Nat} {w : Option (LemmaCore.Inst Unit)}
    (hv : (LemmaCore.eval (absProgram exProgram) exPrim C σ n
      (LemmaCore.instFrame (LemmaCore.rootInst (absProgram exProgram) exPrim C) dd) r.body).outcome =
        .val (.meas q F u w)) :
    w = some (LemmaCore.instFrame (LemmaCore.rootInst (absProgram exProgram) exPrim C) dd).inst :=
  LemmaCore.origin_root (o := .one .self) (ex_sound.2 L) exFlat hσ (ex_origins C) hdd hr
    (by rw [hC]; exact exResOrig) hn hv

end LemmaVerified.CheckerExample
