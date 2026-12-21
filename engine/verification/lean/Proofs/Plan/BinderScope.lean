module
public import Proofs.Plan.BinderKeys

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir.Execution Lemma.Proofs

namespace Lemma.Link.CopyTrace

open plan.premises plan.scope ir.syntax

variable {M : Type} {c : CopyTrace M} {prior : List Event} {state : M}
    {s : BinderStorage} {ds : TableBuffer M (Usize × I64)} {ids : TableBuffer M Usize}
    {ks : TableBuffer M KeyPart} {bs : TableBuffer M Ty}

theorem scope_loop {prior : List Event} {state : M}
    (dim : c.Fresh ds s.dimension) (words : c.Fresh ids s.word)
    (parts : c.Fresh ks s.key) (here : c.live state prior)
    (definition : Usize) (v target : alloc.vec.Vec Ty) (initial : List Ty)
    (contents : target.val = initial ++ v.val)
    (out : alloc.vec.Vec Ty) (i : Usize) (le : i.val ≤ v.val.length)
    (taken : out.val = initial ++ v.val.take i.val) :
    c.Returns (prior ++ (v.val.drop i.val).flatMap s.typeCopy)
      (try_scope_loop0 ids ds ks definition v state out i) ⟨definition,target⟩ := by
  by_cases lt : i.val < v.val.length
  · have within : i < v.len := by scalar_tac
    obtain ⟨x,hit⟩ : ∃ x, v.val[i.val]? = some x := ⟨_,List.getElem?_eq_getElem lt⟩
    have read := vec_at (v := v) i hit
    have eq := Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans hit)
    have size : out.val.length < Usize.max := by
      have room := target.property
      rw [contents,List.length_append] at room
      rw [taken,List.length_append,List.length_take]
      omega
    obtain ⟨mid,push,append⟩ := spec_imp_exists (alloc.vec.Vec.push_spec out x size)
    obtain ⟨j,inc,jval⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have jval : j.val = i.val + 1 := by rw [jval]; rfl
    rw [List.drop_eq_getElem_cons lt,eq,List.flatMap_cons,← List.append_assoc]
    apply (typeCopy dim words parts here x).thenCall
    · intro next call alive
      have recCall := scope_loop dim words parts alive definition v target initial contents mid j
        (by omega) (by rw [append,taken,jval,List.take_succ_eq_append_getElem lt,eq,List.append_assoc])
      unfold try_scope_loop0
      rw [loop.eq_def]
      simp only [try_scope_loop0.body,within,ite_true,read,bind_ok,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,push,inc]
      unfold try_scope_loop0 at recCall
      rwa [jval] at recCall
    · intro next reason denied
      unfold try_scope_loop0
      rw [loop.eq_def]
      simp [try_scope_loop0.body,within,read,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  · have eq : i.val = v.val.length := by omega
    have same : out = target := alloc.vec.Vec.ext _ _ (by rw [taken,eq,List.take_length,contents])
    have last : ¬ i < v.len := by scalar_tac
    subst out
    unfold try_scope_loop0
    rw [loop.eq_def]
    simp only [try_scope_loop0.body,last,ite_false,List.drop_eq_nil_of_le (by omega : v.val.length ≤ i.val),
      List.flatMap_nil,List.append_nil,bind_ok]
    exact done _ here
termination_by v.val.length - i.val
decreasing_by omega

theorem scope (dim : c.Fresh ds s.dimension) (words : c.Fresh ids s.word)
    (parts : c.Fresh ks s.key) (outer : c.Fresh bs s.binder) (here : c.live state prior)
    (source : plan.typing.Scope) (head : Option Ty) (target : alloc.vec.Vec Ty)
    (contents : target.val = head.toList ++ source.binders.val) :
    c.Returns (prior ++ s.scope source.binders.val head)
      (try_scope bs ids ds ks source head state) ⟨source.definition,target⟩ := by
  have length : target.len.val = head.toList.length + source.binders.val.length := by simp [contents]
  have first := outer here target.len
  rw [length] at first
  rw [BinderStorage.scope,← List.append_assoc]
  apply first.thenCall
  · intro next call alive
    cases head with
    | none =>
      have same : target = source.binders := alloc.vec.Vec.ext _ _ (by simpa using contents)
      subst target
      have loopCall := scope_loop dim words parts alive source.definition source.binders
        source.binders [] (by simp) (alloc.vec.Vec.new _) 0#usize (by simp) (by simp)
      have loops : @try_scope_loop1 M = @try_scope_loop0 M := by rfl
      simpa [try_scope,core.option.Option.is_some,call,uncurry,loops,
        core.result.Result.Insts.CoreOpsTry.branch] using loopCall
    | some t =>
      have inc : source.binders.len.checked_add 1#usize = some target.len := by
        have add := Usize.checked_add_bv_spec source.binders.len 1#usize
        have n : target.len.val = source.binders.val.length + 1 := by simp [contents]
        cases eq : source.binders.len.checked_add 1#usize <;> rw [eq] at add
        · change Usize.max < source.binders.len.val + 1 at add
          have := target.property
          simp at n add
          omega
        · exact congrArg some (UScalar.eq_of_val_eq (by rw [add.2.1,n]; simp))
      obtain ⟨start,push,one⟩ := spec_imp_exists
        (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Ty) t (by simp; scalar_tac))
      have loopCall := scope_loop dim words parts alive source.definition source.binders
        target [t] contents start 0#usize (by simp) (by simp [one])
      simpa [try_scope,core.option.Option.is_some,inc,lift,call,uncurry,push,
        core.result.Result.Insts.CoreOpsTry.branch] using loopCall
  · intro next reason denied
    have count : (if head.isSome then source.binders.len.checked_add 1#usize
        else some source.binders.len) = some target.len := by
      cases head with
      | none => exact congrArg some (UScalar.eq_of_val_eq (by simp [contents]))
      | some t =>
        have add := Usize.checked_add_bv_spec source.binders.len 1#usize
        simp only [Option.isSome_some,ite_true]
        cases eq : source.binders.len.checked_add 1#usize <;> rw [eq] at add
        · change Usize.max < source.binders.len.val + 1 at add
          have := target.property
          simp at length add
          omega
        · exact congrArg some (UScalar.eq_of_val_eq (by rw [add.2.1,length]; simp [Nat.add_comm]))
    cases head with
    | none =>
      have len := Option.some.inj count
      simp [try_scope,core.option.Option.is_some,len,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    | some t =>
      simp only [Option.isSome_some,ite_true] at count
      simp [try_scope,core.option.Option.is_some,count,lift,denied,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

end Lemma.Link.CopyTrace
